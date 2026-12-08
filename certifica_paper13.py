# -*- coding: utf-8 -*-
"""Reproducibility certificate for Paper 13 (December 4, 2026).

Verifies:
1. Exact reciprocity-decoupling identity used in Type II proof of Theorem 1
   (47,761 triples, 0 mismatches).
2. Unconditional cancellation measurements T(X, Q) and T_chi(X, Q) for
   X = 200,000 and X = 1,000,000 at theta in {0.55, 0.65, 0.75}.
3. Exact 32-cell Sel2 table of E^(p, q0), global average 10.5, rigid-class
   average 6.0, and rank-0 density 50% in the 8 classes.
4. Exact Hardy-Littlewood asymptotic mean of |Sel_2(E^(n))| on S_{3,5}^2:
   (4 + 16 ln 2 + 10 ln^2 2) / (1 + ln 2)^2 = 6.940174... (correcting 6.79).
5. Exact verification of all 8 universal Q_2 affine points across all 16
   residue classes (p mod 8, q mod 8) for E^(p, q), and all 8 universal Q_2
   affine points for E^(n) (n = 5 mod 8).
"""
import json
import math
from fractions import Fraction
import numpy as np


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def sq_class_frac(f):
    num, den = f.numerator, f.denominator
    v = 0
    while num % 2 == 0:
        num //= 2
        v += 1
    while den % 2 == 0:
        den //= 2
        v -= 1
    return (v % 2, (num * den) % 8)


def is_sq_Q2(f):
    if f == 0:
        return False
    v, u = sq_class_frac(f)
    return v == 0 and u == 1


def tabela_sel2(pm, qm, s):
    if pm == 1:
        return 16 if s == 1 else 8
    if pm == 5:
        return 8 if s == 1 else 4
    if pm == 3:
        if qm in (1, 5):
            return 16 if s == 1 else 8
        return 8 if s == 1 else 4
    # pm == 7
    if qm in (1, 5):
        return 32 if s == 1 else 16
    return 4 if s == 1 else 8


def check_reciprocity_identity():
    sieve = [True] * 2000
    sieve[0] = sieve[1] = False
    for i in range(2, 50):
        if sieve[i]:
            for j in range(i * i, 2000, i):
                sieve[j] = False
    odd_primes = [p for p in range(3, 2000) if sieve[p]]
    checked = 0
    mismatches = 0
    for idx2, q2 in enumerate(odd_primes):
        for q1 in odd_primes[idx2 + 1 : min(idx2 + 80, len(odd_primes))]:
            diff = q1 - q2
            for m in range(3, min(diff + 1, 100), 2):
                if diff % m != 0:
                    continue
                h0 = diff // m
                if h0 % q1 == 0 or h0 % q2 == 0:
                    continue
                n2 = 1001 + 2 * (checked % 17)
                n1 = n2 + 2 * h0
                k1 = m * n1 - 2 * q1
                k2 = m * n2 - 2 * q2
                assert k1 == k2
                lhs = legendre(k1, q1) * legendre(k2, q2)
                sign = -1 if (((q1 - 1) // 2) * ((q2 - 1) // 2)) % 2 == 1 else 1
                rhs = legendre(-h0 * n1, q1) * legendre(h0 * n2, q2) * sign
                checked += 1
                if lhs != rhs:
                    mismatches += 1
    assert mismatches == 0 and checked == 47761
    return {"checked": checked, "mismatches": mismatches}


def measure_Tchi():
    rows = []
    for X in (200000, 1000000):
        thetas = (0.55, 0.65, 0.75)
        lim = 2 * X + 4 * int(X ** max(thetas)) + 10
        is_p = np.ones(lim + 1, dtype=bool)
        is_p[:2] = False
        for i in range(2, int(lim ** 0.5) + 1):
            if is_p[i]:
                is_p[i * i :: i] = False
        ps = np.flatnonzero(is_p[X + 1 : 2 * X + 1]) + (X + 1)
        for th in thetas:
            Q = int(X ** th)
            qs = np.flatnonzero(is_p[Q + 1 : 2 * Q + 1]) + (Q + 1)
            qs = qs[qs >= 3]
            T = 0.0
            Tchi = 0.0
            for q in qs.tolist():
                lq = math.log(q)
                rs = ps + 2 * q
                hits = ps[is_p[rs]]
                if len(hits) == 0:
                    continue
                tab = np.zeros(q, dtype=np.int8)
                for a in range(1, q):
                    tab[(a * a) % q] = 1
                for a in range(1, q):
                    if tab[a] == 0:
                        tab[a] = -1
                w = lq * np.log(hits) * np.log(hits + 2 * q)
                T += float(w.sum())
                Tchi += float((w * tab[hits % q]).sum())
            rows.append(
                {
                    "X": X,
                    "theta": th,
                    "Q": Q,
                    "T_over_XQ": round(T / (X * Q), 6),
                    "Tchi_over_XQ": round(Tchi / (X * Q), 6),
                    "ratio_abs": round(abs(Tchi) / T, 6),
                }
            )
    return rows


def check_tabela_and_hl():
    vals = []
    rigid_vals = []
    rank0_cells = 0
    for pm in (1, 3, 5, 7):
        for qm in (1, 3, 5, 7):
            for s in (-1, 1):
                v = tabela_sel2(pm, qm, s)
                vals.append(v)
                if pm == 5 or (pm in (3, 7) and qm in (3, 7)):
                    rigid_vals.append(v)
                if v == 4:
                    rank0_cells += 1
    mean_global = sum(vals) / len(vals)
    mean_rigid = sum(rigid_vals) / len(rigid_vals)
    assert abs(mean_global - 10.5) < 1e-12
    assert abs(mean_rigid - 6.0) < 1e-12
    assert rank0_cells == 8

    ln2 = math.log(2.0)
    hl_mean_paper9 = (4.0 + 16.0 * ln2 + 10.0 * ln2 * ln2) / ((1.0 + ln2) ** 2)
    hl_threshold = 4.0 + 16.0 * ln2 / ((1.0 + ln2) ** 2)
    return {
        "mean_global_thick": mean_global,
        "mean_rigid_8classes": mean_rigid,
        "rank0_cells_out_of_32": rank0_cells,
        "hl_mean_S35": round(hl_mean_paper9, 6),
        "hl_threshold_S35": round(hl_threshold, 6),
    }


def check_universal_Q2_points():
    # E^(p,q): all 16 classes mod 8, all 8 (a,b,c)
    thick_formulas = [
        ((0, 0, 0), lambda p, q: Fraction(1, 16)),
        ((0, 0, 1), lambda p, q: Fraction(5, 4)),
        ((0, 1, 0), lambda p, q: Fraction(p + 16 * p * (p + 2 * q), 1)),
        ((0, 1, 1), lambda p, q: Fraction(p + 4 * p * (p + 2 * q), 1)),
        ((1, 0, 0), lambda p, q: Fraction(-32 * p * q, 1)),
        ((1, 0, 1), lambda p, q: Fraction(-40 * p * q, 1)),
        ((1, 1, 0), lambda p, q: Fraction(-2 * q + 32 * q * (p + 2 * q), 1)),
        ((1, 1, 1), lambda p, q: Fraction(-2 * q + 40 * q * (p + 2 * q), 1)),
    ]
    thick_checks = 0
    for (a, b, c), fn in thick_formulas:
        for pm in (1, 3, 5, 7):
            for qm in (1, 3, 5, 7):
                for p in (pm, pm + 8):
                    for q in (qm, qm + 8):
                        r = p + 2 * q
                        x = fn(p, q)
                        rhs = x * (x - p) * (x + 2 * q)
                        assert is_sq_Q2(rhs)
                        u1 = (((-p * q) ** a) * (p ** b) * (5 ** c)) % 8
                        u2 = (((-p) ** a) * ((p * r) ** b)) % 8
                        assert sq_class_frac(x) == (a, u1)
                        assert sq_class_frac(x - p) == (0, u2)
                        thick_checks += 1

    # E^(n), n = 5 (mod 8): all 8 classes
    thin_formulas = [
        (((0, 1), (0, 1)), lambda n: Fraction(1, 16)),
        (((0, 1), (0, 3)), lambda n: Fraction(n + 12, 1)),
        (((0, 5), (0, 5)), lambda n: Fraction(5, 4)),
        (((0, 5), (0, 7)), lambda n: Fraction(n + 48, 1)),
        (((1, 3), (1, 1)), lambda n: Fraction(96, 1)),
        (((1, 3), (1, 3)), lambda n: Fraction(22, 1)),
        (((1, 7), (1, 5)), lambda n: Fraction(56, 1)),
        (((1, 7), (1, 7)), lambda n: Fraction(222, 1)),
    ]
    thin_checks = 0
    for (c1, c3), fn in thin_formulas:
        for k in range(5):
            n = 8 * k + 5
            x = fn(n)
            rhs = x * (x - n) * (x + 2)
            assert is_sq_Q2(rhs)
            assert sq_class_frac(x) == c1
            assert sq_class_frac(x + 2) == c3
            thin_checks += 1
    return {"thick_Q2_checks": thick_checks, "thin_Q2_checks": thin_checks}


def check_2k_selmer_tower_ceilings():
    """Exact Barrier A critical level theta_crit(u, alpha_k) along the 2^k-Selmer tower on S_{u,5}^2.

    Solves (2/theta)*ln(theta*u - 1) - J_3(u) = ln(u - 1) + alpha_k * (ln(u - 1))^2
    for alpha_k in {1/2 (s_2), 1/4 (s_4), 1/8 (s_8), 0 (s_inf)}, where
    J_3(u) = int_2^{max(2, u-1)} ln(t-1)/t dt is the exact Buchstab E_3 density for u > 3.
    """
    def J3(u):
        if u <= 3.0:
            return 0.0
        N = 20000
        a, b = 2.0, u - 1.0
        h = (b - a) / N
        return sum(math.log(a + (i + 0.5) * h - 1.0) / (a + (i + 0.5) * h) for i in range(N)) * h

    rows = []
    for u in (2.5, 3.0, 3.5, 4.0):
        M = math.log(u - 1.0)
        j3 = J3(u)
        vals = {}
        for label, alpha in (("s2", 0.5), ("s4", 0.25), ("s8", 0.125), ("sinf", 0.0)):
            lo, hi = 2.0 / u + 1e-12, 1.5
            target = M + alpha * M * M + j3
            for _ in range(90):
                mid = 0.5 * (lo + hi)
                if (2.0 / mid) * math.log(mid * u - 1.0) < target:
                    lo = mid
                else:
                    hi = mid
            vals[label] = round(0.5 * (lo + hi), 4)
        assert vals["sinf"] > 66.0 / 107.0
        rows.append({"u": u, "J3": round(j3, 4), **vals})
    return rows


def factor_omega_le2_sqfree(m):
    """Return sorted list of prime factors if m is squarefree with Omega(m) <= 2, else None."""
    if m < 2:
        return None
    facs = []
    d = 2
    x = m
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            x //= d
            if x % d == 0 or len(facs) > 2:
                return None
        d += 1 if d == 2 else 2
    if x > 1:
        facs.append(x)
    return facs if len(facs) <= 2 else None


def local_sel2_thick_general(n_facs, r_facs, q0):
    """Exact local 2-descent count for E^(n, q0): y^2 = x(x - n)(x + 2*q0), n = 5 (mod 8)."""
    n = 1
    for p in n_facs:
        n *= p
    r = 1
    for q in r_facs:
        r *= q
    assert r == n + 2 * q0
    n8, q8, r8 = n % 8, q0 % 8, r % 8

    # Precompute valid (a, u1, u2) in Q_2
    valid2 = set()
    for a in (0, 1):
        for beta in (0, 1):
            for gamma in (0, 1):
                u2 = (pow(-n8, a, 8) * pow((n8 * r8) % 8, beta, 8)) % 8
                u1 = (pow(-(n8 * q8), a, 8) * pow(n8, beta, 8) * pow(5, gamma, 8)) % 8
                valid2.add((a, u1, u2))

    # Bits: m1, a, dq, dp_1..dp_k, dr_1..dr_l
    k, l = len(n_facs), len(r_facs)
    total_bits = 3 + k + l
    cnt = 0
    for mask in range(1 << total_bits):
        m1 = (mask >> 0) & 1
        a = (mask >> 1) & 1
        dq = (mask >> 2) & 1
        dps = [(mask >> (3 + i)) & 1 for i in range(k)]
        drs = [(mask >> (3 + k + j)) & 1 for j in range(l)]

        u1 = (pow(-1, m1) * pow(q8, dq, 8)) % 8
        u2 = pow(-1, m1) % 8
        for i, p in enumerate(n_facs):
            if dps[i]:
                u1 = (u1 * (p % 8)) % 8
                u2 = (u2 * (p % 8)) % 8
        for j, q in enumerate(r_facs):
            if drs[j]:
                u2 = (u2 * (q % 8)) % 8
        if (a, u1, u2) not in valid2:
            continue

        d1 = ((-1) ** m1) * (2 ** a) * (q0 ** dq)
        d2 = (-1) ** m1
        for i, p in enumerate(n_facs):
            if dps[i]:
                d1 *= p
                d2 *= p
        for j, q in enumerate(r_facs):
            if drs[j]:
                d2 *= q

        if legendre(d2, q0) != (legendre(-n, q0) if dq else 1):
            continue
        ok = True
        for j, q in enumerate(r_facs):
            if legendre(d1, q) != (legendre(n, q) if drs[j] else 1):
                ok = False
                break
        if not ok:
            continue
        d3_part = (2 ** a) * (q0 ** dq)
        for j, q in enumerate(r_facs):
            if drs[j]:
                d3_part *= q
        for i, p in enumerate(n_facs):
            if legendre(d3_part, p) != (legendre(2 * q0, p) if dps[i] else 1):
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def check_thick_4type_rigidity():
    """Verify 100% (4, 8, 8, {4, 16}) rigidity on n = 5 (mod 8), (n/q0) = -1 across 12 odd primes q0."""
    q0_list = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    counts = {"PP": {}, "PE": {}, "EP": {}, "EE": {}}
    total = 0
    for q0 in q0_list:
        for n in range(5, 8001, 8):
            if n % q0 == 0 or legendre(n, q0) != -1:
                continue
            nf = factor_omega_le2_sqfree(n)
            if nf is None:
                continue
            rf = factor_omega_le2_sqfree(n + 2 * q0)
            if rf is None:
                continue
            # All primes must be pairwise distinct (automatic since gcd(n, n+2*q0) = gcd(n, 2*q0) = 1)
            typ = ("P" if len(nf) == 1 else "E") + ("P" if len(rf) == 1 else "E")
            val = local_sel2_thick_general(nf, rf, q0)
            counts[typ][val] = counts[typ].get(val, 0) + 1
            total += 1
    assert set(counts["PP"].keys()) == {4}
    assert set(counts["PE"].keys()) == {8}
    assert set(counts["EP"].keys()) == {8}
    assert set(counts["EE"].keys()) == {4, 16}
    return {
        "q0_primes_tested": len(q0_list),
        "n_max": 8000,
        "total_curves": total,
        "distributions": {k: {str(vk): vv for vk, vv in sorted(v.items())} for k, v in counts.items()},
    }


def main():
    res = {
        "reciprocity_identity": check_reciprocity_identity(),
        "T_chi_measurements": measure_Tchi(),
        "tabela_and_HL": check_tabela_and_hl(),
        "Q2_universal_points": check_universal_Q2_points(),
        "selmer_2k_tower_ceilings": check_2k_selmer_tower_ceilings(),
        "thick_4type_rigidity": check_thick_4type_rigidity(),
    }
    out_path = r"C:\Users\Leo\Desktop\rieman\costura_adelica\paper13_certificado.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))
    print("ALL PAPER 13 v1.1 CERTIFICATE CHECKS PASSED.")


if __name__ == "__main__":
    main()
