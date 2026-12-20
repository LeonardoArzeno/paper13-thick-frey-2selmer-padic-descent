import math
import pathlib
import numpy as np


def sieve_spf(N: int):
    spf = np.zeros(N + 5, dtype=np.int32)
    sqfree = np.ones(N + 5, dtype=np.bool_)
    for i in range(2, N + 5):
        if spf[i] == 0:
            spf[i] = i
            if i * i < N + 5:
                for j in range(i * i, N + 5, i):
                    if spf[j] == 0:
                        spf[j] = i
    for n in range(2, N + 5):
        p = int(spf[n])
        m = n // p
        sqfree[n] = False if (m % p == 0) else bool(sqfree[m])
    return spf, sqfree


def prime_factors(n: int, spf) -> list[int]:
    ps = []
    m = n
    while m > 1:
        p = int(spf[m])
        ps.append(p)
        m //= p
    return ps


def leg_bit(a: int, p: int) -> int:
    """Return 0 if (a/p) = +1, 1 if (a/p) = -1 (for odd prime p not dividing a)."""
    return 0 if pow(a % p, (p - 1) >> 1, p) == 1 else 1


def local_sel2_f2_size(ps: list[int], qs: list[int]) -> int:
    """Exact |LocalSel2(E^(n))| for squarefree n == 5 (mod 8), n+2 squarefree,
    matching ImagensLocaisPadicasFrey.lean via exact F_2 Gaussian elimination on the
    (r+s) x (r+s) system (bitmask rows, O((r+s)^2)).
    """
    r, s = len(ps), len(qs)
    dim = r + s
    # Homomorphisms on (Z/8Z)^* -> F_2:
    #   chi1(m) = 1 iff m mod 8 in {3, 7}
    #   chi2(m) = 1 iff m mod 8 in {5, 7}
    # From q2SolvableMod8Five:
    #   neg_sign = chi2(u) ^ chi2(w)
    #   a3       = chi1(u) ^ chi2(u) ^ chi2(w)
    neg_mask = 0
    a3_mask = 0
    for i, p in enumerate(ps):
        p8 = p & 7
        c1 = 1 if (p8 == 3 or p8 == 7) else 0
        c2 = 1 if (p8 == 5 or p8 == 7) else 0
        if c2:
            neg_mask |= (1 << i)
        if c1 ^ c2:
            a3_mask |= (1 << i)
    for j, q in enumerate(qs):
        q8 = q & 7
        c2 = 1 if (q8 == 5 or q8 == 7) else 0
        if c2:
            neg_mask |= (1 << (r + j))
            a3_mask |= (1 << (r + j))

    rows = []
    # Equations at p_i | n: (2/p_i)^(a3 ^ x_i) * prod_j (q_j/p_i)^{y_j} = +1
    for i, p in enumerate(ps):
        p8 = p & 7
        l2 = 1 if (p8 == 3 or p8 == 5) else 0  # (2/p) = -1 iff p == 3, 5 mod 8
        row = 0
        if l2:
            row ^= a3_mask ^ (1 << i)
        for j, q in enumerate(qs):
            if leg_bit(q, p):
                row ^= (1 << (r + j))
        rows.append(row)

    # Equations at q_j | n+2: (-1/q_j)^(neg ^ y_j) * (2/q_j)^(a3 ^ y_j) * prod_i (p_i/q_j)^{x_i} = +1
    for j, q in enumerate(qs):
        q8 = q & 7
        lm1 = 1 if (q8 == 3 or q8 == 7) else 0  # (-1/q) = -1 iff q == 3 mod 4
        l2 = 1 if (q8 == 3 or q8 == 5) else 0   # (2/q)  = -1 iff q == 3, 5 mod 8
        row = 0
        if lm1:
            row ^= neg_mask ^ (1 << (r + j))
        if l2:
            row ^= a3_mask ^ (1 << (r + j))
        for i, p in enumerate(ps):
            if leg_bit(p, q):
                row ^= (1 << i)
        rows.append(row)

    # F_2 Gaussian elimination to compute rank
    rank = 0
    for col in range(dim):
        bit = 1 << col
        piv = -1
        for k in range(rank, dim):
            if rows[k] & bit:
                piv = k
                break
        if piv == -1:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        for k in range(rank + 1, dim):
            if rows[k] & bit:
                rows[k] ^= prow
        rank += 1
    return 1 << (dim - rank)


def local_sel2_bruteforce(ps: list[int], qs: list[int]) -> int:
    """Direct brute-force check of ImagensLocaisPadicasFrey.lean conditions."""
    r, s = len(ps), len(qs)
    cnt = 0
    for mu in range(1 << r):
        u = 1
        for i in range(r):
            if (mu >> i) & 1:
                u *= ps[i]
        u8 = u & 7
        su = (u8 == 1 or u8 == 3)
        for mw in range(1 << s):
            w = 1
            for j in range(s):
                if (mw >> j) & 1:
                    w *= qs[j]
            w8 = w & 7
            sw = (w8 == 1 or w8 == 3)
            q2Sign = (su == sw)
            q2Exp2 = (not (u8 == 1 or u8 == 5)) if q2Sign else (u8 == 1 or u8 == 5)
            d1 = (1 if q2Sign else -1) * (2 if q2Exp2 else 1) * u
            d3 = (2 if q2Exp2 else 1) * w
            ok = True
            for i, p in enumerate(ps):
                val = (2 * d3) if ((mu >> i) & 1) else d3
                if leg_bit(val, p) != 0:
                    ok = False
                    break
            if not ok:
                continue
            for j, q in enumerate(qs):
                val = (-2 * d1) if ((mw >> j) & 1) else d1
                if leg_bit(val, q) != 0:
                    ok = False
                    break
            if ok:
                cnt += 1
    return cnt


def verify_j_invariant() -> str:
    """Exact Weierstrass j-invariant check for E^(n): y^2 = x(x - n)(x + 2) = x^3 + (2-n)x^2 - 2nx."""
    from fractions import Fraction
    for n in (1, 5, 13, 29, 165):
        a2 = Fraction(2 - n)
        a4 = Fraction(-2 * n)
        b2 = 4 * a2
        b4 = 2 * a4
        c4 = b2 * b2 - 24 * b4
        # Discriminant of y^2 = x^3 + a2*x^2 + a4*x: Delta = -b2^2*b8 - 8*b4^3 ... simpler: 16*(e1-e2)^2*(e1-e3)^2*(e2-e3)^2
        # roots e1 = 0, e2 = n, e3 = -2 => prod diff = (-n)*(2)*(n+2) = -2n(n+2) => Delta = 16*4*n^2*(n+2)^2 = 64*n^2*(n+2)^2
        delta_roots = Fraction(64 * n * n * (n + 2) * (n + 2))
        b8 = -a4 * a4
        delta_weier = -b2 * b2 * b8 - 8 * b4 * b4 * b4
        assert delta_roots == delta_weier
        j_exact = (c4 ** 3) / delta_weier
        j_formula = Fraction(64 * ((n * n + 2 * n + 4) ** 3), n * n * (n + 2) * (n + 2))
        assert j_exact == j_formula
    return "j(E^(n)) = 64*(n^2 + 2n + 4)^3 / (n^2*(n+2)^2) [EXACT MATCH for n=1,5,13,29,165]"


def main():
    lines = []
    lines.append("=== PAPER 13 v1.2.1 CERTIFICATE: Exact Unfiltered |LocalSel2(E^(n))| Divergence & Barrier A Calibration ===")
    lines.append("\n[0] Exact j-invariant check:")
    lines.append("  " + verify_j_invariant())

    # [1] Barrier A exact numbers at u = 2.967 (varpi=0.3370) and u = 3.299 (varpi=0.3031)
    eg = math.exp(0.5772156649015329)

    def buchstab_w(u):
        if u <= 2.0:
            return 1.0 / u
        if u <= 3.0:
            return (1.0 + math.log(u - 1.0)) / u
        steps = 2000
        dt = (u - 3.0) / steps
        val = 1.0 + math.log(2.0)
        for k in range(steps):
            t = 3.0 + (k + 0.5) * dt
            val += dt * ((1.0 + math.log(t - 2.0)) / (t - 1.0))
        return val / u

    def f_lin(s):
        if s <= 2.0:
            return 0.0
        if s <= 4.0:
            return 2.0 * eg * math.log(s - 1.0) / s
        return 1.0

    lines.append("\n[1] Barrier A check: linear-sieve lower bound ratio P_{1,inf} / P_{1,HL} = f(theta * u) / (e^gamma * omega(u))")
    lines.append("    (Paper 9 Table 3: Barrier A needs ratio >= 0.5428 at u=3.0, >= 0.6680 at u=3.3 for s_2)")
    for u, label in [
        (2.967, "u=2.967 (varpi=0.3370, rough-both-sides)"),
        (3.000, "u=3.000 (Paper 9 canonical)"),
        (3.299, "u=3.299 (varpi=0.3031, prime-one-side)"),
    ]:
        wu = buchstab_w(u)
        lines.append(f"  {label} | omega(u) = {wu:.5f}:")
        for th, th_lab in [
            (0.500, "BV 0.500"),
            (4 / 7, "BFI 4/7=0.571"),
            (66 / 107, "Pascadi 66/107=0.617"),
            (0.625, "5/8 smooth LP ceiling"),
            (0.801, "Paper 9 crit s_2 (0.801)"),
            (0.848, "Paper 9 crit |Sel2| (0.848)"),
            (1.000, "FULL EH[1]"),
        ]:
            s = th * u
            ratio = f_lin(s) / (eg * wu) if s > 2.0 else 0.0
            lines.append(f"    theta={th:.4f} ({th_lab:27s}): s={s:.4f} -> P1_inf/P1_HL = {ratio:.4f}")

    # [2] Exact |LocalSel2(E^(n))| on ALL squarefree n == 5 (mod 8) with n+2 squarefree up to X = 500,000!
    #     First cross-validate F_2 matrix against brute force on ALL curves up to 10,000 (0 mismatches!).
    Nmax = 500_000
    spf, sqfree = sieve_spf(Nmax)

    bf_checked = 0
    for n in range(5, 10_000, 8):
        if sqfree[n] and sqfree[n + 2]:
            ps = prime_factors(n, spf)
            qs = prime_factors(n + 2, spf)
            v_f2 = local_sel2_f2_size(ps, qs)
            v_bf = local_sel2_bruteforce(ps, qs)
            assert v_f2 == v_bf, f"Mismatch at n={n}: F2={v_f2} vs BF={v_bf}"
            bf_checked += 1
    lines.append(f"\n[2] Cross-validation of F_2 LocalSel2 matrix vs brute force up to X=10,000: {bf_checked} curves, 0 mismatches [EXACT MATCH]")

    # Explicit counterexample check for the false naive Redei floor 4*2^{max(|r-s|-1,0)}:
    ps165, qs165 = prime_factors(165, spf), prime_factors(167, spf)
    sel165 = local_sel2_f2_size(ps165, qs165)
    assert sel165 == 4
    lines.append(f"    Note: at n=165=3*5*11, n+2=167 (|omega(n)-omega(n+2)|=2), exact |LocalSel2|={sel165} (confirming |Sel2| has no pointwise 4*2^(|r-s|-1) floor).")

    lines.append("\n[3] Exact unfiltered mean |LocalSel2(E^(n))| over ALL squarefree n == 5 (mod 8), n+2 squarefree, up to X = 500,000:")
    checkpoints = [10_000, 50_000, 100_000, 250_000, 500_000]
    cp_idx = 0
    cnt = 0
    sum_sel = 0
    max_sel = 0
    sum_r = 0
    sum_s = 0
    for n in range(5, Nmax, 8):
        if sqfree[n] and sqfree[n + 2]:
            ps = prime_factors(n, spf)
            qs = prime_factors(n + 2, spf)
            sz = local_sel2_f2_size(ps, qs)
            cnt += 1
            sum_sel += sz
            if sz > max_sel:
                max_sel = sz
            sum_r += len(ps)
            sum_s += len(qs)
        if cp_idx < len(checkpoints) and n + 8 >= checkpoints[cp_idx]:
            X = checkpoints[cp_idx]
            mean_sel = sum_sel / cnt
            lines.append(
                f"    X={X:7,d} (#curves={cnt:6,d}): E[omega(n)+omega(n+2)]={(sum_r+sum_s)/cnt:.4f} | "
                f"exact mean |LocalSel2| = {mean_sel:7.4f} (max={max_sel:4d})"
            )
            cp_idx += 1

    out = "\n".join(lines) + "\n"
    p_out = pathlib.Path(pathlib.Path(__file__).with_name("certifica_redei_divergencia_output.txt"))
    p_out.write_text(out, encoding="utf-8", newline="\n")
    print(out)


if __name__ == "__main__":
    main()
