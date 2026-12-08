/-
# Imagens Locais p-ádicas da Curva de Frey E^(n): y² = x(x − n)(x + 2)

Formalização em `ℝ`, `ℚ_[p]` (`p` primo ímpar) e `ℚ_[2]` via `hensels_lemma` do Mathlib:

1. Lema de Hensel para quadrados (`padicInt_isSquare_iff_toZMod`,
   `padic_intCast_isSquare_iff_legendre`, `padic2_unit_isSquare_iff_toZModPow3`,
   `padic2_intCast_isSquare_iff_mod8`).
2. Lugar real `ℝ` (`frey_real_x_add_two_pos`): `0 < x + 2` para todo ponto afim com `n > 0`.
3. Lugares ímpares `p ∣ n` e `q ∣ n + 2` (`frey_padic_oddN_sound`,
   `frey_padic_implies_oddSolvableN`, `frey_padic_oddN2_sound`, `frey_padic_implies_oddSolvableN2`).
4. Lugar 2-ádico `ℚ_[2]` para `n ≡ 5 (mod 8)` (`q2ValidPair_iff_q2SolvableMod8Five`,
   `frey_padic2_sound`, `frey_padic2_complete`).
5. Ponte global-para-local (`frey_global_point_in_LocalSel2`).

Compilação (`mathlib4-master`):
  lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/ImagensLocaisPadicasFrey.lean
-/
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

namespace ImagensLocaisPadicasFrey

open Polynomial

/-! ## 1. Lema de Hensel para quadrados em `ℤ_[p]` e `ℚ_[p]` -/

/-- Se `u : ℤ_[p]` é unidade e `p` é primo ímpar, então `u` é quadrado em `ℤ_[p]` sse sua redução
    mod `p` é quadrado em `ZMod p`. -/
theorem padicInt_isSquare_iff_toZMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℤ_[p]} (hu : IsUnit u) :
    IsSquare u ↔ IsSquare (PadicInt.toZMod u) := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨PadicInt.toZMod z, by rw [map_mul]⟩
  · rintro ⟨r, hr⟩
    -- Levanta `r : ZMod p` para `a : ℤ_[p]` via cast de `ℕ`
    let a : ℤ_[p] := (r.val : ℤ_[p])
    have ha_mod : PadicInt.toZMod a = r := by
      simp [a]
    have hr_ne : r ≠ 0 := by
      intro h0
      have hu0 : PadicInt.toZMod u = 0 := by rw [hr, h0, mul_zero]
      have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod]; exact hu0
      exact IsLocalRing.notMem_maximalIdeal.mpr hu hmem
    have ha_unit : IsUnit a := by
      by_contra hnu
      have hmem : a ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
      rw [← PadicInt.ker_toZMod] at hmem
      exact hr_ne (ha_mod ▸ hmem)
    have h2_unit : IsUnit (2 : ℤ_[p]) := by
      by_contra hnu
      have hmem : (2 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
      rw [← PadicInt.ker_toZMod] at hmem
      have h20 : (2 : ZMod p) = 0 := by
        have hm : PadicInt.toZMod (2 : ℤ_[p]) = 0 := hmem
        simpa [map_ofNat] using hm
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ p := hp.two_le
      exact hp2 (le_antisymm hle hge)
    -- Polinômio F(X) = X^2 - u sobre ℤ_[p]
    let F : Polynomial ℤ_[p] := X ^ 2 - C u
    have hFa : F.aeval a = a ^ 2 - u := by simp [F]
    have hF'a : F.derivative.aeval a = 2 * a := by
      simp [F, Polynomial.derivative_pow, Polynomial.derivative_C]
    have hmod0 : PadicInt.toZMod (F.aeval a) = 0 := by
      rw [hFa, map_sub, map_pow, ha_mod, hr, sq, sub_self]
    have hnorm_Fa : ‖F.aeval a‖ < 1 := by
      rw [← PadicInt.not_isUnit_iff]
      intro hunit
      have hmem : F.aeval a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod]; exact hmod0
      exact IsLocalRing.notMem_maximalIdeal.mpr hunit hmem
    have hnorm_F'a : ‖F.derivative.aeval a‖ = 1 := by
      rw [hF'a]
      exact PadicInt.isUnit_iff.mp (h2_unit.mul ha_unit)
    have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
      rw [hnorm_F'a, one_pow]
      exact hnorm_Fa
    obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
    have hz2 : z ^ 2 = u := by
      have : z ^ 2 - u = 0 := by simpa [F] using hz
      exact sub_eq_zero.mp this
    exact ⟨z, by rw [← sq, hz2]⟩

/-- Para qualquer `u : ℤ_[p]` com `toZMod u = 1` (`p` primo ímpar), `u` é quadrado em `ℤ_[p]`. -/
lemma padicInt_isSquare_of_toZMod_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℤ_[p]} (hu : PadicInt.toZMod u = 1) : IsSquare u := by
  have hunit : IsUnit u := by
    by_contra hnu
    have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    have : (1 : ZMod p) = 0 := hu ▸ hmem
    exact one_ne_zero this
  rw [padicInt_isSquare_iff_toZMod hp2 hunit, hu]
  exact ⟨1, by ring⟩

/-- Em `ℚ_[p]`, se `‖x‖ < 1` (`p` primo ímpar), então `1 + x` é quadrado em `ℚ_[p]`. -/
lemma padic_one_add_isSquare_of_norm_lt_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x : ℚ_[p]} (hx : ‖x‖ < 1) : IsSquare (1 + x) := by
  have hxle : ‖x‖ ≤ 1 := le_of_lt hx
  let xi : ℤ_[p] := ⟨x, hxle⟩
  have hxi_lt : ‖xi‖ < 1 := hx
  have hxi_mod : PadicInt.toZMod xi = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact PadicInt.not_isUnit_iff.mpr hxi_lt
  have h1xi : PadicInt.toZMod (1 + xi) = 1 := by
    rw [map_add, map_one, hxi_mod, add_zero]
  obtain ⟨z, hz⟩ := padicInt_isSquare_of_toZMod_eq_one hp2 h1xi
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hcoe := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz
  simpa [xi] using hcoe

/-- Para `a : ℤ` não divisível por `p` (`p` primo ímpar), `a` é quadrado em `ℚ_[p]`
    se e só se `legendreSym p a = 1`. -/
theorem padic_intCast_isSquare_iff_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    IsSquare (a : ℚ_[p]) ↔ legendreSym p a = 1 := by
  have hp : p.Prime := Fact.out
  have ha_mod_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have ha_unit : IsUnit (a : ℤ_[p]) := by
    by_contra hnu
    have hmem : (a : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    exact ha_mod_ne (by simpa using hmem)
  have h1 : IsSquare (a : ℚ_[p]) ↔ IsSquare (a : ℤ_[p]) := by
    constructor
    · rintro ⟨z, hz⟩
      have hznorm : ‖z‖ ^ 2 = 1 := by
        rw [← norm_pow, sq, ← hz]
        have hcoe : ((a : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) := by simp
        rw [← hcoe, PadicInt.padic_norm_e_of_padicInt]
        exact PadicInt.isUnit_iff.mp ha_unit
      have hz1 : ‖z‖ ≤ 1 := by
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith
      refine ⟨⟨z, hz1⟩, ?_⟩
      apply Subtype.ext
      simpa using hz
    · rintro ⟨z, hz⟩
      refine ⟨(z : ℚ_[p]), ?_⟩
      have hcoe := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz
      simpa using hcoe
  rw [h1, padicInt_isSquare_iff_toZMod hp2 ha_unit, legendreSym.eq_one_iff p ha_mod_ne]
  simp

/-- Em `ℤ_[2]`, uma unidade `u` é quadrado em `ℤ_[2]` se e só se `u ≡ 1 (mod 8)`. -/
theorem padic2_unit_isSquare_iff_toZModPow3 {u : ℤ_[2]} (hu : IsUnit u) :
    IsSquare u ↔ PadicInt.toZModPow 3 u = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz_unit : IsUnit z := isUnit_of_mul_isUnit_left hu
    have hmod : PadicInt.toZModPow 3 (z * z) = PadicInt.toZModPow 3 z * PadicInt.toZModPow 3 z :=
      map_mul _ _ _
    rw [hmod]
    have hzu : IsUnit (PadicInt.toZModPow 3 z) := hz_unit.map _
    -- Toda unidade de ZMod 8 tem quadrado igual a 1
    have hall : ∀ x : ZMod 8, IsUnit x → x * x = 1 := by decide
    exact hall (PadicInt.toZModPow 3 z) hzu
  · intro hmod
    -- Lema de Hensel para F(X) = X^2 - u em a = 1:
    -- ‖F(1)‖ = ‖1 - u‖ ≤ 2^{-3} = 1/8 < 1/4 = ‖2‖^2 = ‖F'(1)‖^2.
    let F : Polynomial ℤ_[2] := X ^ 2 - C u
    have hFa : F.aeval (1 : ℤ_[2]) = 1 - u := by simp [F]
    have hF'a : F.derivative.aeval (1 : ℤ_[2]) = 2 := by
      simp [F, Polynomial.derivative_pow, Polynomial.derivative_C]
    have hmem : (1 - u : ℤ_[2]) ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 3} : Ideal ℤ_[2]) := by
      rw [← PadicInt.ker_toZModPow 3]
      simp [hmod]
    have hnorm_le : ‖(1 - u : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := by
      by_cases h0 : (1 - u : ℤ_[2]) = 0
      · rw [h0, norm_zero]; positivity
      · rw [PadicInt.norm_le_pow_iff_le_valuation _ h0 3]
        exact (PadicInt.mem_span_pow_iff_le_valuation _ h0 3).mp hmem
    have hnorm_2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ) ^ (-1 : ℤ) := by
      have h20 : ((2 : ℕ) : ℤ_[2]) ≠ 0 := by norm_num
      change ‖((2 : ℕ) : ℤ_[2])‖ = ((2 : ℕ) : ℝ) ^ (-1 : ℤ)
      rw [PadicInt.norm_eq_zpow_neg_valuation h20, PadicInt.valuation_p]
      norm_num
    have hhensel : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
      rw [hFa, hF'a, hnorm_2]
      calc
        ‖(1 - u : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := hnorm_le
        _ < ((2 : ℝ) ^ (-1 : ℤ)) ^ 2 := by norm_num
    obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
    have hz2 : z ^ 2 = u := sub_eq_zero.mp (by simpa [F] using hz)
    exact ⟨z, by rw [← sq, hz2]⟩

/-- Em `ℚ_[2]`, se `‖x‖ ≤ 2^{-3}` (isto é, `8 ∣ x`), então `1 + x` é quadrado em `ℚ_[2]`. -/
lemma padic2_one_add_isSquare_of_norm_le {x : ℚ_[2]} (hx : ‖x‖ ≤ (2 : ℝ) ^ (-3 : ℤ)) :
    IsSquare (1 + x) := by
  have hxle : ‖x‖ ≤ 1 := le_trans hx (by norm_num)
  let xi : ℤ_[2] := ⟨x, hxle⟩
  have hxi_mod : PadicInt.toZModPow 3 xi = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 3]
    by_cases h0 : xi = 0
    · rw [h0]; exact Ideal.zero_mem _
    · rw [PadicInt.mem_span_pow_iff_le_valuation _ h0 3,
          ← PadicInt.norm_le_pow_iff_le_valuation _ h0 3]
      exact hx
  have h1xi_mod : PadicInt.toZModPow 3 (1 + xi) = 1 := by
    rw [map_add, map_one, hxi_mod, add_zero]
  have hunit : IsUnit (1 + xi) := by
    rw [PadicInt.isUnit_iff]
    have hlt : ‖xi‖ < ‖(1 : ℤ_[2])‖ := by
      calc ‖xi‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := hx
        _ < 1 := by norm_num
        _ = ‖(1 : ℤ_[2])‖ := by simp
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left (le_of_lt hlt)]
    simp
  obtain ⟨z, hz⟩ := (padic2_unit_isSquare_iff_toZModPow3 hunit).mpr h1xi_mod
  refine ⟨(z : ℚ_[2]), ?_⟩
  have hcoe := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
  simpa [xi] using hcoe

/-- Para todo inteiro ímpar `a : ℤ`, `a` é quadrado em `ℚ_[2]` sse `a % 8 = 1`. -/
theorem padic2_intCast_isSquare_iff_mod8 {a : ℤ} (hodd : a % 2 ≠ 0) :
    IsSquare (a : ℚ_[2]) ↔ a % 8 = 1 := by
  have ha_mod2 : (a : ZMod 2) ≠ 0 := by
    intro h0
    have hd : (2 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h0
    exact hodd (Int.emod_eq_zero_of_dvd hd)
  have ha_unit : IsUnit (a : ℤ_[2]) := by
    by_contra hnu
    have hmem : (a : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    exact ha_mod2 (by simpa using hmem)
  have h1 : IsSquare (a : ℚ_[2]) ↔ IsSquare (a : ℤ_[2]) := by
    constructor
    · rintro ⟨z, hz⟩
      have hznorm : ‖z‖ ^ 2 = 1 := by
        rw [← norm_pow, sq, ← hz]
        have hcoe : ((a : ℤ_[2]) : ℚ_[2]) = (a : ℚ_[2]) := by simp
        rw [← hcoe, PadicInt.padic_norm_e_of_padicInt]
        exact PadicInt.isUnit_iff.mp ha_unit
      have hz1 : ‖z‖ ≤ 1 := by
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith
      refine ⟨⟨z, hz1⟩, ?_⟩
      apply Subtype.ext
      simpa using hz
    · rintro ⟨z, hz⟩
      refine ⟨(z : ℚ_[2]), ?_⟩
      have hcoe := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
      simpa using hcoe
  rw [h1, padic2_unit_isSquare_iff_toZModPow3 ha_unit]
  have hcast : PadicInt.toZModPow 3 (a : ℤ_[2]) = (a : ZMod 8) := by
    simp [map_intCast]
  rw [hcast]
  constructor
  · intro h
    have hdvd : (8 : ℤ) ∣ a - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 8).mp (by
      push_cast; exact sub_eq_zero.mpr h)
    omega
  · intro h
    have hdvd : (8 : ℤ) ∣ a - 1 := by omega
    have h0 : ((a - 1 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 8).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0

/-! ## 2. Lugar real `ℝ` -/

/-- No lugar real `ℝ`, todo ponto afim `(x, y)` de `y² = x(x − n)(x + 2)` com `n > 0`
    e `x ∉ {0, n, -2}` tem `x + 2 > 0`. -/
theorem frey_real_x_add_two_pos {n x y : ℝ} (hn : 0 < n)
    (hcurve : y ^ 2 = x * (x - n) * (x + 2))
    (_hx0 : x ≠ 0) (_hxn : x ≠ n) (hx2 : x ≠ -2) :
    0 < x + 2 := by
  by_contra hle
  push Not at hle
  have hxlt : x < -2 := lt_of_le_of_ne (by linarith) hx2
  have h1 : x < 0 := by linarith
  have h2 : x - n < 0 := by linarith
  have h3 : x + 2 < 0 := by linarith
  have h12 : 0 < x * (x - n) := mul_pos_of_neg_of_neg h1 h2
  have hprod : x * (x - n) * (x + 2) < 0 := mul_neg_of_pos_of_neg h12 h3
  have hsq : 0 ≤ y ^ 2 := sq_nonneg y
  linarith

/-! ## 3. Lugares ímpares `p ∣ n` e `q ∣ n + 2` em `ℚ_[p]` e `ℚ_[q]` -/

/-- Lema auxiliar em corpo: se `a * b` e `a` são quadrados com `a ≠ 0`, então `b` é quadrado. -/
private lemma isSquare_of_mul_right {K : Type*} [Field K] {a b : K} (ha : a ≠ 0)
    (h1 : IsSquare a) (h2 : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have hr : r ≠ 0 := by intro h0; subst h0; simp at ha
  refine ⟨s / r, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hr hr)]
  linear_combination hs

/-- Lema auxiliar: produto de quadrados é quadrado. -/
private lemma isSquare_mul {K : Type*} [CommSemiring K] {a b : K}
    (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a * b) := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  exact ⟨r * s, by ring⟩

/-- Lema auxiliar: valoração p-ádica é invariante por sinal. -/
private lemma padic_val_neg {p : ℕ} [Fact p.Prime] (z : ℚ_[p]) :
    (-z).valuation = z.valuation := by
  by_cases hz : z = 0
  · simp [hz]
  · have hp : p.Prime := Fact.out
    have h1 : ‖-z‖ = ‖z‖ := norm_neg z
    rw [Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hz),
        Padic.norm_eq_zpow_neg_valuation hz] at h1
    have := (zpow_right_inj₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)
      (by exact_mod_cast hp.ne_one : (p : ℝ) ≠ 1)).mp h1
    omega

/-- Lema auxiliar: valoração p-ádica de quociente. -/
private lemma padic_val_div {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b).valuation = a.valuation - b.valuation := by
  have hab : a = (a / b) * b := (div_mul_cancel₀ a hb).symm
  have hv : a.valuation = (a / b).valuation + b.valuation := by
    conv_lhs => rw [hab]
    exact Padic.valuation_mul (div_ne_zero ha hb) hb
  omega

/-- Lema auxiliar ultramétrico: se `‖a‖ < ‖b‖`, então `‖a + b‖ = ‖b‖`. -/
private lemma padic_norm_add_eq_right {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (h : ‖a‖ < ‖b‖) :
    ‖a + b‖ = ‖b‖ := by
  have hb0 : b ≠ 0 := by
    intro h0; subst h0; simp at h; linarith [norm_nonneg a]
  have hbp : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hdiv_lt : ‖a / b‖ < 1 := by
    rw [norm_div, div_lt_one hbp]; exact h
  let q : ℤ_[p] := ⟨a / b, le_of_lt hdiv_lt⟩
  have hq1 : ‖q‖ ≠ ‖(1 : ℤ_[p])‖ := by
    have : ‖q‖ < 1 := hdiv_lt
    simp [ne_of_lt this]
  have hsum : ‖q + 1‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne hq1]
    have hqlt : ‖q‖ < 1 := hdiv_lt
    simp [max_eq_right (le_of_lt hqlt)]
  have hcoe : ((q + 1 : ℤ_[p]) : ℚ_[p]) = a / b + 1 := rfl
  have hnorm1 : ‖a / b + 1‖ = 1 := by
    rw [← hcoe, PadicInt.padic_norm_e_of_padicInt, hsum]
  have heq : a + b = (a / b + 1) * b := by field_simp [hb0]
  rw [heq, norm_mul, hnorm1, one_mul]

/-- Lema auxiliar: `‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k)`. -/
private lemma padic2_norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  simpa using (Padic.norm_p_zpow (p := 2) k)

/-- Lema auxiliar: valoração de um inteiro `m` com `p ∣ m` e `p² ∤ m` é 1. -/
private lemma padic_val_eq_one {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hd1 : (p : ℤ) ∣ m) (hd2 : ¬ ((p : ℤ) ^ 2) ∣ m) :
    (m : ℚ_[p]).valuation = 1 ∧ (m : ℚ_[p]) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; exact hd2 (dvd_zero _)
  have hm_ne : (m : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hm0
  refine ⟨?_, hm_ne⟩
  have h1 : (1 : ℤ) ≤ (m : ℚ_[p]).valuation := by
    obtain ⟨k, rfl⟩ := hd1
    have hk0 : (k : ℚ_[p]) ≠ 0 := by
      intro hk; apply hm_ne; simp [hk]
    rw [Int.cast_mul, Int.cast_natCast, Padic.valuation_mul (Nat.cast_ne_zero.mpr hp.ne_zero) hk0,
      Padic.valuation_p]
    have hkn : (0 : ℤ) ≤ (k : ℚ_[p]).valuation := by
      have : ((k : ℤ_[p]) : ℚ_[p]) = (k : ℚ_[p]) := by simp
      rw [← this]; exact PadicInt.valuation_coe_nonneg
    linarith
  have hlt2 : (m : ℚ_[p]).valuation < 2 := by
    by_contra hge2
    push Not at hge2
    have hmem : (m : ℤ_[p]) ∈ (Ideal.span {(p : ℤ_[p]) ^ 2} : Ideal ℤ_[p]) := by
      have hm0i : (m : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hm0
      rw [PadicInt.mem_span_pow_iff_le_valuation _ hm0i 2]
      have hcoe : ((m : ℤ_[p]) : ℚ_[p]).valuation = (m : ℤ_[p]).valuation := PadicInt.valuation_coe _
      have hmc : ((m : ℤ_[p]) : ℚ_[p]) = (m : ℚ_[p]) := by simp
      rw [hmc] at hcoe
      omega
    rw [← PadicInt.ker_toZModPow 2] at hmem
    have h0 : (m : ZMod (p ^ 2)) = 0 := by
      simpa [map_intCast] using hmem
    have hd : ((p ^ 2 : ℕ) : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m (p ^ 2)).mp h0
    exact hd2 (by simpa using hd)
  omega

/-- Lema auxiliar: para `p` primo ímpar, `(2 : ℚ_[p]).valuation = 0`. -/
private lemma padic_val_two_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ℚ_[p]).valuation = 0 := by
  have hp : p.Prime := Fact.out
  have h2u : IsUnit (2 : ℤ_[p]) := by
    by_contra hnu
    have hmem : (2 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    have h20 : (2 : ZMod p) = 0 := by
      have hm : PadicInt.toZMod (2 : ℤ_[p]) = 0 := hmem
      simpa [map_ofNat] using hm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
  have hnorm : ‖(2 : ℚ_[p])‖ = 1 := by
    have hcoe : ((2 : ℤ_[p]) : ℚ_[p]) = (2 : ℚ_[p]) := rfl
    rw [← hcoe, PadicInt.padic_norm_e_of_padicInt]
    exact PadicInt.isUnit_iff.mp h2u
  have h20 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  rw [Padic.norm_eq_zpow_neg_valuation h20] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hz : -(2 : ℚ_[p]).valuation = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p : ℝ) ^ (-(2 : ℚ_[p]).valuation) < 1 := zpow_lt_one_of_neg₀ hp1 hlt
      linarith
    · have : 1 < (p : ℝ) ^ (-(2 : ℚ_[p]).valuation) := one_lt_zpow₀ hp1 hgt
      linarith
  omega

/-- Lema auxiliar: se `z ≠ 0` e `z.valuation > 0`, então `‖z‖ < 1`. -/
private lemma padic_norm_lt_one_of_val_pos {p : ℕ} [Fact p.Prime] {z : ℚ_[p]}
    (hz : z ≠ 0) (hv : 0 < z.valuation) : ‖z‖ < 1 := by
  have hp : p.Prime := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation hz]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.one_lt) (by omega)

/-- Lema auxiliar: se `z = u * t^2` (`t ≠ 0`), então `z.valuation` e `u.valuation` têm mesma paridade. -/
private lemma padic_val_parity_of_isSquare_mul {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (a * b)) :
    Even a.valuation ↔ Even b.valuation := by
  obtain ⟨t, ht⟩ := hsq
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp [mul_eq_zero, ha, hb] at ht
  have hv : (a * b).valuation = (t * t).valuation := congrArg Padic.valuation ht
  rw [Padic.valuation_mul ha hb, Padic.valuation_mul ht0 ht0] at hv
  constructor <;> rintro ⟨k, hk⟩
  · refine ⟨t.valuation - k, ?_⟩; omega
  · refine ⟨t.valuation - k, ?_⟩; omega

/-- **Teorema p-ádico nos primos ímpares `p ∣ n` (solidez exata em `ℚ_[p]`).**
    Para todo primo ímpar `p` com `p ∣ n` e `p² ∤ n`, e todo ponto afim `(x, y) ∈ E^(n)(ℚ_[p])`
    com `x ∉ {0, n, -2}`:
    - se `v_p(x)` é par, então `x + 2` é quadrado em `ℚ_[p]`;
    - se `v_p(x)` é ímpar, então `2(x + 2)` é quadrado em `ℚ_[p]`. -/
theorem frey_padic_oddN_sound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℤ}
    (hpn : (p : ℤ) ∣ n) (hp2n : ¬ ((p : ℤ) ^ 2) ∣ n)
    {x y : ℚ_[p]} (hcurve : y ^ 2 = x * (x - (n : ℚ_[p])) * (x + 2))
    (hx0 : x ≠ 0) (hxn : x ≠ (n : ℚ_[p])) (hx2 : x ≠ -2) :
    (Even x.valuation ∧ IsSquare (x + 2)) ∨
    (¬ Even x.valuation ∧ IsSquare (2 * (x + 2))) := by
  have hp : p.Prime := Fact.out
  have hxn0 : x - (n : ℚ_[p]) ≠ 0 := sub_ne_zero.mpr hxn
  have hx20 : x + 2 ≠ 0 := fun h => hx2 (eq_neg_of_add_eq_zero_left h)
  have hy0 : y ≠ 0 := by
    intro hy; subst hy; simp [hx0, hxn0, hx20] at hcurve
  obtain ⟨hvn, hn0⟩ := padic_val_eq_one (p := p) hpn hp2n
  have hv2 : (2 : ℚ_[p]).valuation = 0 := padic_val_two_eq_zero hp2
  -- Relação de valorações da curva: 2 * v(y) = v(x) + v(x - n) + v(x + 2)
  have hval_curve : 2 * y.valuation = x.valuation + (x - (n : ℚ_[p])).valuation + (x + 2).valuation := by
    have h1 : (y ^ 2).valuation = (x * (x - (n : ℚ_[p])) * (x + 2)).valuation :=
      congrArg Padic.valuation hcurve
    rw [sq, Padic.valuation_mul hy0 hy0, Padic.valuation_mul (mul_ne_zero hx0 hxn0) hx20,
      Padic.valuation_mul hx0 hxn0] at h1
    omega
  -- Análise de casos por sinal de v_p(x)
  rcases lt_trichotomy x.valuation 0 with hlt | heq | hgt
  · -- Caso 1: v_p(x) < 0
    have hvnx : 0 < (-(n : ℚ_[p]) / x).valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hn0) hx0, padic_val_neg, hvn]; omega
    have hv2x : 0 < ((2 : ℚ_[p]) / x).valuation := by
      rw [padic_val_div (by norm_num) hx0, hv2]; omega
    have hsq_n : IsSquare (1 + -(n : ℚ_[p]) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hn0) hx0) hvnx)
    have hsq_2 : IsSquare (1 + (2 : ℚ_[p]) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (by norm_num) hx0) hv2x)
    have h_xn : x - (n : ℚ_[p]) = x * (1 + -(n : ℚ_[p]) / x) := by field_simp [hx0]; ring
    have h_x2 : x + 2 = x * (1 + (2 : ℚ_[p]) / x) := by field_simp [hx0]
    have hsq_prod : IsSquare (x * (x * (1 + -(n : ℚ_[p]) / x)) * (x * (1 + (2 : ℚ_[p]) / x))) := by
      rw [← h_xn, ← h_x2, ← hcurve, sq]; exact ⟨y, rfl⟩
    -- Como (1 - n/x) e (1 + 2/x) são quadrados e x^2 é quadrado, x é quadrado!
    have hsq_x : IsSquare x := by
      obtain ⟨r1, hr1⟩ := hsq_n
      obtain ⟨r2, hr2⟩ := hsq_2
      have hfactor : x * (x * (1 + -(n : ℚ_[p]) / x)) * (x * (1 + (2 : ℚ_[p]) / x)) =
          (x * r1 * r2) * (x * r1 * r2) * x := by
        rw [hr1, hr2]; ring
      rw [hfactor] at hsq_prod
      have hxr0 : x * r1 * r2 ≠ 0 := by
        intro h0
        have : x * (x - (n : ℚ_[p])) * (x + 2) = 0 := by
          rw [h_xn, h_x2, hfactor, h0]; ring
        rw [← hcurve] at this
        exact hy0 (eq_zero_of_pow_eq_zero this)
      exact isSquare_of_mul_right (mul_ne_zero hxr0 hxr0) ⟨x * r1 * r2, rfl⟩ hsq_prod
    left
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht⟩ := hsq_x
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx0 ht
      have : x.valuation = t.valuation + t.valuation := by
        rw [ht, Padic.valuation_mul ht0 ht0]
      exact ⟨t.valuation, this⟩
    · rw [h_x2]
      exact isSquare_mul hsq_x hsq_2
  · -- Caso 2: v_p(x) = 0
    have hvnx : 0 < (-(n : ℚ_[p]) / x).valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hn0) hx0, padic_val_neg, hvn, heq]; omega
    have hsq_n : IsSquare (1 + -(n : ℚ_[p]) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hn0) hx0) hvnx)
    have h_xxn : x * (x - (n : ℚ_[p])) = x * x * (1 + -(n : ℚ_[p]) / x) := by
      field_simp [hx0]; ring
    have hsq_xxn : IsSquare (x * (x - (n : ℚ_[p]))) := by
      rw [h_xxn]; exact isSquare_mul ⟨x, rfl⟩ hsq_n
    have hsq_x2 : IsSquare (x + 2) :=
      isSquare_of_mul_right (mul_ne_zero hx0 hxn0) hsq_xxn ⟨y, by rw [← sq, hcurve]⟩
    left
    exact ⟨by rw [heq]; exact ⟨0, rfl⟩, hsq_x2⟩
  · -- Caso 3: v_p(x) > 0
    have hvx2 : 0 < (x / 2).valuation := by
      rw [padic_val_div hx0 (by norm_num), hv2]; omega
    have hsq_1x2 : IsSquare (1 + x / 2) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero hx0 (by norm_num)) hvx2)
    have h2x2 : 2 * (x + 2) = 2 * 2 * (1 + x / 2) := by ring
    have hsq_2x2 : IsSquare (2 * (x + 2)) := by
      rw [h2x2]; exact isSquare_mul ⟨2, rfl⟩ hsq_1x2
    -- Resta mostrar que v_p(x) é ímpar
    have hv_x2 : (x + 2).valuation = 0 := by
      have hlt2 : ‖x‖ < ‖(2 : ℚ_[p])‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation (by norm_num : (2 : ℚ_[p]) ≠ 0), hv2,
            neg_zero, zpow_zero]
        exact padic_norm_lt_one_of_val_pos hx0 hgt
      have hnorm : ‖x + 2‖ = 1 := by
        rw [padic_norm_add_eq_right hlt2,
            Padic.norm_eq_zpow_neg_valuation (by norm_num : (2 : ℚ_[p]) ≠ 0), hv2]
        simp
      rw [Padic.norm_eq_zpow_neg_valuation hx20] at hnorm
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (p : ℝ) ^ (-(x + 2).valuation) := one_lt_zpow₀ hp1 (by omega)
        linarith
      · have : (p : ℝ) ^ (-(x + 2).valuation) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
        linarith
    have hodd : ¬ Even x.valuation := by
      by_cases hx1 : x.valuation = 1
      · rw [hx1]; decide
      · have hxge2 : 2 ≤ x.valuation := by omega
        have hltn : ‖x‖ < ‖-(n : ℚ_[p])‖ := by
          rw [Padic.norm_eq_zpow_neg_valuation hx0,
              Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hn0),
              padic_val_neg, hvn]
          exact zpow_lt_zpow_right₀ (by exact_mod_cast hp.one_lt) (by omega)
        have hv_xn : (x - (n : ℚ_[p])).valuation = 1 := by
          have hnorm : ‖x - (n : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) := by
            rw [sub_eq_add_neg, padic_norm_add_eq_right hltn,
                Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hn0),
                padic_val_neg, hvn]
          rw [Padic.norm_eq_zpow_neg_valuation hxn0] at hnorm
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
          have := (zpow_right_inj₀ (by positivity) (ne_of_gt hp1)).mp hnorm
          omega
        intro ⟨k, hk⟩
        omega
    right
    exact ⟨hodd, hsq_2x2⟩

/-- **Ponte direta para `oddSolvableN` (símbolo de Legendre):**
    Se `(d₁, d₃) ∈ ℤ²` representam as classes de quadrado de `(x, x + 2)` em `ℚ_[p]` (com `p² ∤ d₁`
    e `p ∤ d₃`), então todo ponto `(x, y) ∈ E^(n)(ℚ_[p])` satisfaz a condição de Legendre exata
    de `DescidaLocalSel2Frey.oddSolvableN`. -/
theorem frey_padic_implies_oddSolvableN {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n d1 d3 : ℤ}
    (hpn : (p : ℤ) ∣ n) (hp2n : ¬ ((p : ℤ) ^ 2) ∣ n)
    (hd1_ne : d1 ≠ 0) (hd1_sqf : ¬ ((p : ℤ) ^ 2) ∣ d1) (hd3_cop : ¬ (p : ℤ) ∣ d3)
    {x y : ℚ_[p]} (hcurve : y ^ 2 = x * (x - (n : ℚ_[p])) * (x + 2))
    (hx0 : x ≠ 0) (hxn : x ≠ (n : ℚ_[p])) (hx2 : x ≠ -2)
    (hrep1 : IsSquare (x * (d1 : ℚ_[p]))) (hrep3 : IsSquare ((x + 2) * (d3 : ℚ_[p]))) :
    if (p : ℤ) ∣ d1 then legendreSym p (2 * d3) = 1 else legendreSym p d3 = 1 := by
  have hp : p.Prime := Fact.out
  have hd1q : (d1 : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hd1_ne
  have hx20 : x + 2 ≠ 0 := fun h => hx2 (eq_neg_of_add_eq_zero_left h)
  have hpar := padic_val_parity_of_isSquare_mul hx0 hd1q hrep1
  have hsound := frey_padic_oddN_sound hp2 hpn hp2n hcurve hx0 hxn hx2
  split_ifs with hpd1
  · -- p ∣ d1 ⇒ v_p(d1) = 1 (ímpar) ⇒ v_p(x) ímpar ⇒ 2(x + 2) quadrado ⇒ 2*d3 quadrado em ℚ_[p]
    obtain ⟨hvd1, _⟩ := padic_val_eq_one (p := p) hpd1 hd1_sqf
    have hodd_d1 : ¬ Even (d1 : ℚ_[p]).valuation := by rw [hvd1]; decide
    have hodd_x : ¬ Even x.valuation := fun he => hodd_d1 (hpar.mp he)
    have hsq_2x2 : IsSquare (2 * (x + 2)) := by
      rcases hsound with ⟨he, _⟩ | ⟨_, h2⟩
      · exact absurd he hodd_x
      · exact h2
    have hsq_2d3 : IsSquare ((2 * d3 : ℤ) : ℚ_[p]) := by
      have h1 : IsSquare (2 * (x + 2) * ((x + 2) * (d3 : ℚ_[p]))) := hsq_2x2.mul hrep3
      have heq : 2 * (x + 2) * ((x + 2) * (d3 : ℚ_[p])) = ((x + 2) * (x + 2)) * ((2 * d3 : ℤ) : ℚ_[p]) := by
        push_cast; ring
      rw [heq] at h1
      exact isSquare_of_mul_right (mul_ne_zero hx20 hx20) ⟨x + 2, rfl⟩ h1
    have hcop2d3 : ¬ (p : ℤ) ∣ (2 * d3) := by
      intro hd
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with h2 | h3
      · have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h2)
        exact hp2 (le_antisymm hle hp.two_le)
      · exact hd3_cop h3
    exact (padic_intCast_isSquare_iff_legendre hp2 hcop2d3).mp hsq_2d3
  · -- p ∤ d1 ⇒ v_p(d1) = 0 (par) ⇒ v_p(x) par ⇒ x + 2 quadrado ⇒ d3 quadrado em ℚ_[p]
    have hvd1 : (d1 : ℚ_[p]).valuation = 0 := by
      have hmod : (d1 : ZMod p) ≠ 0 := fun h0 =>
        hpd1 ((ZMod.intCast_zmod_eq_zero_iff_dvd d1 p).mp h0)
      have hu : IsUnit (d1 : ℤ_[p]) := by
        by_contra hnu
        have hmem : (d1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
        rw [← PadicInt.ker_toZMod] at hmem
        exact hmod (by simpa using hmem)
      have hnorm : ‖(d1 : ℚ_[p])‖ = 1 := by
        have hcoe : ((d1 : ℤ_[p]) : ℚ_[p]) = (d1 : ℚ_[p]) := by simp
        rw [← hcoe, PadicInt.padic_norm_e_of_padicInt]
        exact PadicInt.isUnit_iff.mp hu
      rw [Padic.norm_eq_zpow_neg_valuation hd1q] at hnorm
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (p : ℝ) ^ (-(d1 : ℚ_[p]).valuation) := one_lt_zpow₀ hp1 (by omega); linarith
      · have : (p : ℝ) ^ (-(d1 : ℚ_[p]).valuation) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega); linarith
    have heven_x : Even x.valuation := hpar.mpr (by rw [hvd1]; exact ⟨0, rfl⟩)
    have hsq_x2 : IsSquare (x + 2) := by
      rcases hsound with ⟨_, h1⟩ | ⟨ho, _⟩
      · exact h1
      · exact absurd heven_x ho
    have hsq_d3 : IsSquare (d3 : ℚ_[p]) :=
      isSquare_of_mul_right hx20 hsq_x2 hrep3
    exact (padic_intCast_isSquare_iff_legendre hp2 hd3_cop).mp hsq_d3

/-- **Teorema q-ádico nos primos ímpares `q ∣ n + 2` (solidez exata em `ℚ_[q]`).**
    Para todo primo ímpar `q` com `q ∣ n + 2` e `q² ∤ n + 2`, e todo ponto afim `(x, y) ∈ E^(n)(ℚ_[q])`
    com `x ∉ {0, n, -2}`:
    - se `v_q(x + 2)` é par, então `x` é quadrado em `ℚ_[q]`;
    - se `v_q(x + 2)` é ímpar, então `-2x` é quadrado em `ℚ_[q]`. -/
theorem frey_padic_oddN2_sound {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {n : ℤ}
    (hqn : (q : ℤ) ∣ (n + 2)) (hq2n : ¬ ((q : ℤ) ^ 2) ∣ (n + 2))
    {x y : ℚ_[q]} (hcurve : y ^ 2 = x * (x - (n : ℚ_[q])) * (x + 2))
    (hx0 : x ≠ 0) (hxn : x ≠ (n : ℚ_[q])) (hx2 : x ≠ -2) :
    (Even (x + 2).valuation ∧ IsSquare x) ∨
    (¬ Even (x + 2).valuation ∧ IsSquare (-2 * x)) := by
  have hq : q.Prime := Fact.out
  let x' : ℚ_[q] := x + 2
  let m : ℤ := n + 2
  have hx'0 : x' ≠ 0 := fun h => hx2 (eq_neg_of_add_eq_zero_left h)
  have hx'm : x' - (m : ℚ_[q]) ≠ 0 := by
    have : x' - (m : ℚ_[q]) = x - (n : ℚ_[q]) := by simp [x', m]
    rw [this]; exact sub_ne_zero.mpr hxn
  have hcurve' : y ^ 2 = x' * (x' - (m : ℚ_[q])) * x := by
    have h1 : x' - (m : ℚ_[q]) = x - (n : ℚ_[q]) := by simp [x', m]
    rw [h1, hcurve]; ring
  have hy0 : y ≠ 0 := by
    intro hy; subst hy; simp [hx'0, hx'm, hx0] at hcurve'
  obtain ⟨hvm, hm0⟩ := padic_val_eq_one (p := q) hqn hq2n
  have hv2 : (2 : ℚ_[q]).valuation = 0 := padic_val_two_eq_zero hq2
  have hval_curve : 2 * y.valuation = x'.valuation + (x' - (m : ℚ_[q])).valuation + x.valuation := by
    have h1 : (y ^ 2).valuation = (x' * (x' - (m : ℚ_[q])) * x).valuation :=
      congrArg Padic.valuation hcurve'
    rw [sq, Padic.valuation_mul hy0 hy0, Padic.valuation_mul (mul_ne_zero hx'0 hx'm) hx0,
      Padic.valuation_mul hx'0 hx'm] at h1
    omega
  rcases lt_trichotomy x'.valuation 0 with hlt | heq | hgt
  · -- Caso 1: v_q(x + 2) < 0
    have hvmx : 0 < (-(m : ℚ_[q]) / x').valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hm0) hx'0, padic_val_neg, hvm]; omega
    have hv2x : 0 < (-(2 : ℚ_[q]) / x').valuation := by
      rw [padic_val_div (by norm_num) hx'0, padic_val_neg, hv2]; omega
    have hsq_m : IsSquare (1 + -(m : ℚ_[q]) / x') :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hm0) hx'0) hvmx)
    have hsq_2 : IsSquare (1 + -(2 : ℚ_[q]) / x') :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (by norm_num) hx'0) hv2x)
    have h_xm : x' - (m : ℚ_[q]) = x' * (1 + -(m : ℚ_[q]) / x') := by field_simp [hx'0]; ring
    have h_x : x = x' * (1 + -(2 : ℚ_[q]) / x') := by
      have : x = x' - 2 := by simp [x']
      rw [this]; field_simp [hx'0]; ring
    have hsq_prod : IsSquare (x' * (x' * (1 + -(m : ℚ_[q]) / x')) * (x' * (1 + -(2 : ℚ_[q]) / x'))) := by
      rw [← h_xm, ← h_x, ← hcurve', sq]; exact ⟨y, rfl⟩
    have hsq_x' : IsSquare x' := by
      obtain ⟨r1, hr1⟩ := hsq_m
      obtain ⟨r2, hr2⟩ := hsq_2
      have hfactor : x' * (x' * (1 + -(m : ℚ_[q]) / x')) * (x' * (1 + -(2 : ℚ_[q]) / x')) =
          (x' * r1 * r2) * (x' * r1 * r2) * x' := by rw [hr1, hr2]; ring
      rw [hfactor] at hsq_prod
      have hxr0 : x' * r1 * r2 ≠ 0 := by
        intro h0
        have : x' * (x' - (m : ℚ_[q])) * x = 0 := by rw [h_xm, h_x, hfactor, h0]; ring
        rw [← hcurve'] at this
        exact hy0 (eq_zero_of_pow_eq_zero this)
      exact isSquare_of_mul_right (mul_ne_zero hxr0 hxr0) ⟨x' * r1 * r2, rfl⟩ hsq_prod
    left
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht⟩ := hsq_x'
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx'0 ht
      exact ⟨t.valuation, by change x'.valuation = _; rw [ht, Padic.valuation_mul ht0 ht0]⟩
    · rw [h_x]; exact isSquare_mul hsq_x' hsq_2
  · -- Caso 2: v_q(x + 2) = 0
    have hvmx : 0 < (-(m : ℚ_[q]) / x').valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hm0) hx'0, padic_val_neg, hvm, heq]; omega
    have hsq_m : IsSquare (1 + -(m : ℚ_[q]) / x') :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hm0) hx'0) hvmx)
    have h_xxm : x' * (x' - (m : ℚ_[q])) = x' * x' * (1 + -(m : ℚ_[q]) / x') := by
      field_simp [hx'0]; ring
    have hsq_xxm : IsSquare (x' * (x' - (m : ℚ_[q]))) := by
      rw [h_xxm]; exact isSquare_mul ⟨x', rfl⟩ hsq_m
    have hsq_x : IsSquare x :=
      isSquare_of_mul_right (mul_ne_zero hx'0 hx'm) hsq_xxm ⟨y, by rw [← sq, hcurve']⟩
    left
    exact ⟨by change Even x'.valuation; rw [heq]; exact ⟨0, rfl⟩, hsq_x⟩
  · -- Caso 3: v_q(x + 2) > 0
    have hvx2 : 0 < (-(x' / 2)).valuation := by
      rw [padic_val_neg, padic_val_div hx'0 (by norm_num), hv2]; omega
    have hsq_1x2 : IsSquare (1 + -(x' / 2)) :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (neg_ne_zero.mpr (div_ne_zero hx'0 (by norm_num))) hvx2)
    have h2x : -2 * x = 2 * 2 * (1 + -(x' / 2)) := by simp [x']; ring
    have hsq_2x : IsSquare (-2 * x) := by
      rw [h2x]; exact isSquare_mul ⟨2, rfl⟩ hsq_1x2
    have hv_x : x.valuation = 0 := by
      have hlt2 : ‖x'‖ < ‖-(2 : ℚ_[q])‖ := by
        rw [norm_neg, Padic.norm_eq_zpow_neg_valuation (by norm_num : (2 : ℚ_[q]) ≠ 0), hv2,
            neg_zero, zpow_zero]
        exact padic_norm_lt_one_of_val_pos hx'0 hgt
      have hx_eq : x = x' + (-2) := by simp [x']
      have hnorm : ‖x‖ = 1 := by
        rw [hx_eq, padic_norm_add_eq_right hlt2,
            norm_neg, Padic.norm_eq_zpow_neg_valuation (by norm_num : (2 : ℚ_[q]) ≠ 0), hv2]
        simp
      rw [Padic.norm_eq_zpow_neg_valuation hx0] at hnorm
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (q : ℝ) ^ (-x.valuation) := one_lt_zpow₀ hq1 (by omega); linarith
      · have : (q : ℝ) ^ (-x.valuation) < 1 := zpow_lt_one_of_neg₀ hq1 (by omega); linarith
    have hodd : ¬ Even x'.valuation := by
      by_cases hx1 : x'.valuation = 1
      · rw [hx1]; decide
      · have hxge2 : 2 ≤ x'.valuation := by omega
        have hltm : ‖x'‖ < ‖-(m : ℚ_[q])‖ := by
          rw [Padic.norm_eq_zpow_neg_valuation hx'0,
              Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hm0),
              padic_val_neg, hvm]
          exact zpow_lt_zpow_right₀ (by exact_mod_cast hq.one_lt) (by omega)
        have hv_xm : (x' - (m : ℚ_[q])).valuation = 1 := by
          have hnorm : ‖x' - (m : ℚ_[q])‖ = (q : ℝ) ^ (-1 : ℤ) := by
            rw [sub_eq_add_neg, padic_norm_add_eq_right hltm,
                Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hm0),
                padic_val_neg, hvm]
          rw [Padic.norm_eq_zpow_neg_valuation hx'm] at hnorm
          have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
          have := (zpow_right_inj₀ (by positivity) (ne_of_gt hq1)).mp hnorm
          omega
        intro ⟨k, hk⟩
        omega
    right
    exact ⟨hodd, hsq_2x⟩

/-- **Ponte direta para `oddSolvableN2` (símbolo de Legendre):**
    Se `(d₁, d₃) ∈ ℤ²` representam as classes de quadrado de `(x, x + 2)` em `ℚ_[q]` (com `q² ∤ d₃`
    e `q ∤ d₁`), então todo ponto `(x, y) ∈ E^(n)(ℚ_[q])` satisfaz a condição de Legendre exata
    de `DescidaLocalSel2Frey.oddSolvableN2`. -/
theorem frey_padic_implies_oddSolvableN2 {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {n d1 d3 : ℤ}
    (hqn : (q : ℤ) ∣ (n + 2)) (hq2n : ¬ ((q : ℤ) ^ 2) ∣ (n + 2))
    (hd3_ne : d3 ≠ 0) (hd3_sqf : ¬ ((q : ℤ) ^ 2) ∣ d3) (hd1_cop : ¬ (q : ℤ) ∣ d1)
    {x y : ℚ_[q]} (hcurve : y ^ 2 = x * (x - (n : ℚ_[q])) * (x + 2))
    (hx0 : x ≠ 0) (hxn : x ≠ (n : ℚ_[q])) (hx2 : x ≠ -2)
    (hrep1 : IsSquare (x * (d1 : ℚ_[q]))) (hrep3 : IsSquare ((x + 2) * (d3 : ℚ_[q]))) :
    if (q : ℤ) ∣ d3 then legendreSym q (-2 * d1) = 1 else legendreSym q d1 = 1 := by
  have hq : q.Prime := Fact.out
  have hd3q : (d3 : ℚ_[q]) ≠ 0 := Int.cast_ne_zero.mpr hd3_ne
  have hx20 : x + 2 ≠ 0 := fun h => hx2 (eq_neg_of_add_eq_zero_left h)
  have hpar := padic_val_parity_of_isSquare_mul hx20 hd3q hrep3
  have hsound := frey_padic_oddN2_sound hq2 hqn hq2n hcurve hx0 hxn hx2
  split_ifs with hqd3
  · obtain ⟨hvd3, _⟩ := padic_val_eq_one (p := q) hqd3 hd3_sqf
    have hodd_d3 : ¬ Even (d3 : ℚ_[q]).valuation := by rw [hvd3]; decide
    have hodd_x2 : ¬ Even (x + 2).valuation := fun he => hodd_d3 (hpar.mp he)
    have hsq_2x : IsSquare (-2 * x) := by
      rcases hsound with ⟨he, _⟩ | ⟨_, h2⟩
      · exact absurd he hodd_x2
      · exact h2
    have hsq_2d1 : IsSquare ((-2 * d1 : ℤ) : ℚ_[q]) := by
      have h1 : IsSquare ((-2 * x) * (x * (d1 : ℚ_[q]))) := hsq_2x.mul hrep1
      have heq : (-2 * x) * (x * (d1 : ℚ_[q])) = (x * x) * ((-2 * d1 : ℤ) : ℚ_[q]) := by
        push_cast; ring
      rw [heq] at h1
      exact isSquare_of_mul_right (mul_ne_zero hx0 hx0) ⟨x, rfl⟩ h1
    have hcop2d1 : ¬ (q : ℤ) ∣ (-2 * d1) := by
      intro hd
      have hd' : (q : ℤ) ∣ (2 * d1) := by
        obtain ⟨k, hk⟩ := hd; exact ⟨-k, by linarith⟩
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).dvd_or_dvd hd' with h2 | h1
      · have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h2)
        exact hq2 (le_antisymm hle hq.two_le)
      · exact hd1_cop h1
    exact (padic_intCast_isSquare_iff_legendre hq2 hcop2d1).mp hsq_2d1
  · have hvd3 : (d3 : ℚ_[q]).valuation = 0 := by
      have hmod : (d3 : ZMod q) ≠ 0 := fun h0 =>
        hqd3 ((ZMod.intCast_zmod_eq_zero_iff_dvd d3 q).mp h0)
      have hu : IsUnit (d3 : ℤ_[q]) := by
        by_contra hnu
        have hmem : (d3 : ℤ_[q]) ∈ IsLocalRing.maximalIdeal ℤ_[q] := hnu
        rw [← PadicInt.ker_toZMod] at hmem
        exact hmod (by simpa using hmem)
      have hnorm : ‖(d3 : ℚ_[q])‖ = 1 := by
        have hcoe : ((d3 : ℤ_[q]) : ℚ_[q]) = (d3 : ℚ_[q]) := by simp
        rw [← hcoe, PadicInt.padic_norm_e_of_padicInt]
        exact PadicInt.isUnit_iff.mp hu
      rw [Padic.norm_eq_zpow_neg_valuation hd3q] at hnorm
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (q : ℝ) ^ (-(d3 : ℚ_[q]).valuation) := one_lt_zpow₀ hq1 (by omega); linarith
      · have : (q : ℝ) ^ (-(d3 : ℚ_[q]).valuation) < 1 := zpow_lt_one_of_neg₀ hq1 (by omega); linarith
    have heven_x2 : Even (x + 2).valuation := hpar.mpr (by rw [hvd3]; exact ⟨0, rfl⟩)
    have hsq_x : IsSquare x := by
      rcases hsound with ⟨_, h1⟩ | ⟨ho, _⟩
      · exact h1
      · exact absurd heven_x2 ho
    have hsq_d1 : IsSquare (d1 : ℚ_[q]) :=
      isSquare_of_mul_right hx0 hsq_x hrep1
    exact (padic_intCast_isSquare_iff_legendre hq2 hd1_cop).mp hsq_d1

/-! ## 4. Lugar 2-ádico `ℚ_[2]` para `n ≡ 5 (mod 8)`: Solidez e Completude (`↔`) -/

/-- Parte unidade 2-ádica `z * 2^{-v_2(z)} ∈ ℤ_[2]` de qualquer `z ≠ 0` em `ℚ_[2]`. -/
noncomputable def unitPart2 {z : ℚ_[2]} (hz : z ≠ 0) : ℤ_[2] :=
  ⟨z * (2 : ℚ_[2]) ^ (-z.valuation), by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hz, padic2_norm_two_zpow, neg_neg]
    norm_cast
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp⟩

/-- Classe de quadrado canônica em `ℚ_[2]ˣ / (ℚ_[2]ˣ)²`, representada por
    `(paridade de v_2, unidade mod 8)` em `Bool × ZMod 8`. -/
noncomputable def q2SqClass {z : ℚ_[2]} (hz : z ≠ 0) : Bool × ZMod 8 :=
  (z.valuation % 2 != 0, PadicInt.toZModPow 3 (unitPart2 hz))

/-- A unidade 2-ádica `unitPart2 hz` tem norma 1, logo é unidade em `ℤ_[2]`. -/
private lemma unitPart_isUnit {z : ℚ_[2]} (hz : z ≠ 0) : IsUnit (unitPart2 hz) := by
  rw [PadicInt.isUnit_iff]
  change ‖z * (2 : ℚ_[2]) ^ (-z.valuation)‖ = 1
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hz, padic2_norm_two_zpow, neg_neg]
  norm_cast
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

/-- O conjunto exato dos 8 pares de classes de quadrado em `(ℚ_[2]ˣ / (ℚ_[2]ˣ)²)²`
    permitidos por `DescidaLocalSel2Frey.q2SolvableMod8Five` para `n ≡ 5 (mod 8)`. -/
def q2ValidPair (c1 c3 : Bool × ZMod 8) : Prop :=
  (c1 = (false, 1) ∧ c3 = (false, 1)) ∨
  (c1 = (false, 1) ∧ c3 = (false, 3)) ∨
  (c1 = (false, 5) ∧ c3 = (false, 5)) ∨
  (c1 = (false, 5) ∧ c3 = (false, 7)) ∨
  (c1 = (true,  3) ∧ c3 = (true,  1)) ∨
  (c1 = (true,  3) ∧ c3 = (true,  3)) ∨
  (c1 = (true,  7) ∧ c3 = (true,  5)) ∨
  (c1 = (true,  7) ∧ c3 = (true,  7))

/-- Equivalência exata entre `q2ValidPair` e o predicado `q2SolvableMod8Five` de `DescidaLocalSel2Frey`:
    um par de inteiros ímpares `(u, w)` com `(sgn, a1, a3)` dá `d1 = ±2^{a1} u`, `d3 = 2^{a3} w`
    em `q2ValidPair` se e só se `q2SolvableMod8Five sgn a1 a3 u w = true`. -/
theorem q2ValidPair_iff_q2SolvableMod8Five (sgn a1 a3 : Bool) (u w : ZMod 8)
    (hu : IsUnit u) (hw : IsUnit w) :
    let d1u : ZMod 8 := (if sgn then 1 else -1) * u
    let isSplit (m : ZMod 8) : Bool := (m == 1) || (m == 3)
    let q2Sign := (isSplit u == isSplit w)
    let q2Exp2 := if q2Sign then !(u == 1 || u == 5) else (u == 1 || u == 5)
    q2ValidPair (a1, d1u) (a3, w) ↔
      ((a1 == a3) && (sgn == q2Sign) && (a1 == q2Exp2)) = true := by
  have hu' : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := by
    have h : ∀ t : ZMod 8, IsUnit t → t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
    exact h u hu
  have hw' : w = 1 ∨ w = 3 ∨ w = 5 ∨ w = 7 := by
    have h : ∀ t : ZMod 8, IsUnit t → t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
    exact h w hw
  unfold q2ValidPair
  rcases hu' with rfl | rfl | rfl | rfl <;>
  rcases hw' with rfl | rfl | rfl | rfl <;>
  cases sgn <;> cases a1 <;> cases a3 <;> decide

/-- Lema auxiliar: em `ℤ_[2]`, se `toZModPow 3 w` é unidade em `ZMod 8`, então `w` é unidade em `ℤ_[2]`. -/
private lemma padic2_isUnit_of_toZModPow3 {w : ℤ_[2]} (hw : IsUnit (PadicInt.toZModPow 3 w)) :
    IsUnit w := by
  by_contra hnu
  have hv : 1 ≤ w.valuation := by
    by_cases h0 : w = 0
    · exfalso; subst h0; rw [map_zero] at hw; exact absurd hw (by decide)
    · have hlt : ‖w‖ < 1 := PadicInt.not_isUnit_iff.mp hnu
      rw [PadicInt.norm_eq_zpow_neg_valuation h0] at hlt
      by_contra hlt1
      have hv0 : w.valuation = 0 := by omega
      rw [hv0] at hlt; simp at hlt
  have hmem : w ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} : Ideal ℤ_[2]) := by
    by_cases h0 : w = 0
    · rw [h0]; exact Ideal.zero_mem _
    · exact (PadicInt.mem_span_pow_iff_le_valuation w h0 1).mpr hv
  have hto1 : PadicInt.toZModPow 1 w = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 1]; exact hmem
  have hcast : ZMod.cast (PadicInt.toZModPow 3 w) = (0 : ZMod (2 ^ 1)) := by
    rw [← hto1]; exact PadicInt.cast_toZModPow (p := 2) 1 3 (by norm_num) w
  have hno : ∀ t : ZMod 8, IsUnit t → ZMod.cast t ≠ (0 : ZMod 2) := by decide
  exact hno (PadicInt.toZModPow 3 w) hw hcast

/-- Lema auxiliar: se `z = 2^v * u` com `u : ℤ_[2]` unidade, então `z.valuation = v`. -/
private lemma padic2_val_eq_of_decomp {z : ℚ_[2]} (hz : z ≠ 0) (v : ℤ) (u : ℤ_[2]) (hu : IsUnit u)
    (heq : z = (2 : ℚ_[2]) ^ v * (u : ℚ_[2])) : z.valuation = v := by
  have hnorm : ‖z‖ = (2 : ℝ) ^ (-v) := by
    rw [heq, norm_mul, padic2_norm_two_zpow v, PadicInt.padic_norm_e_of_padicInt,
        PadicInt.isUnit_iff.mp hu, mul_one]
  rw [Padic.norm_eq_zpow_neg_valuation hz] at hnorm
  have hnorm' : (2 : ℝ) ^ (-z.valuation) = (2 : ℝ) ^ (-v) := by simpa using hnorm
  have := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hnorm'
  omega

/-- Lema auxiliar: decomposição de `z : ℚ_[2]` em `2^v * u` e reconstrução de `q2SqClass`. -/
private lemma q2SqClass_eq_of_decomp {z : ℚ_[2]} (hz : z ≠ 0) (v : ℤ) (u : ℤ_[2]) (hu : IsUnit u)
    (heq : z = (2 : ℚ_[2]) ^ v * (u : ℚ_[2])) :
    q2SqClass hz = (v % 2 != 0, PadicInt.toZModPow 3 u) := by
  have hzv : z.valuation = v := padic2_val_eq_of_decomp hz v u hu heq
  unfold q2SqClass
  have hu_eq : unitPart2 hz = u := by
    apply Subtype.ext
    change z * (2 : ℚ_[2]) ^ (-z.valuation) = (u : ℚ_[2])
    rw [hzv, heq, mul_comm ((2 : ℚ_[2]) ^ v), mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    simp
  rw [hzv, hu_eq]

/-- Lema auxiliar: produto de três `z : ℚ_[2]` é quadrado sse soma das valorações é par e produto
    das unidades mod 8 é 1. -/
private lemma padic2_mul_isSquare_iff {a b c : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsSquare (a * b * c) →
    (a.valuation + b.valuation + c.valuation) % 2 = 0 ∧
    (q2SqClass ha).2 * (q2SqClass hb).2 * (q2SqClass hc).2 = 1 := by
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; simp [ha, hb, hc] at hy
  have hval : a.valuation + b.valuation + c.valuation = 2 * y.valuation := by
    have h1 := congrArg Padic.valuation hy
    rw [Padic.valuation_mul (mul_ne_zero ha hb) hc, Padic.valuation_mul ha hb,
        Padic.valuation_mul hy0 hy0] at h1
    omega
  refine ⟨by omega, ?_⟩
  have hprod : unitPart2 ha * unitPart2 hb * unitPart2 hc = unitPart2 hy0 * unitPart2 hy0 := by
    apply Subtype.ext
    change (a * (2 : ℚ_[2]) ^ (-a.valuation)) * (b * (2 : ℚ_[2]) ^ (-b.valuation)) *
        (c * (2 : ℚ_[2]) ^ (-c.valuation)) =
        (y * (2 : ℚ_[2]) ^ (-y.valuation)) * (y * (2 : ℚ_[2]) ^ (-y.valuation))
    have hexp : (2 : ℚ_[2]) ^ (-a.valuation) * (2 : ℚ_[2]) ^ (-b.valuation) * (2 : ℚ_[2]) ^ (-c.valuation) =
        (2 : ℚ_[2]) ^ (-y.valuation) * (2 : ℚ_[2]) ^ (-y.valuation) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
      congr 1; omega
    calc
      (a * (2 : ℚ_[2]) ^ (-a.valuation)) * (b * (2 : ℚ_[2]) ^ (-b.valuation)) *
          (c * (2 : ℚ_[2]) ^ (-c.valuation))
        = (a * b * c) * ((2 : ℚ_[2]) ^ (-a.valuation) * (2 : ℚ_[2]) ^ (-b.valuation) *
            (2 : ℚ_[2]) ^ (-c.valuation)) := by ring
      _ = (y * y) * ((2 : ℚ_[2]) ^ (-y.valuation) * (2 : ℚ_[2]) ^ (-y.valuation)) := by
          rw [hy, hexp]
      _ = (y * (2 : ℚ_[2]) ^ (-y.valuation)) * (y * (2 : ℚ_[2]) ^ (-y.valuation)) := by ring
  have huy_unit : IsUnit (unitPart2 hy0) := unitPart_isUnit hy0
  have hmap := congrArg (PadicInt.toZModPow 3) hprod
  rw [map_mul, map_mul, map_mul] at hmap
  have hall : ∀ t : ZMod 8, IsUnit t → t * t = 1 := by decide
  change PadicInt.toZModPow 3 (unitPart2 ha) * PadicInt.toZModPow 3 (unitPart2 hb) *
      PadicInt.toZModPow 3 (unitPart2 hc) = 1
  rw [hmap]
  exact hall _ (huy_unit.map _)

/-- **Completude 2-ádica em `ℚ_[2]` (via `hensels_lemma`):**
    Para TODO `n : ℤ` com `n ≡ 5 (mod 8)` e CADA UM dos 8 pares `(c₁, c₃)` em `q2ValidPair`,
    existe um ponto afim explícito `(x, y) ∈ E^(n)(ℚ_[2])` (`x ∉ {0, n, -2}`) cujas classes de
    quadrado de `(x, x + 2)` em `ℚ_[2]ˣ / (ℚ_[2]ˣ)²` são exatamente `(c₁, c₃)`. -/
theorem frey_padic2_complete {n : ℤ} (hn : n % 8 = 5) {c1 c3 : Bool × ZMod 8}
    (hvalid : q2ValidPair c1 c3) :
    ∃ (x y : ℚ_[2]) (hx0 : x ≠ 0) (_ : x ≠ (n : ℚ_[2])) (hx2 : x + 2 ≠ 0),
      y ^ 2 = x * (x - (n : ℚ_[2])) * (x + 2) ∧
      q2SqClass hx0 = c1 ∧ q2SqClass hx2 = c3 := by
  -- Helper para construir um ponto a partir de x racional = 2^vx * ux com x - n = 2^vn * un, x + 2 = 2^v2 * u2
  have mkPoint : ∀ (x : ℚ_[2]) (vx vn v2 : ℤ) (ux un u2 : ℤ),
      ux % 2 ≠ 0 → un % 2 ≠ 0 → u2 % 2 ≠ 0 →
      (vx + vn + v2) % 2 = 0 → (ux * un * u2) % 8 = 1 →
      x = (2 : ℚ_[2]) ^ vx * (ux : ℚ_[2]) →
      x - (n : ℚ_[2]) = (2 : ℚ_[2]) ^ vn * (un : ℚ_[2]) →
      x + 2 = (2 : ℚ_[2]) ^ v2 * (u2 : ℚ_[2]) →
      (vx % 2 != 0, (ux : ZMod 8)) = c1 →
      (v2 % 2 != 0, (u2 : ZMod 8)) = c3 →
      ∃ (x y : ℚ_[2]) (hx0 : x ≠ 0) (_ : x ≠ (n : ℚ_[2])) (hx2 : x + 2 ≠ 0),
        y ^ 2 = x * (x - (n : ℚ_[2])) * (x + 2) ∧
        q2SqClass hx0 = c1 ∧ q2SqClass hx2 = c3 := by
    intro x vx vn v2 ux un u2 hux hun hu2 hveven hmod8 hx hxn_eq hx2_eq hc1 hc3
    have hux0 : (ux : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hun0 : (un : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hu20 : (u2 : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hx0 : x ≠ 0 := by rw [hx]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hux0
    have hxn : x ≠ (n : ℚ_[2]) := by
      intro h; have h0 : x - (n : ℚ_[2]) = 0 := sub_eq_zero.mpr h
      rw [hxn_eq] at h0; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hun0 h0
    have hx2 : x + 2 ≠ 0 := by
      rw [hx2_eq]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hu20
    have hodd_prod : (ux * un * u2) % 2 ≠ 0 := by omega
    obtain ⟨t, ht⟩ := (padic2_intCast_isSquare_iff_mod8 hodd_prod).mpr hmod8
    let k : ℤ := (vx + vn + v2) / 2
    have hk : 2 * k = vx + vn + v2 := by omega
    let y : ℚ_[2] := (2 : ℚ_[2]) ^ k * t
    have hy : y ^ 2 = x * (x - (n : ℚ_[2])) * (x + 2) := by
      rw [hxn_eq, hx2_eq, hx]
      have h2k : ((2 : ℚ_[2]) ^ k) ^ 2 = (2 : ℚ_[2]) ^ vx * (2 : ℚ_[2]) ^ vn * (2 : ℚ_[2]) ^ v2 := by
        rw [sq, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
        congr 1; omega
      have ht2 : t ^ 2 = (ux : ℚ_[2]) * (un : ℚ_[2]) * (u2 : ℚ_[2]) := by
        rw [sq, ← ht]; push_cast; rfl
      calc y ^ 2 = ((2 : ℚ_[2]) ^ k) ^ 2 * t ^ 2 := by simp [y, mul_pow]
        _ = ((2 : ℚ_[2]) ^ vx * (2 : ℚ_[2]) ^ vn * (2 : ℚ_[2]) ^ v2) *
            ((ux : ℚ_[2]) * (un : ℚ_[2]) * (u2 : ℚ_[2])) := by rw [h2k, ht2]
        _ = (2 : ℚ_[2]) ^ vx * (ux : ℚ_[2]) * ((2 : ℚ_[2]) ^ vn * (un : ℚ_[2])) *
            ((2 : ℚ_[2]) ^ v2 * (u2 : ℚ_[2])) := by ring
    have unit_of_odd : ∀ m : ℤ, m % 2 ≠ 0 → IsUnit (m : ℤ_[2]) := by
      intro m hm
      by_contra hnu
      have hmem : (m : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hnu
      rw [← PadicInt.ker_toZMod] at hmem
      have h0 : (m : ZMod 2) = 0 := by simpa using hmem
      exact hm (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp h0))
    have hq1 : q2SqClass hx0 = c1 := by
      rw [q2SqClass_eq_of_decomp hx0 vx (ux : ℤ_[2]) (unit_of_odd ux hux) (by simpa using hx)]
      simpa [map_intCast] using hc1
    have hq3 : q2SqClass hx2 = c3 := by
      rw [q2SqClass_eq_of_decomp hx2 v2 (u2 : ℤ_[2]) (unit_of_odd u2 hu2) (by simpa using hx2_eq)]
      simpa [map_intCast] using hc3
    exact ⟨x, y, hx0, hxn, hx2, hy, hq1, hq3⟩
  have hmod8_eq : ∀ a b : ℤ, a % 8 = b % 8 → (a : ZMod 8) = (b : ZMod 8) := by
    intro a b h
    have hd : (8 : ℤ) ∣ a - b := by omega
    have h0 : ((a - b : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 8).mpr hd
    push_cast at h0; exact sub_eq_zero.mp h0
  obtain ⟨k0, rfl⟩ : ∃ k0 : ℤ, n = 8 * k0 + 5 := ⟨n / 8, by omega⟩
  rcases hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- 1. ((false, 1), (false, 1)): x = 1/16 = 2^(-4) * 1
    exact mkPoint ((2 : ℚ_[2]) ^ (-4 : ℤ)) (-4) (-4) (-4) 1 (1 - 16 * (8 * k0 + 5)) 33
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by ring) (by push_cast; norm_num; ring) (by push_cast; norm_num)
      rfl (by decide)
  · -- 2. ((false, 1), (false, 3)): x = n + 12
    exact mkPoint (((8 * k0 + 5) + 12 : ℤ) : ℚ_[2]) 0 2 0 ((8 * k0 + 5) + 12) 3 ((8 * k0 + 5) + 14)
      (by omega) (by omega) (by omega) (by omega) (by ring_nf; omega)
      (by simp) (by push_cast; ring) (by push_cast; ring)
      (by simp [hmod8_eq ((8 * k0 + 5) + 12) 1 (by omega)])
      (by simp [hmod8_eq ((8 * k0 + 5) + 14) 3 (by omega)])
  · -- 3. ((false, 5), (false, 5)): x = 5/4 = 2^(-2) * 5
    exact mkPoint ((2 : ℚ_[2]) ^ (-2 : ℤ) * 5) (-2) (-2) (-2) 5 (5 - 4 * (8 * k0 + 5)) 13
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by ring) (by push_cast; norm_num; ring) (by push_cast; norm_num)
      (by simp) (by decide)
  · -- 4. ((false, 5), (false, 7)): x = n + 48
    exact mkPoint (((8 * k0 + 5) + 48 : ℤ) : ℚ_[2]) 0 4 0 ((8 * k0 + 5) + 48) 3 ((8 * k0 + 5) + 50)
      (by omega) (by omega) (by omega) (by omega) (by ring_nf; omega)
      (by simp) (by push_cast; ring) (by push_cast; ring)
      (by simp [hmod8_eq ((8 * k0 + 5) + 48) 5 (by omega)])
      (by simp [hmod8_eq ((8 * k0 + 5) + 50) 7 (by omega)])
  · -- 5. ((true, 3), (true, 1)): x = 96 = 2^5 * 3
    exact mkPoint (96 : ℚ_[2]) 5 0 1 3 (96 - (8 * k0 + 5)) 49
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by push_cast; ring) (by push_cast; norm_num)
      (by simp) (by decide)
  · -- 6. ((true, 3), (true, 3)): x = 22 = 2^1 * 11
    exact mkPoint (22 : ℚ_[2]) 1 0 3 11 (22 - (8 * k0 + 5)) 3
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by push_cast; ring) (by push_cast; norm_num)
      (by decide) (by simp)
  · -- 7. ((true, 7), (true, 5)): x = 56 = 2^3 * 7
    exact mkPoint (56 : ℚ_[2]) 3 0 1 7 (56 - (8 * k0 + 5)) 29
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by push_cast; ring) (by push_cast; norm_num)
      (by simp) (by decide)
  · -- 8. ((true, 7), (true, 7)): x = 222 = 2^1 * 111
    exact mkPoint (222 : ℚ_[2]) 1 0 5 111 (222 - (8 * k0 + 5)) 7
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by push_cast; ring) (by push_cast; norm_num)
      (by decide) (by simp)

/-- **Solidez 2-ádica em `ℚ_[2]`:**
    Para TODO `n : ℤ` com `n ≡ 5 (mod 8)` e TODO ponto afim `(x, y) ∈ E^(n)(ℚ_[2])`
    (`x ∉ {0, n, -2}`), as classes de quadrado de `(x, x + 2)` pertencem a `q2ValidPair`
    (equivalente a `q2SolvableMod8Five`). -/
theorem frey_padic2_sound {n : ℤ} (hn : n % 8 = 5)
    {x y : ℚ_[2]} (hcurve : y ^ 2 = x * (x - (n : ℚ_[2])) * (x + 2))
    (hx0 : x ≠ 0) (hxn : x ≠ (n : ℚ_[2])) (hx20 : x + 2 ≠ 0) :
    q2ValidPair (q2SqClass hx0) (q2SqClass hx20) := by
  have hxn0 : x - (n : ℚ_[2]) ≠ 0 := sub_ne_zero.mpr hxn
  have hprod_sq : IsSquare (x * (x - (n : ℚ_[2])) * (x + 2)) := ⟨y, by rw [← sq, hcurve]⟩
  obtain ⟨hv_even, hu_prod⟩ := padic2_mul_isSquare_iff hx0 hxn0 hx20 hprod_sq
  have hn8 : (n : ZMod 8) = 5 := by
    have hd : (8 : ℤ) ∣ n - 5 := by omega
    have h0 : ((n - 5 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 5) 8).mpr hd
    push_cast at h0; exact sub_eq_zero.mp h0
  have hcoe2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
  have hcoe4 : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := rfl
  have hcoe8 : ((8 : ℤ_[2]) : ℚ_[2]) = 8 := rfl
  have hmod2 : PadicInt.toZModPow 3 (2 : ℤ_[2]) = 2 := map_ofNat _ 2
  have hmod4 : PadicInt.toZModPow 3 (4 : ℤ_[2]) = 4 := map_ofNat _ 4
  have hcoe2pow : ∀ m : ℕ, (((2 : ℤ_[2]) ^ m : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ m := fun m => by
    simp [hcoe2]
  have h2pow3_0 : ∀ m : ℕ, 3 ≤ m → PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ m) = 0 := by
    intro m hm
    rw [map_pow, map_ofNat]
    have hsplit : (2 : ZMod 8) ^ m = (2 : ZMod 8) ^ 3 * (2 : ZMod 8) ^ (m - 3) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have h80 : (2 : ZMod 8) ^ 3 = 0 := by decide
    rw [hsplit, h80, zero_mul]
  -- Unidade 2-ádica de x: ux ∈ ℤ_[2]ˣ com x = 2^v * ux
  set v : ℤ := x.valuation with hv_def
  let ux : ℤ_[2] := unitPart2 hx0
  have hux_unit : IsUnit ux := unitPart_isUnit hx0
  have hx_decomp : x = (2 : ℚ_[2]) ^ v * (ux : ℚ_[2]) := by
    change x = (2 : ℚ_[2]) ^ v * (x * (2 : ℚ_[2]) ^ (-v))
    rw [mul_comm ((2 : ℚ_[2]) ^ v), mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    simp
  have hq1_val : q2SqClass hx0 = (v % 2 != 0, PadicInt.toZModPow 3 ux) :=
    q2SqClass_eq_of_decomp hx0 v ux hux_unit hx_decomp
  have hux_u8 : IsUnit (PadicInt.toZModPow 3 ux) := hux_unit.map _
  have hmod_n : PadicInt.toZModPow 3 (n : ℤ_[2]) = 5 := by
    simpa [map_intCast] using hn8
  -- Separa os casos por valor de v = v_2(x)
  by_cases hv_lt : v ≤ -3
  · -- Caso A: v ≤ -3.
    let k1 : ℕ := (-v).toNat
    have hk1 : (k1 : ℤ) = -v := Int.toNat_of_nonneg (by omega)
    let un : ℤ_[2] := ux - (2 : ℤ_[2]) ^ k1 * (n : ℤ_[2])
    let u2 : ℤ_[2] := ux + (2 : ℤ_[2]) ^ (k1 + 1)
    have h2k1_0 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k1) = 0 := h2pow3_0 k1 (by omega)
    have h2k1s_0 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ (k1 + 1)) = 0 := h2pow3_0 (k1 + 1) (by omega)
    have hun_mod : PadicInt.toZModPow 3 un = PadicInt.toZModPow 3 ux := by
      simp [un, h2k1_0]
    have hu2_mod : PadicInt.toZModPow 3 u2 = PadicInt.toZModPow 3 ux := by
      simp [u2, h2k1s_0]
    have hun_u : IsUnit un := padic2_isUnit_of_toZModPow3 (hun_mod ▸ hux_u8)
    have hu2_u : IsUnit u2 := padic2_isUnit_of_toZModPow3 (hu2_mod ▸ hux_u8)
    have hxn_d : x - (n : ℚ_[2]) = (2 : ℚ_[2]) ^ v * (un : ℚ_[2]) := by
      rw [hx_decomp]
      have hcoe_un : (un : ℚ_[2]) = (ux : ℚ_[2]) - (2 : ℚ_[2]) ^ k1 * (n : ℚ_[2]) := by
        simp [un, hcoe2pow]
      rw [hcoe_un, mul_sub, ← mul_assoc, ← zpow_natCast, hk1,
          ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
      simp
    have hx2_d : x + 2 = (2 : ℚ_[2]) ^ v * (u2 : ℚ_[2]) := by
      rw [hx_decomp]
      have hcoe_u2 : (u2 : ℚ_[2]) = (ux : ℚ_[2]) + (2 : ℚ_[2]) ^ (k1 + 1) := by
        simp [u2, hcoe2pow]
      rw [hcoe_u2, mul_add, pow_succ, ← mul_assoc, ← zpow_natCast, hk1,
          ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
      simp
    have hqn := q2SqClass_eq_of_decomp hxn0 v un hun_u hxn_d
    have hq2 := q2SqClass_eq_of_decomp hx20 v u2 hu2_u hx2_d
    have hv_xnv : (x - (n : ℚ_[2])).valuation = v := padic2_val_eq_of_decomp hxn0 v un hun_u hxn_d
    have hv_x2v : (x + 2).valuation = v := padic2_val_eq_of_decomp hx20 v u2 hu2_u hx2_d
    rw [hv_xnv, hv_x2v] at hv_even
    have hv_ev : v % 2 = 0 := by omega
    rw [hq1_val, hqn, hq2, hun_mod, hu2_mod] at hu_prod
    have hux_eq1 : PadicInt.toZModPow 3 ux = 1 := by
      have h1 : ∀ t : ZMod 8, IsUnit t → t * t * t = 1 → t = 1 := by decide
      exact h1 _ hux_u8 hu_prod
    rw [hq1_val, hq2, hu2_mod, hux_eq1, hv_ev]
    left; simp
  · by_cases hv_m2 : v = -2
    · -- Caso B: v = -2.
      let un : ℤ_[2] := ux - 4 * (n : ℤ_[2])
      let u2 : ℤ_[2] := ux + 8
      have hun_mod : PadicInt.toZModPow 3 un = PadicInt.toZModPow 3 ux + 4 := by
        have h1 : PadicInt.toZModPow 3 un = PadicInt.toZModPow 3 ux - 4 * 5 := by
          simp [un, hmod_n, hmod4]
        rw [h1]
        have h2 : ∀ t : ZMod 8, t - 4 * 5 = t + 4 := by decide
        exact h2 _
      have hu2_mod : PadicInt.toZModPow 3 u2 = PadicInt.toZModPow 3 ux := by
        have h8 : PadicInt.toZModPow 3 (8 : ℤ_[2]) = 0 := by
          change PadicInt.toZModPow 3 ((8 : ℕ) : ℤ_[2]) = 0
          rw [map_natCast]; decide
        simp [u2, h8]
      have hun_u : IsUnit un := padic2_isUnit_of_toZModPow3 (by
        rw [hun_mod]
        have h : ∀ t : ZMod 8, IsUnit t → IsUnit (t + 4) := by decide
        exact h _ hux_u8)
      have hu2_u : IsUnit u2 := padic2_isUnit_of_toZModPow3 (hu2_mod ▸ hux_u8)
      have hxn_d : x - (n : ℚ_[2]) = (2 : ℚ_[2]) ^ (-2 : ℤ) * (un : ℚ_[2]) := by
        rw [hx_decomp, hv_m2]
        have hcoe : (un : ℚ_[2]) = (ux : ℚ_[2]) - 4 * (n : ℚ_[2]) := by
          simp [un, hcoe4]
        rw [hcoe]; norm_num; ring
      have hx2_d : x + 2 = (2 : ℚ_[2]) ^ (-2 : ℤ) * (u2 : ℚ_[2]) := by
        rw [hx_decomp, hv_m2]
        have hcoe : (u2 : ℚ_[2]) = (ux : ℚ_[2]) + 8 := by simp [u2, hcoe8]
        rw [hcoe]; norm_num; ring
      have hqn := q2SqClass_eq_of_decomp hxn0 (-2) un hun_u hxn_d
      have hq2 := q2SqClass_eq_of_decomp hx20 (-2) u2 hu2_u hx2_d
      rw [hq1_val, hqn, hq2, hun_mod, hu2_mod] at hu_prod
      have hux_eq5 : PadicInt.toZModPow 3 ux = 5 := by
        have h1 : ∀ t : ZMod 8, IsUnit t → t * (t + 4) * t = 1 → t = 5 := by decide
        exact h1 _ hux_u8 hu_prod
      rw [hq1_val, hq2, hu2_mod, hux_eq5, hv_m2]
      right; right; left; simp
    · by_cases hv_m1 : v = -1
      · -- Caso C: v = -1 (impossível: valoração total -3 ímpar).
        let un : ℤ_[2] := ux - 2 * (n : ℤ_[2])
        let u2 : ℤ_[2] := ux + 4
        have hun_u : IsUnit un := padic2_isUnit_of_toZModPow3 (by
          have h : PadicInt.toZModPow 3 un = PadicInt.toZModPow 3 ux - 2 * 5 := by
            simp [un, hmod_n, hmod2]
          rw [h]
          have h1 : ∀ t : ZMod 8, IsUnit t → IsUnit (t - 2 * 5) := by decide
          exact h1 _ hux_u8)
        have hu2_u : IsUnit u2 := padic2_isUnit_of_toZModPow3 (by
          have h : PadicInt.toZModPow 3 u2 = PadicInt.toZModPow 3 ux + 4 := by simp [u2, hmod4]
          rw [h]
          have h1 : ∀ t : ZMod 8, IsUnit t → IsUnit (t + 4) := by decide
          exact h1 _ hux_u8)
        have hxn_d : x - (n : ℚ_[2]) = (2 : ℚ_[2]) ^ (-1 : ℤ) * (un : ℚ_[2]) := by
          rw [hx_decomp, hv_m1]
          have hcoe : (un : ℚ_[2]) = (ux : ℚ_[2]) - 2 * (n : ℚ_[2]) := by simp [un, hcoe2]
          rw [hcoe]; norm_num; ring
        have hx2_d : x + 2 = (2 : ℚ_[2]) ^ (-1 : ℤ) * (u2 : ℚ_[2]) := by
          rw [hx_decomp, hv_m1]
          have hcoe : (u2 : ℚ_[2]) = (ux : ℚ_[2]) + 4 := by simp [u2, hcoe4]
          rw [hcoe]; norm_num; ring
        have hv_xnv := padic2_val_eq_of_decomp hxn0 (-1) un hun_u hxn_d
        have hv_x2v := padic2_val_eq_of_decomp hx20 (-1) u2 hu2_u hx2_d
        rw [hv_m1, hv_xnv, hv_x2v] at hv_even
        omega
      · by_cases hv_0 : v = 0
        · -- Caso D: v = 0.
          let u2 : ℤ_[2] := ux + 2
          have hu2_mod : PadicInt.toZModPow 3 u2 = PadicInt.toZModPow 3 ux + 2 := by simp [u2, hmod2]
          have hu2_u : IsUnit u2 := padic2_isUnit_of_toZModPow3 (by
            rw [hu2_mod]
            have h1 : ∀ t : ZMod 8, IsUnit t → IsUnit (t + 2) := by decide
            exact h1 _ hux_u8)
          have hx2_d : x + 2 = (2 : ℚ_[2]) ^ (0 : ℤ) * (u2 : ℚ_[2]) := by
            rw [hx_decomp, hv_0]; simp [u2, hcoe2]
          have hq2 := q2SqClass_eq_of_decomp hx20 0 u2 hu2_u hx2_d
          have hv_x2v := padic2_val_eq_of_decomp hx20 0 u2 hu2_u hx2_d
          rw [hv_0, hv_x2v] at hv_even
          let dxn : ℤ_[2] := ux - (n : ℤ_[2])
          have hdxn_coe : (dxn : ℚ_[2]) = x - (n : ℚ_[2]) := by
            rw [hx_decomp, hv_0]; simp [dxn]
          have hdxn_ne : dxn ≠ 0 := fun h0 => hxn0 (by rw [← hdxn_coe, h0]; simp)
          have hdxn_mod : PadicInt.toZModPow 3 dxn = PadicInt.toZModPow 3 ux - 5 := by
            simp [dxn, hmod_n]
          have hdxn_even : dxn.valuation % 2 = 0 := by
            have : (x - (n : ℚ_[2])).valuation = (dxn.valuation : ℤ) := by
              rw [← hdxn_coe]; exact PadicInt.valuation_coe dxn
            omega
          have val_eq_one_of_mod : ∀ hm : PadicInt.toZModPow 3 dxn = 6 ∨ PadicInt.toZModPow 3 dxn = 2,
              False := by
            intro hm
            have hlt2 : dxn.valuation < 2 := by
              by_contra hge2; push Not at hge2
              have hmem : dxn ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 2} : Ideal ℤ_[2]) :=
                (PadicInt.mem_span_pow_iff_le_valuation dxn hdxn_ne 2).mpr hge2
              have hto2 : PadicInt.toZModPow 2 dxn = 0 := by
                rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 2]; exact hmem
              have hcast := PadicInt.cast_toZModPow (p := 2) 2 3 (by norm_num) dxn
              rw [hto2] at hcast
              rcases hm with h6 | h2
              · rw [h6] at hcast; exact absurd hcast (by decide)
              · rw [h2] at hcast; exact absurd hcast (by decide)
            have hge1 : 1 ≤ dxn.valuation := by
              rw [← PadicInt.mem_span_pow_iff_le_valuation dxn hdxn_ne 1,
                  ← PadicInt.ker_toZModPow 1]
              show PadicInt.toZModPow 1 dxn = 0
              have hcast := PadicInt.cast_toZModPow (p := 2) 1 3 (by norm_num) dxn
              rw [← hcast]
              rcases hm with h6 | h2
              · rw [h6]; decide
              · rw [h2]; decide
            omega
          have hux_15 : PadicInt.toZModPow 3 ux = 1 ∨ PadicInt.toZModPow 3 ux = 5 := by
            have hcases : ∀ t : ZMod 8, IsUnit t → t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
            rcases hcases _ hux_u8 with h | h | h | h
            · exact Or.inl h
            · exact False.elim (val_eq_one_of_mod (Or.inl (by rw [hdxn_mod, h]; decide)))
            · exact Or.inr h
            · exact False.elim (val_eq_one_of_mod (Or.inr (by rw [hdxn_mod, h]; decide)))
          rw [hq1_val, hq2, hu2_mod, hv_0]
          rcases hux_15 with h1 | h5
          · rw [h1]; right; left; simp; decide
          · rw [h5]; right; right; right; left; simp; decide
        · by_cases hv_1 : v = 1
          · -- Caso E: v = 1.
            let un : ℤ_[2] := 2 * ux - (n : ℤ_[2])
            have hun_mod : PadicInt.toZModPow 3 un = 2 * PadicInt.toZModPow 3 ux - 5 := by
              simp [un, hmod_n, hmod2]
            have hun_u : IsUnit un := padic2_isUnit_of_toZModPow3 (by
              rw [hun_mod]
              have h1 : ∀ t : ZMod 8, IsUnit t → IsUnit (2 * t - 5) := by decide
              exact h1 _ hux_u8)
            have hxn_d : x - (n : ℚ_[2]) = (2 : ℚ_[2]) ^ (0 : ℤ) * (un : ℚ_[2]) := by
              rw [hx_decomp, hv_1]
              have hcoe : (un : ℚ_[2]) = 2 * (ux : ℚ_[2]) - (n : ℚ_[2]) := by simp [un, hcoe2]
              rw [hcoe]; norm_num
            have hqn := q2SqClass_eq_of_decomp hxn0 0 un hun_u hxn_d
            have hv_xnv := padic2_val_eq_of_decomp hxn0 0 un hun_u hxn_d
            rw [hv_1, hv_xnv] at hv_even
            let dx2 : ℤ_[2] := 2 * (ux + 1)
            have hdx2_coe : (dx2 : ℚ_[2]) = x + 2 := by
              rw [hx_decomp, hv_1]
              have hcoe : (dx2 : ℚ_[2]) = 2 * ((ux : ℚ_[2]) + 1) := by simp [dx2, hcoe2]
              rw [hcoe]; norm_num; ring
            have hdx2_ne : dx2 ≠ 0 := fun h0 => hx20 (by rw [← hdx2_coe, h0]; simp)
            have hdx2_val : (x + 2).valuation = (dx2.valuation : ℤ) := by
              rw [← hdx2_coe]; exact PadicInt.valuation_coe dx2
            have hdx2_mod : PadicInt.toZModPow 3 dx2 = 2 * (PadicInt.toZModPow 3 ux + 1) := by
              simp [dx2, hmod2]
            have hdx2_ge2 : 2 ≤ dx2.valuation := by
              rw [← PadicInt.mem_span_pow_iff_le_valuation dx2 hdx2_ne 2,
                  ← PadicInt.ker_toZModPow 2]
              show PadicInt.toZModPow 2 dx2 = 0
              have hcast := PadicInt.cast_toZModPow (p := 2) 2 3 (by norm_num) dx2
              rw [← hcast, hdx2_mod]
              have h1 : ∀ t : ZMod 8, IsUnit t → ZMod.cast (2 * (t + 1)) = (0 : ZMod 4) := by decide
              exact h1 _ hux_u8
            have hdx2_ge3 : 3 ≤ dx2.valuation := by omega
            have hdx2_0mod8 : PadicInt.toZModPow 3 dx2 = 0 := by
              rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 3]
              exact (PadicInt.mem_span_pow_iff_le_valuation dx2 hdx2_ne 3).mpr hdx2_ge3
            rw [hdx2_mod] at hdx2_0mod8
            have hux_37 : PadicInt.toZModPow 3 ux = 3 ∨ PadicInt.toZModPow 3 ux = 7 := by
              have h1 : ∀ t : ZMod 8, IsUnit t → 2 * (t + 1) = 0 → t = 3 ∨ t = 7 := by decide
              exact h1 _ hux_u8 hdx2_0mod8
            have hq2_par : (q2SqClass hx20).1 = true := by
              unfold q2SqClass; simp; omega
            rw [hq1_val, hqn, hun_mod] at hu_prod
            rcases hux_37 with h3 | h7
            · rw [h3] at hu_prod
              have hu3_eq : (q2SqClass hx20).2 = 3 := by
                have h1 : ∀ s : ZMod 8, (3 : ZMod 8) * (2 * 3 - 5) * s = 1 → s = 3 := by decide
                exact h1 _ hu_prod
              have hq2_eq : q2SqClass hx20 = (true, 3) := Prod.ext hq2_par hu3_eq
              rw [hq1_val, hq2_eq, h3, hv_1]
              right; right; right; right; right; left; simp
            · rw [h7] at hu_prod
              have hu3_eq : (q2SqClass hx20).2 = 7 := by
                have h1 : ∀ s : ZMod 8, (7 : ZMod 8) * (2 * 7 - 5) * s = 1 → s = 7 := by decide
                exact h1 _ hu_prod
              have hq2_eq : q2SqClass hx20 = (true, 7) := Prod.ext hq2_par hu3_eq
              rw [hq1_val, hq2_eq, h7, hv_1]
              right; right; right; right; right; right; right; simp
          · -- Caso F: v ≥ 2!
            have hv_ge2 : 2 ≤ v := by omega
            let k : ℕ := (v - 1).toNat
            have hk : (k : ℤ) = v - 1 := Int.toNat_of_nonneg (by omega)
            have hk_ge1 : 1 ≤ k := by omega
            let u2 : ℤ_[2] := (2 : ℤ_[2]) ^ k * ux + 1
            let un : ℤ_[2] := (2 : ℤ_[2]) ^ (k + 1) * ux - (n : ℤ_[2])
            have h2k_even : (PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k)).val % 2 = 0 := by
              rw [map_pow, map_ofNat]
              have hpow : (2 : ZMod 8) ^ k = 2 * (2 : ZMod 8) ^ (k - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
              rw [hpow]
              have h1 : ∀ a : ZMod 8, ((2 : ZMod 8) * a).val % 2 = 0 := by decide
              exact h1 _
            have hu2_u : IsUnit u2 := padic2_isUnit_of_toZModPow3 (by
              have h1 : PadicInt.toZModPow 3 u2 =
                  PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) * PadicInt.toZModPow 3 ux + 1 := by
                simp [u2]
              rw [h1]
              have h2 : ∀ a b : ZMod 8, a.val % 2 = 0 → IsUnit (a * b + 1) := by decide
              exact h2 _ _ h2k_even)
            have hun_u : IsUnit un := padic2_isUnit_of_toZModPow3 (by
              have h1 : PadicInt.toZModPow 3 un =
                  2 * PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) * PadicInt.toZModPow 3 ux - 5 := by
                have hpk : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ (k + 1)) =
                    2 * PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) := by
                  rw [pow_succ' (2 : ℤ_[2]), map_mul, map_ofNat]
                simp [un, hpk, hmod_n, mul_assoc]
              rw [h1]
              have h2 : ∀ a b : ZMod 8, IsUnit (2 * a * b - 5) := by decide
              exact h2 _ _)
            have hx2_d : x + 2 = (2 : ℚ_[2]) ^ (1 : ℤ) * (u2 : ℚ_[2]) := by
              rw [hx_decomp]
              have hcoe : (u2 : ℚ_[2]) = (2 : ℚ_[2]) ^ k * (ux : ℚ_[2]) + 1 := by
                simp [u2, hcoe2pow]
              rw [hcoe, mul_add, ← mul_assoc, zpow_one, ← zpow_natCast,
                  ← zpow_one_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), hk]
              have hv_eq : (1 : ℤ) + (v - 1) = v := by omega
              rw [hv_eq]; ring
            have hxn_d : x - (n : ℚ_[2]) = (2 : ℚ_[2]) ^ (0 : ℤ) * (un : ℚ_[2]) := by
              rw [hx_decomp]
              have hcoe : (un : ℚ_[2]) = (2 : ℚ_[2]) ^ (k + 1) * (ux : ℚ_[2]) - (n : ℚ_[2]) := by
                simp [un, hcoe2pow]
              rw [hcoe, zpow_zero, one_mul, pow_succ, ← zpow_natCast, hk,
                  ← zpow_add_one₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
              have hv_eq : (v - 1) + 1 = v := by omega
              rw [hv_eq]
            have hq2 := q2SqClass_eq_of_decomp hx20 1 u2 hu2_u hx2_d
            have hqn := q2SqClass_eq_of_decomp hxn0 0 un hun_u hxn_d
            have hv_x2v := padic2_val_eq_of_decomp hx20 1 u2 hu2_u hx2_d
            have hv_xnv := padic2_val_eq_of_decomp hxn0 0 un hun_u hxn_d
            rw [hv_x2v, hv_xnv] at hv_even
            have hv_ge3 : 3 ≤ v := by omega
            have hk_ge2 : 2 ≤ k := by omega
            have h2k1_0 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ (k + 1)) = 0 := h2pow3_0 (k + 1) (by omega)
            have hun_mod : PadicInt.toZModPow 3 un = 3 := by
              have h1 : PadicInt.toZModPow 3 un = 0 * PadicInt.toZModPow 3 ux - 5 := by
                simp [un, h2k1_0, hmod_n]
              rw [h1, zero_mul, zero_sub]; decide
            have hu2_15 : PadicInt.toZModPow 3 u2 = 1 ∨ PadicInt.toZModPow 3 u2 = 5 := by
              have h1 : PadicInt.toZModPow 3 u2 =
                  PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) * PadicInt.toZModPow 3 ux + 1 := by
                simp [u2]
              rw [h1]
              by_cases hk2 : k = 2
              · have h4 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) = 4 := by
                  rw [hk2, map_pow, map_ofNat]; decide
                rw [h4]
                have h5 : ∀ t : ZMod 8, IsUnit t → (4 : ZMod 8) * t + 1 = 5 := by decide
                exact Or.inr (h5 _ hux_u8)
              · have h0 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) = 0 := h2pow3_0 k (by omega)
                rw [h0, zero_mul, zero_add]; exact Or.inl rfl
            rw [hq1_val, hqn, hq2, hun_mod] at hu_prod
            have hv_odd : (v % 2 != 0) = true := by simp; omega
            rw [hq1_val, hq2, hv_odd]
            rcases hu2_15 with h1 | h5
            · rw [h1] at hu_prod ⊢
              have hux3 : PadicInt.toZModPow 3 ux = 3 := by
                have h : ∀ t : ZMod 8, t * 3 * 1 = 1 → t = 3 := by decide
                exact h _ hu_prod
              rw [hux3]; right; right; right; right; left; simp
            · rw [h5] at hu_prod ⊢
              have hux7 : PadicInt.toZModPow 3 ux = 7 := by
                have h : ∀ t : ZMod 8, t * 3 * 5 = 1 → t = 7 := by decide
                exact h _ hu_prod
              rw [hux7]; right; right; right; right; right; right; left; simp

/-! ## 5. Ponte global-para-local completa para `DescidaLocalSel2Frey.LocalSel2` -/

/-- **Teorema global-para-local completo (`frey_global_point_in_LocalSel2`):**
    Para todo inteiro positivo `n ≡ 5 (mod 8)` e todo ponto racional afim `(x, y) ∈ E^(n)(ℚ)`
    (`x ∉ {0, n, -2}`) representado por `d₁ = (±1)·2^{a₁}·u` e `d₃ = 2^{a₃}·w` (`u, w : ℕ` ímpares,
    `x = d₁·t₁²`, `x + 2 = d₃·t₃²` com `t₁, t₃ ∈ ℚˣ`):
    1. `0 < d₃` (lugar real `ℝ`),
    2. `(sgn, a₁, a₃, u, w)` satisfaz `q2SolvableMod8Five` (lugar `ℚ_[2]`),
    3. para todo primo ímpar `p ∣ n` com `p² ∤ n`, `p² ∤ d₁`, `p ∤ d₃`, vale `oddSolvableN` (lugar `ℚ_[p]`),
    4. para todo primo ímpar `q ∣ n + 2` com `q² ∤ n + 2`, `q² ∤ d₃`, `q ∤ d₁`, vale `oddSolvableN2` (lugar `ℚ_[q]`). -/
theorem frey_global_point_in_LocalSel2 {n : ℤ} (hn_pos : 0 < n) (hn5 : n % 8 = 5)
    {x y : ℚ} (hcurve : y ^ 2 = x * (x - n) * (x + 2))
    (hx0 : x ≠ 0) (hxn : x ≠ n) (hx2 : x ≠ -2)
    {sgn a1 a3 : Bool} {u w : ℕ} (hu_odd : u % 2 = 1) (hw_odd : w % 2 = 1)
    {t1 t3 : ℚ} (ht1 : t1 ≠ 0) (ht3 : t3 ≠ 0)
    (hrep1 : x = (((if sgn then (1 : ℤ) else -1) * (if a1 then 2 else 1) * (u : ℤ) : ℤ) : ℚ) * t1 ^ 2)
    (hrep3 : x + 2 = (((if a3 then (2 : ℤ) else 1) * (w : ℤ) : ℤ) : ℚ) * t3 ^ 2) :
    let d1 : ℤ := (if sgn then (1 : ℤ) else -1) * (if a1 then 2 else 1) * (u : ℤ)
    let d3 : ℤ := (if a3 then (2 : ℤ) else 1) * (w : ℤ)
    let isSplit (m : ℕ) : Bool := (m % 8 == 1) || (m % 8 == 3)
    let q2Sign := (isSplit u == isSplit w)
    let q2Exp2 := if q2Sign then !(u % 4 == 1) else (u % 4 == 1)
    (0 < d3) ∧
    (((a1 == a3) && (sgn == q2Sign) && (a1 == q2Exp2)) = true) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ n → ¬ ((p : ℤ) ^ 2) ∣ n →
      ¬ ((p : ℤ) ^ 2) ∣ d1 → ¬ (p : ℤ) ∣ d3 →
      if (p : ℤ) ∣ d1 then legendreSym p (2 * d3) = 1 else legendreSym p d3 = 1) ∧
    (∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → (q : ℤ) ∣ (n + 2) → ¬ ((q : ℤ) ^ 2) ∣ (n + 2) →
      ¬ ((q : ℤ) ^ 2) ∣ d3 → ¬ (q : ℤ) ∣ d1 →
      if (q : ℤ) ∣ d3 then legendreSym q (-2 * d1) = 1 else legendreSym q d1 = 1) := by
  dsimp only
  set d1 : ℤ := (if sgn then (1 : ℤ) else -1) * (if a1 then 2 else 1) * (u : ℤ)
  set d3 : ℤ := (if a3 then (2 : ℤ) else 1) * (w : ℤ)
  have hu_pos : 0 < u := by omega
  have hw_pos : 0 < w := by omega
  have hd1_ne : d1 ≠ 0 := by
    simp only [d1]; cases sgn <;> cases a1 <;> simp <;> omega
  have hd3_ne : d3 ≠ 0 := by
    simp only [d3]; cases a3 <;> simp <;> omega
  -- 1. Lugar real ℝ: 0 < d3
  have hReal : 0 < d3 := by
    have hcurveR : (y : ℝ) ^ 2 = (x : ℝ) * ((x : ℝ) - (n : ℝ)) * ((x : ℝ) + 2) := by exact_mod_cast hcurve
    have hpos := frey_real_x_add_two_pos (by exact_mod_cast hn_pos) hcurveR
      (by exact_mod_cast hx0) (by exact_mod_cast hxn) (by exact_mod_cast hx2)
    have hrep3R : (x : ℝ) + 2 = (d3 : ℝ) * (t3 : ℝ) ^ 2 := by exact_mod_cast hrep3
    rw [hrep3R] at hpos
    have ht3_pos : 0 < (t3 : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast ht3)
    have hd3R : (0 : ℝ) < (d3 : ℝ) := pos_of_mul_pos_left hpos (le_of_lt ht3_pos)
    exact_mod_cast hd3R
  -- 2. Lugar 2-ádico ℚ_[2]: q2SolvableMod8Five
  have hQ2 :
      let isSplit (m : ℕ) : Bool := (m % 8 == 1) || (m % 8 == 3)
      let q2Sign := (isSplit u == isSplit w)
      let q2Exp2 := if q2Sign then !(u % 4 == 1) else (u % 4 == 1)
      ((a1 == a3) && (sgn == q2Sign) && (a1 == q2Exp2)) = true := by
    have hcurve2 : (y : ℚ_[2]) ^ 2 = (x : ℚ_[2]) * ((x : ℚ_[2]) - (n : ℚ_[2])) * ((x : ℚ_[2]) + 2) := by
      exact_mod_cast hcurve
    have hx02 : (x : ℚ_[2]) ≠ 0 := by exact_mod_cast hx0
    have hxn2 : (x : ℚ_[2]) ≠ (n : ℚ_[2]) := by exact_mod_cast hxn
    have hx20 : (x : ℚ_[2]) + 2 ≠ 0 := by
      intro h; apply hx2; exact_mod_cast eq_neg_of_add_eq_zero_left h
    have hsound2 := frey_padic2_sound hn5 hcurve2 hx02 hxn2 hx20
    have q2Class_factor : ∀ (z : ℚ_[2]) (hz : z ≠ 0) (s a : Bool) (m : ℕ) (hm : m % 2 = 1)
        (t : ℚ_[2]) (ht : t ≠ 0),
        z = (((if s then (1 : ℤ) else -1) * (if a then 2 else 1) * (m : ℤ) : ℤ) : ℚ_[2]) * t ^ 2 →
        q2SqClass hz = (a, (if s then (1 : ZMod 8) else -1) * (m : ZMod 8)) := by
      intro z hz s a m hm t ht hzeq
      let oddPart : ℤ := (if s then (1 : ℤ) else -1) * (m : ℤ)
      have hodd : oddPart % 2 ≠ 0 := by
        simp only [oddPart]; cases s <;> simp <;> omega
      have hodd_unit : IsUnit (oddPart : ℤ_[2]) := by
        by_contra hnu
        have hmem : (oddPart : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hnu
        rw [← PadicInt.ker_toZMod] at hmem
        have h0 : (oddPart : ZMod 2) = 0 := by simpa using hmem
        exact hodd (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd oddPart 2).mp h0))
      set vt : ℤ := t.valuation
      let ut : ℤ_[2] := unitPart2 ht
      have hut_unit : IsUnit ut := unitPart_isUnit ht
      have ht_decomp : t = (2 : ℚ_[2]) ^ vt * (ut : ℚ_[2]) := by
        change t = (2 : ℚ_[2]) ^ vt * (t * (2 : ℚ_[2]) ^ (-vt))
        rw [mul_comm ((2 : ℚ_[2]) ^ vt), mul_assoc,
            ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; simp
      let va : ℤ := if a then 1 else 0
      have hv_split : (((if s then (1 : ℤ) else -1) * (if a then 2 else 1) * (m : ℤ) : ℤ) : ℚ_[2]) =
          (2 : ℚ_[2]) ^ va * (oddPart : ℚ_[2]) := by
        simp only [oddPart, va]; cases s <;> cases a <;> simp
      have hz_decomp : z = (2 : ℚ_[2]) ^ (va + 2 * vt) *
          (((oddPart : ℤ_[2]) * (ut * ut) : ℤ_[2]) : ℚ_[2]) := by
        have hcoe : (((oddPart : ℤ_[2]) * (ut * ut) : ℤ_[2]) : ℚ_[2]) =
            (oddPart : ℚ_[2]) * ((ut : ℚ_[2]) * (ut : ℚ_[2])) := by simp
        have h2pow : (2 : ℚ_[2]) ^ va * ((2 : ℚ_[2]) ^ vt * (2 : ℚ_[2]) ^ vt) =
            (2 : ℚ_[2]) ^ (va + 2 * vt) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
          congr 1; omega
        rw [hzeq, hv_split, ht_decomp, hcoe, mul_pow, sq ((2 : ℚ_[2]) ^ vt), sq ((ut : ℚ_[2]))]
        linear_combination ((oddPart : ℚ_[2]) * ((ut : ℚ_[2]) * (ut : ℚ_[2]))) * h2pow
      have htot_unit : IsUnit ((oddPart : ℤ_[2]) * (ut * ut)) := hodd_unit.mul (hut_unit.mul hut_unit)
      rw [q2SqClass_eq_of_decomp hz (va + 2 * vt) _ htot_unit hz_decomp]
      apply Prod.ext
      · cases ha : a
        · simp only [va, ha, Bool.false_eq_true, ↓reduceIte, zero_add]
          have h0 : (2 * vt) % 2 = 0 := Int.mul_emod_right 2 vt
          change ((2 * vt) % 2 != 0) = false
          rw [h0]; rfl
        · simp only [va, ha, ↓reduceIte]
          have h1 : (1 + 2 * vt) % 2 = 1 := by
            rw [Int.add_emod, Int.mul_emod_right]; norm_num
          change ((1 + 2 * vt) % 2 != 0) = true
          rw [h1]; rfl
      · rw [map_mul, map_mul]
        have hut_sq : PadicInt.toZModPow 3 ut * PadicInt.toZModPow 3 ut = 1 := by
          have hall : ∀ r : ZMod 8, IsUnit r → r * r = 1 := by decide
          exact hall _ (hut_unit.map _)
        rw [hut_sq, mul_one]
        have hcast : PadicInt.toZModPow 3 (oddPart : ℤ_[2]) = (oddPart : ZMod 8) := by simp [map_intCast]
        rw [hcast]
        simp only [oddPart]; cases s <;> simp
    have hrep1_2 : (x : ℚ_[2]) =
        (((if sgn then (1 : ℤ) else -1) * (if a1 then 2 else 1) * (u : ℤ) : ℤ) : ℚ_[2]) * (t1 : ℚ_[2]) ^ 2 := by
      have h1 : (x : ℚ_[2]) = (d1 : ℚ_[2]) * (t1 : ℚ_[2]) ^ 2 := by exact_mod_cast hrep1
      exact h1
    have hrep3_2 : (x : ℚ_[2]) + 2 =
        (((if true then (1 : ℤ) else -1) * (if a3 then 2 else 1) * (w : ℤ) : ℤ) : ℚ_[2]) * (t3 : ℚ_[2]) ^ 2 := by
      have h3 : (x : ℚ_[2]) + 2 = (d3 : ℚ_[2]) * (t3 : ℚ_[2]) ^ 2 := by exact_mod_cast hrep3
      simpa [d3] using h3
    have hq1 := q2Class_factor (x : ℚ_[2]) hx02 sgn a1 u hu_odd (t1 : ℚ_[2])
      (by exact_mod_cast ht1) hrep1_2
    have hq3 := q2Class_factor ((x : ℚ_[2]) + 2) hx20 true a3 w hw_odd (t3 : ℚ_[2])
      (by exact_mod_cast ht3) hrep3_2
    simp only [↓reduceIte, one_mul] at hq3
    rw [hq1, hq3] at hsound2
    have hu_u8 : IsUnit (u : ZMod 8) := by
      have h1 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
      have hcast : (u : ZMod 8) = ((u % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod u 8).symm
      rw [hcast]; rcases h1 with h | h | h | h <;> rw [h] <;> decide
    have hw_u8 : IsUnit (w : ZMod 8) := by
      have h1 : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
      have hcast : (w : ZMod 8) = ((w % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod w 8).symm
      rw [hcast]; rcases h1 with h | h | h | h <;> rw [h] <;> decide
    have hiff := (q2ValidPair_iff_q2SolvableMod8Five sgn a1 a3 (u : ZMod 8) (w : ZMod 8) hu_u8 hw_u8).mp hsound2
    have hu_cast : (u : ZMod 8) = ((u % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod u 8).symm
    have hw_cast : (w : ZMod 8) = ((w % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod w 8).symm
    have hu_cases : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    have hw_cases : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
    have hu4 : u % 4 = (u % 8) % 4 := by omega
    rw [hu_cast, hw_cast] at hiff
    dsimp only at hiff ⊢
    rw [hu4]
    have htrans : ∀ (a b : ℕ),
        (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) → (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) →
        (a1 == a3 && sgn == ((((a : ZMod 8) == 1 || (a : ZMod 8) == 3) == ((b : ZMod 8) == 1 || (b : ZMod 8) == 3))) &&
          a1 == (if (((a : ZMod 8) == 1 || (a : ZMod 8) == 3) == ((b : ZMod 8) == 1 || (b : ZMod 8) == 3)) = true
            then !((a : ZMod 8) == 1 || (a : ZMod 8) == 5) else ((a : ZMod 8) == 1 || (a : ZMod 8) == 5))) = true →
        (a1 == a3 && sgn == ((a == 1 || a == 3) == (b == 1 || b == 3)) &&
          a1 == (if ((a == 1 || a == 3) == (b == 1 || b == 3)) = true then !(a % 4 == 1) else (a % 4 == 1))) = true := by
      rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      cases sgn <;> cases a1 <;> cases a3 <;> decide
    exact htrans (u % 8) (w % 8) hu_cases hw_cases hiff
  -- 3. Lugares ímpares p ∣ n
  have hOddN : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ n → ¬ ((p : ℤ) ^ 2) ∣ n →
      ¬ ((p : ℤ) ^ 2) ∣ d1 → ¬ (p : ℤ) ∣ d3 →
      if (p : ℤ) ∣ d1 then legendreSym p (2 * d3) = 1 else legendreSym p d3 = 1 := by
    intro p _ hp2 hpn hp2n hd1_sqf hd3_cop
    have hcurveP : (y : ℚ_[p]) ^ 2 = (x : ℚ_[p]) * ((x : ℚ_[p]) - (n : ℚ_[p])) * ((x : ℚ_[p]) + 2) := by
      exact_mod_cast hcurve
    have hrep1P : IsSquare ((x : ℚ_[p]) * (d1 : ℚ_[p])) := by
      refine ⟨(d1 : ℚ_[p]) * (t1 : ℚ_[p]), ?_⟩
      have hx_eq : (x : ℚ_[p]) = (d1 : ℚ_[p]) * (t1 : ℚ_[p]) ^ 2 := by exact_mod_cast hrep1
      rw [hx_eq]; ring
    have hrep3P : IsSquare (((x : ℚ_[p]) + 2) * (d3 : ℚ_[p])) := by
      refine ⟨(d3 : ℚ_[p]) * (t3 : ℚ_[p]), ?_⟩
      have hx3_eq : (x : ℚ_[p]) + 2 = (d3 : ℚ_[p]) * (t3 : ℚ_[p]) ^ 2 := by exact_mod_cast hrep3
      rw [hx3_eq]; ring
    exact frey_padic_implies_oddSolvableN hp2 hpn hp2n hd1_ne hd1_sqf hd3_cop hcurveP
      (by exact_mod_cast hx0) (by exact_mod_cast hxn) (by exact_mod_cast hx2) hrep1P hrep3P
  -- 4. Lugares ímpares q ∣ n + 2
  have hOddN2 : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → (q : ℤ) ∣ (n + 2) → ¬ ((q : ℤ) ^ 2) ∣ (n + 2) →
      ¬ ((q : ℤ) ^ 2) ∣ d3 → ¬ (q : ℤ) ∣ d1 →
      if (q : ℤ) ∣ d3 then legendreSym q (-2 * d1) = 1 else legendreSym q d1 = 1 := by
    intro q _ hq2 hqn hq2n hd3_sqf hd1_cop
    have hcurveQ : (y : ℚ_[q]) ^ 2 = (x : ℚ_[q]) * ((x : ℚ_[q]) - (n : ℚ_[q])) * ((x : ℚ_[q]) + 2) := by
      exact_mod_cast hcurve
    have hrep1Q : IsSquare ((x : ℚ_[q]) * (d1 : ℚ_[q])) := by
      refine ⟨(d1 : ℚ_[q]) * (t1 : ℚ_[q]), ?_⟩
      have hx_eq : (x : ℚ_[q]) = (d1 : ℚ_[q]) * (t1 : ℚ_[q]) ^ 2 := by exact_mod_cast hrep1
      rw [hx_eq]; ring
    have hrep3Q : IsSquare (((x : ℚ_[q]) + 2) * (d3 : ℚ_[q])) := by
      refine ⟨(d3 : ℚ_[q]) * (t3 : ℚ_[q]), ?_⟩
      have hx3_eq : (x : ℚ_[q]) + 2 = (d3 : ℚ_[q]) * (t3 : ℚ_[q]) ^ 2 := by exact_mod_cast hrep3
      rw [hx3_eq]; ring
    exact frey_padic_implies_oddSolvableN2 hq2 hqn hq2n hd3_ne hd3_sqf hd1_cop hcurveQ
      (by exact_mod_cast hx0) (by exact_mod_cast hxn) (by exact_mod_cast hx2) hrep1Q hrep3Q
  exact ⟨hReal, hQ2, hOddN, hOddN2⟩

end ImagensLocaisPadicasFrey

#print axioms ImagensLocaisPadicasFrey.padicInt_isSquare_iff_toZMod
#print axioms ImagensLocaisPadicasFrey.padic_intCast_isSquare_iff_legendre
#print axioms ImagensLocaisPadicasFrey.padic2_unit_isSquare_iff_toZModPow3
#print axioms ImagensLocaisPadicasFrey.padic2_intCast_isSquare_iff_mod8
#print axioms ImagensLocaisPadicasFrey.frey_real_x_add_two_pos
#print axioms ImagensLocaisPadicasFrey.frey_padic_oddN_sound
#print axioms ImagensLocaisPadicasFrey.frey_padic_implies_oddSolvableN
#print axioms ImagensLocaisPadicasFrey.frey_padic_oddN2_sound
#print axioms ImagensLocaisPadicasFrey.frey_padic_implies_oddSolvableN2
#print axioms ImagensLocaisPadicasFrey.q2ValidPair_iff_q2SolvableMod8Five
#print axioms ImagensLocaisPadicasFrey.frey_padic2_complete
#print axioms ImagensLocaisPadicasFrey.frey_padic2_sound
#print axioms ImagensLocaisPadicasFrey.frey_global_point_in_LocalSel2
