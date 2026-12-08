/-
# Imagens Locais p-ádicas da Família Engrossada E^(p,q): y² = x(x − p)(x + 2q)

Formalização em `ℝ`, `ℚ_[p]`, `ℚ_[q]`, `ℚ_[r]` (`r = p + 2q`) e `ℚ_[2]` via `hensels_lemma`
do Mathlib para todos os trios de primos ímpares `(p, q, r = p + 2q)`:

1. Lugar real `ℝ` (`engrossada_real_same_sign`): `0 < x * (x - p)` (`condInf`).
2. Lugares ímpares `p`, `q`, `r` (`engrossada_padic_P_sound`, `engrossada_padic_Q_sound`,
   `engrossada_padic_R_sound`): condições `condP`, `condQ`, `condR`.
3. Lugar 2-ádico `ℚ_[2]` para todas as 16 classes `(p mod 8, q mod 8)` (`engrossada_padic2_sound`,
   `engrossada_padic2_complete`): caracterização exata (`↔`) do subgrupo de ordem 8 `cond2`.
4. Ponte global-para-local (`engrossada_global_point_in_Sel`): todo ponto afim racional
   `(x, y) ∈ E^(p,q)(ℚ)` satisfaz simultaneamente `condInf ∧ condP ∧ condQ ∧ condR ∧ cond2`.

Compilação (`mathlib4-master`):
  lake env lean C:/Users/Leo/Desktop/rieman/engrossamento_tres_primos/ImagensLocaisPadicasEngrossada.lean
-/
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

namespace ImagensLocaisPadicasEngrossada

open Polynomial

/-! ## 0. Auxiliares p-ádicos e Lema de Hensel -/

private lemma isSquare_of_mul_right {K : Type*} [Field K] {a b : K} (ha : a ≠ 0)
    (h1 : IsSquare a) (h2 : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have hr : r ≠ 0 := by intro h0; subst h0; simp at ha
  refine ⟨s / r, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hr hr)]
  linear_combination hs

private lemma isSquare_mul {K : Type*} [CommSemiring K] {a b : K}
    (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a * b) := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  exact ⟨r * s, by ring⟩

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

private lemma padic_val_div {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b).valuation = a.valuation - b.valuation := by
  have hab : a = (a / b) * b := (div_mul_cancel₀ a hb).symm
  have hv : a.valuation = (a / b).valuation + b.valuation := by
    conv_lhs => rw [hab]
    exact Padic.valuation_mul (div_ne_zero ha hb) hb
  omega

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

private lemma padic_norm_lt_one_of_val_pos {p : ℕ} [Fact p.Prime] {z : ℚ_[p]}
    (hz : z ≠ 0) (hv : 0 < z.valuation) : ‖z‖ < 1 := by
  have hp : p.Prime := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation hz]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.one_lt) (by omega)

private lemma padic_val_int_eq_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) : (a : ℚ_[p]).valuation = 0 ∧ (a : ℚ_[p]) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have ha0 : a ≠ 0 := fun h0 => hpa (h0 ▸ dvd_zero _)
  have haq : (a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr ha0
  refine ⟨?_, haq⟩
  have hmod : (a : ZMod p) ≠ 0 := fun h0 => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have hu : IsUnit (a : ℤ_[p]) := by
    by_contra hnu
    have hmem : (a : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmod (by simpa using hmem)
  have hnorm : ‖(a : ℚ_[p])‖ = 1 := by
    have hcoe : ((a : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) := by simp
    rw [← hcoe, PadicInt.padic_norm_e_of_padicInt]
    exact PadicInt.isUnit_iff.mp hu
  rw [Padic.norm_eq_zpow_neg_valuation haq] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have : 1 < (p : ℝ) ^ (-(a : ℚ_[p]).valuation) := one_lt_zpow₀ hp1 (by omega); linarith
  · have : (p : ℝ) ^ (-(a : ℚ_[p]).valuation) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega); linarith

private lemma padic_val_p_eq_one {p : ℕ} [Fact p.Prime] :
    ((p : ℤ) : ℚ_[p]).valuation = 1 ∧ ((p : ℤ) : ℚ_[p]) ≠ 0 := by
  have hp : p.Prime := Fact.out
  refine ⟨by simp, Int.cast_ne_zero.mpr (by exact_mod_cast hp.ne_zero)⟩

private lemma padic_val_parity_of_isSquare_mul {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (a * b)) :
    Even a.valuation ↔ Even b.valuation := by
  obtain ⟨t, ht⟩ := hsq
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [mul_eq_zero, ha, hb] at ht
  have hv : (a * b).valuation = (t * t).valuation := congrArg Padic.valuation ht
  rw [Padic.valuation_mul ha hb, Padic.valuation_mul ht0 ht0] at hv
  constructor <;> rintro ⟨k, hk⟩
  · refine ⟨t.valuation - k, ?_⟩; omega
  · refine ⟨t.valuation - k, ?_⟩; omega

/-- Lema de Hensel em `ℤ_[p]` (`p` primo ímpar): unidade `u` é quadrado sse sua redução mod `p` é quadrado. -/
theorem padicInt_isSquare_iff_toZMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℤ_[p]} (hu : IsUnit u) :
    IsSquare u ↔ IsSquare (PadicInt.toZMod u) := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨PadicInt.toZMod z, by rw [map_mul]⟩
  · rintro ⟨r, hr⟩
    let a : ℤ_[p] := (r.val : ℤ_[p])
    have ha_mod : PadicInt.toZMod a = r := by simp [a]
    have hr_ne : r ≠ 0 := by
      intro h0
      have hu0 : PadicInt.toZMod u = 0 := by rw [hr, h0, mul_zero]
      have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := by rw [← PadicInt.ker_toZMod]; exact hu0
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
      exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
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
      rw [hF'a]; exact PadicInt.isUnit_iff.mp (h2_unit.mul ha_unit)
    have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
      rw [hnorm_F'a, one_pow]; exact hnorm_Fa
    obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
    have hz2 : z ^ 2 = u := sub_eq_zero.mp (by simpa [F] using hz)
    exact ⟨z, by rw [← sq, hz2]⟩

private lemma padic_one_add_isSquare_of_norm_lt_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x : ℚ_[p]} (hx : ‖x‖ < 1) : IsSquare (1 + x) := by
  let xi : ℤ_[p] := ⟨x, le_of_lt hx⟩
  have hxi_mod : PadicInt.toZMod xi = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact PadicInt.not_isUnit_iff.mpr hx
  have h1xi : PadicInt.toZMod (1 + xi) = 1 := by rw [map_add, map_one, hxi_mod, add_zero]
  have hunit : IsUnit (1 + xi) := by
    by_contra hnu
    have hmem : (1 + xi) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    have hm : PadicInt.toZMod (1 + xi) = 0 := hmem
    exact one_ne_zero (h1xi ▸ hm)
  obtain ⟨z, hz⟩ := (padicInt_isSquare_iff_toZMod hp2 hunit).mpr (by rw [h1xi]; exact ⟨1, by ring⟩)
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hcoe := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz
  simpa [xi] using hcoe

/-- Para `a : ℤ` não divisível por `p` (`p` primo ímpar), `IsSquare (a : ℚ_[p]) ↔ legendreSym p a = 1`. -/
theorem padic_intCast_isSquare_iff_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    IsSquare (a : ℚ_[p]) ↔ legendreSym p a = 1 := by
  have ha_mod_ne : (a : ZMod p) ≠ 0 := fun h0 => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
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
      have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
      exact ⟨⟨z, hz1⟩, Subtype.ext (by simpa using hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨(z : ℚ_[p]), by simpa using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz⟩
  rw [h1, padicInt_isSquare_iff_toZMod hp2 ha_unit, legendreSym.eq_one_iff p ha_mod_ne]
  simp

/-- Em `ℤ_[2]`, unidade `u` é quadrado sse `u ≡ 1 (mod 8)`. -/
theorem padic2_unit_isSquare_iff_toZModPow3 {u : ℤ_[2]} (hu : IsUnit u) :
    IsSquare u ↔ PadicInt.toZModPow 3 u = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz_unit : IsUnit z := isUnit_of_mul_isUnit_left hu
    rw [map_mul]
    have hall : ∀ x : ZMod 8, IsUnit x → x * x = 1 := by decide
    exact hall (PadicInt.toZModPow 3 z) (hz_unit.map _)
  · intro hmod
    let F : Polynomial ℤ_[2] := X ^ 2 - C u
    have hFa : F.aeval (1 : ℤ_[2]) = 1 - u := by simp [F]
    have hF'a : F.derivative.aeval (1 : ℤ_[2]) = 2 := by
      simp [F, Polynomial.derivative_pow, Polynomial.derivative_C]
    have hmem : (1 - u : ℤ_[2]) ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 3} : Ideal ℤ_[2]) := by
      rw [← PadicInt.ker_toZModPow 3]; simp [hmod]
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
      calc ‖(1 - u : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := hnorm_le
        _ < ((2 : ℝ) ^ (-1 : ℤ)) ^ 2 := by norm_num
    obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
    have hz2 : z ^ 2 = u := sub_eq_zero.mp (by simpa [F] using hz)
    exact ⟨z, by rw [← sq, hz2]⟩

/-- Para `a : ℤ` ímpar, `IsSquare (a : ℚ_[2]) ↔ a % 8 = 1`. -/
theorem padic2_intCast_isSquare_iff_mod8 {a : ℤ} (hodd : a % 2 ≠ 0) :
    IsSquare (a : ℚ_[2]) ↔ a % 8 = 1 := by
  have ha_mod2 : (a : ZMod 2) ≠ 0 := fun h0 =>
    hodd (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h0))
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
      have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
      exact ⟨⟨z, hz1⟩, Subtype.ext (by simpa using hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨(z : ℚ_[2]), by simpa using congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz⟩
  rw [h1, padic2_unit_isSquare_iff_toZModPow3 ha_unit]
  have hcast : PadicInt.toZModPow 3 (a : ℤ_[2]) = (a : ZMod 8) := by simp [map_intCast]
  rw [hcast]
  constructor
  · intro h
    have hdvd : (8 : ℤ) ∣ a - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 8).mp (by
      push_cast; exact sub_eq_zero.mpr h)
    omega
  · intro h
    have hdvd : (8 : ℤ) ∣ a - 1 := by omega
    have h0 : ((a - 1 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 8).mpr hdvd
    push_cast at h0; exact sub_eq_zero.mp h0

private lemma padic2_norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  simpa using (Padic.norm_p_zpow (p := 2) k)

noncomputable def unitPart2 {z : ℚ_[2]} (hz : z ≠ 0) : ℤ_[2] :=
  ⟨z * (2 : ℚ_[2]) ^ (-z.valuation), by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hz, padic2_norm_two_zpow, neg_neg]
    norm_cast
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩

noncomputable def q2SqClass {z : ℚ_[2]} (hz : z ≠ 0) : Bool × ZMod 8 :=
  (z.valuation % 2 != 0, PadicInt.toZModPow 3 (unitPart2 hz))

private lemma unitPart_isUnit {z : ℚ_[2]} (hz : z ≠ 0) : IsUnit (unitPart2 hz) := by
  rw [PadicInt.isUnit_iff]
  change ‖z * (2 : ℚ_[2]) ^ (-z.valuation)‖ = 1
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hz, padic2_norm_two_zpow, neg_neg]
  norm_cast
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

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

private lemma padic2_val_eq_of_decomp {z : ℚ_[2]} (hz : z ≠ 0) (v : ℤ) (u : ℤ_[2]) (hu : IsUnit u)
    (heq : z = (2 : ℚ_[2]) ^ v * (u : ℚ_[2])) : z.valuation = v := by
  have hnorm : ‖z‖ = (2 : ℝ) ^ (-v) := by
    rw [heq, norm_mul, padic2_norm_two_zpow v, PadicInt.padic_norm_e_of_padicInt,
        PadicInt.isUnit_iff.mp hu, mul_one]
  rw [Padic.norm_eq_zpow_neg_valuation hz] at hnorm
  have hnorm' : (2 : ℝ) ^ (-z.valuation) = (2 : ℝ) ^ (-v) := by simpa using hnorm
  have := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hnorm'
  omega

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

private lemma padic2_mul_isSquare_iff {a b c : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsSquare (a * b * c) →
    (a.valuation + b.valuation + c.valuation) % 2 = 0 ∧
    (q2SqClass ha).2 * (q2SqClass hb).2 * (q2SqClass hc).2 = 1 := by
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by intro h0; subst h0; simp [ha, hb, hc] at hy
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

/-! ## 1. Lugar real `ℝ` (`condInf`) -/

/-- No lugar real `ℝ`, todo ponto afim `(x, y)` de `y² = x(x − p)(x + 2q)` (`p, q > 0`, `x ∉ {0, p, -2q}`)
    satisfaz `0 < x * (x - p)` (isto é, `x` e `x - p` têm exatamente o mesmo sinal: `condInf`). -/
theorem engrossada_real_same_sign {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hcurve : y ^ 2 = x * (x - p) * (x + 2 * q))
    (hx0 : x ≠ 0) (hxp : x ≠ p) (hxq : x ≠ -(2 * q)) :
    0 < x * (x - p) := by
  have hx2q_pos : 0 < x + 2 * q := by
    by_contra hle
    push Not at hle
    have hxlt : x < -(2 * q) := lt_of_le_of_ne (by linarith) hxq
    have h1 : x < 0 := by linarith
    have h2 : x - p < 0 := by linarith
    have h3 : x + 2 * q < 0 := by linarith
    have h12 : 0 < x * (x - p) := mul_pos_of_neg_of_neg h1 h2
    have hprod : x * (x - p) * (x + 2 * q) < 0 := mul_neg_of_pos_of_neg h12 h3
    linarith [sq_nonneg y]
  have hne0 : x * (x - p) ≠ 0 := mul_ne_zero hx0 (sub_ne_zero.mpr hxp)
  have hnn : 0 ≤ x * (x - p) := by
    by_contra hlt
    push Not at hlt
    have hprod : x * (x - p) * (x + 2 * q) < 0 := mul_neg_of_neg_of_pos hlt hx2q_pos
    linarith [sq_nonneg y]
  exact lt_of_le_of_ne hnn hne0.symm

/-! ## 2. Lugar `p` (`condP`), Lugar `q` (`condQ`), Lugar `r = p + 2q` (`condR`) -/

/-- **Teorema p-ádico no lugar `p` (`condP` em `ℚ_[p]`):**
    Para `p` primo ímpar e `q : ℕ` com `p ∤ q`, todo ponto `(x, y) ∈ E^(p,q)(ℚ_[p])` (`x ∉ {0, p, -2q}`)
    satisfaz: `v_p(x)` e `v_p(x - p)` têm a mesma paridade; se par, `x(x - p) ∈ (ℚ_[p]ˣ)²`;
    se ímpar, `2q·x(x - p) ∈ (ℚ_[p]ˣ)²`. -/
theorem engrossada_padic_P_sound {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hpq : ¬ p ∣ q)
    {x y : ℚ_[p]} (hcurve : y ^ 2 = x * (x - (p : ℚ_[p])) * (x + 2 * (q : ℚ_[p])))
    (hx0 : x ≠ 0) (hxp : x ≠ (p : ℚ_[p])) (hxq : x + 2 * (q : ℚ_[p]) ≠ 0) :
    (Even x.valuation ∧ Even (x - (p : ℚ_[p])).valuation ∧ IsSquare (x * (x - (p : ℚ_[p])))) ∨
    (¬ Even x.valuation ∧ ¬ Even (x - (p : ℚ_[p])).valuation ∧
      IsSquare ((2 * (q : ℚ_[p])) * (x * (x - (p : ℚ_[p]))))) := by
  have hp : p.Prime := Fact.out
  have hxp0 : x - (p : ℚ_[p]) ≠ 0 := sub_ne_zero.mpr hxp
  have hy0 : y ≠ 0 := by intro hy; subst hy; simp [hx0, hxp0, hxq] at hcurve
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hvp : (p : ℚ_[p]).valuation = 1 := Padic.valuation_p
  have h2q_nd : ¬ (p : ℤ) ∣ (2 * (q : ℤ)) := by
    intro hd
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with h2 | hq
    · exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h2)) hp.two_le)
    · exact hpq (Int.natCast_dvd_natCast.mp hq)
  obtain ⟨hv2q, h2q0⟩ := padic_val_int_eq_zero_of_not_dvd (p := p) h2q_nd
  have h2q_eq : ((2 * (q : ℤ) : ℤ) : ℚ_[p]) = 2 * (q : ℚ_[p]) := by push_cast; rfl
  rw [h2q_eq] at hv2q h2q0
  have hval_curve : 2 * y.valuation = x.valuation + (x - (p : ℚ_[p])).valuation + (x + 2 * (q : ℚ_[p])).valuation := by
    have h1 := congrArg Padic.valuation hcurve
    rw [sq, Padic.valuation_mul hy0 hy0, Padic.valuation_mul (mul_ne_zero hx0 hxp0) hxq,
        Padic.valuation_mul hx0 hxp0] at h1
    omega
  rcases lt_trichotomy x.valuation 0 with hlt | heq | hgt
  · -- Caso 1: v_p(x) < 0
    have hvpx : 0 < (-(p : ℚ_[p]) / x).valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hp0) hx0, padic_val_neg, hvp]; omega
    have hsq_p : IsSquare (1 + -(p : ℚ_[p]) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hp0) hx0) hvpx)
    have h_xxp : x * (x - (p : ℚ_[p])) = x * x * (1 + -(p : ℚ_[p]) / x) := by field_simp [hx0]; ring
    have hsq_xxp : IsSquare (x * (x - (p : ℚ_[p]))) := by rw [h_xxp]; exact isSquare_mul ⟨x, rfl⟩ hsq_p
    have hv_2qx : 0 < ((2 * (q : ℚ_[p])) / x).valuation := by
      rw [padic_val_div h2q0 hx0, hv2q]; omega
    have hsq_2q : IsSquare (1 + (2 * (q : ℚ_[p])) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero h2q0 hx0) hv_2qx)
    have h_x2q : x + 2 * (q : ℚ_[p]) = x * (1 + (2 * (q : ℚ_[p])) / x) := by field_simp [hx0]
    have hsq_x2q : IsSquare (x + 2 * (q : ℚ_[p])) :=
      isSquare_of_mul_right (mul_ne_zero hx0 hxp0) hsq_xxp ⟨y, by rw [← sq, hcurve]⟩
    have hsq_x : IsSquare x := by
      rw [h_x2q, mul_comm] at hsq_x2q
      exact isSquare_of_mul_right (by intro h0; rw [h0, mul_zero] at h_x2q; exact hxq h_x2q) hsq_2q hsq_x2q
    have heven_x : Even x.valuation := by
      obtain ⟨t, ht⟩ := hsq_x
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    have heven_xp : Even (x - (p : ℚ_[p])).valuation :=
      (padic_val_parity_of_isSquare_mul hx0 hxp0 hsq_xxp).mp heven_x
    exact Or.inl ⟨heven_x, heven_xp, hsq_xxp⟩
  · -- Caso 2: v_p(x) = 0
    have hvpx : 0 < (-(p : ℚ_[p]) / x).valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hp0) hx0, padic_val_neg, hvp, heq]; omega
    have hsq_p : IsSquare (1 + -(p : ℚ_[p]) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hp0) hx0) hvpx)
    have h_xxp : x * (x - (p : ℚ_[p])) = x * x * (1 + -(p : ℚ_[p]) / x) := by field_simp [hx0]; ring
    have hsq_xxp : IsSquare (x * (x - (p : ℚ_[p]))) := by rw [h_xxp]; exact isSquare_mul ⟨x, rfl⟩ hsq_p
    have heven_x : Even x.valuation := by rw [heq]; exact ⟨0, rfl⟩
    have heven_xp : Even (x - (p : ℚ_[p])).valuation :=
      (padic_val_parity_of_isSquare_mul hx0 hxp0 hsq_xxp).mp heven_x
    exact Or.inl ⟨heven_x, heven_xp, hsq_xxp⟩
  · -- Caso 3: v_p(x) > 0
    have hvx2q : 0 < (x / (2 * (q : ℚ_[p]))).valuation := by
      rw [padic_val_div hx0 h2q0, hv2q]; omega
    have hsq_1 : IsSquare (1 + x / (2 * (q : ℚ_[p]))) :=
      padic_one_add_isSquare_of_norm_lt_one hp2
        (padic_norm_lt_one_of_val_pos (div_ne_zero hx0 h2q0) hvx2q)
    have h_x2q : (2 * (q : ℚ_[p])) * (x + 2 * (q : ℚ_[p])) =
        (2 * (q : ℚ_[p])) * (2 * (q : ℚ_[p])) * (1 + x / (2 * (q : ℚ_[p]))) := by
      have hq0' : (q : ℚ_[p]) ≠ 0 := by intro h0; apply h2q0; rw [h0, mul_zero]
      field_simp [hq0']; ring
    have hsq_2qx : IsSquare ((2 * (q : ℚ_[p])) * (x + 2 * (q : ℚ_[p]))) := by
      rw [h_x2q]; exact isSquare_mul ⟨2 * (q : ℚ_[p]), rfl⟩ hsq_1
    have hsq_goal : IsSquare ((2 * (q : ℚ_[p])) * (x * (x - (p : ℚ_[p])))) := by
      have h1 : IsSquare (((2 * (q : ℚ_[p])) * (x + 2 * (q : ℚ_[p]))) *
          (x * (x - (p : ℚ_[p])) * (x + 2 * (q : ℚ_[p])))) :=
        isSquare_mul hsq_2qx ⟨y, by rw [← sq, hcurve]⟩
      have heq : ((2 * (q : ℚ_[p])) * (x + 2 * (q : ℚ_[p]))) *
          (x * (x - (p : ℚ_[p])) * (x + 2 * (q : ℚ_[p]))) =
          ((x + 2 * (q : ℚ_[p])) * (x + 2 * (q : ℚ_[p]))) *
            ((2 * (q : ℚ_[p])) * (x * (x - (p : ℚ_[p])))) := by ring
      rw [heq] at h1
      exact isSquare_of_mul_right (mul_ne_zero hxq hxq) ⟨x + 2 * (q : ℚ_[p]), rfl⟩ h1
    have hv_x2q : (x + 2 * (q : ℚ_[p])).valuation = 0 := by
      have hlt2 : ‖x‖ < ‖2 * (q : ℚ_[p])‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation h2q0, hv2q, neg_zero, zpow_zero]
        exact padic_norm_lt_one_of_val_pos hx0 hgt
      have hnorm : ‖x + 2 * (q : ℚ_[p])‖ = 1 := by
        rw [padic_norm_add_eq_right hlt2, Padic.norm_eq_zpow_neg_valuation h2q0, hv2q]; simp
      rw [Padic.norm_eq_zpow_neg_valuation hxq] at hnorm
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (p : ℝ) ^ (-(x + 2 * (q : ℚ_[p])).valuation) := one_lt_zpow₀ hp1 (by omega); linarith
      · have : (p : ℝ) ^ (-(x + 2 * (q : ℚ_[p])).valuation) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega); linarith
    have hodd_x : ¬ Even x.valuation := by
      by_cases hx1 : x.valuation = 1
      · rw [hx1]; decide
      · have hxge2 : 2 ≤ x.valuation := by omega
        have hltp : ‖x‖ < ‖-(p : ℚ_[p])‖ := by
          rw [Padic.norm_eq_zpow_neg_valuation hx0,
              Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hp0), padic_val_neg, hvp]
          exact zpow_lt_zpow_right₀ (by exact_mod_cast hp.one_lt) (by omega)
        have hv_xp : (x - (p : ℚ_[p])).valuation = 1 := by
          have hnorm : ‖x - (p : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) := by
            rw [sub_eq_add_neg, padic_norm_add_eq_right hltp,
                Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hp0), padic_val_neg, hvp]
          rw [Padic.norm_eq_zpow_neg_valuation hxp0] at hnorm
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
          have := (zpow_right_inj₀ (by positivity) (ne_of_gt hp1)).mp hnorm
          omega
        intro ⟨k, hk⟩; omega
    have hodd_xp : ¬ Even (x - (p : ℚ_[p])).valuation := by
      intro ⟨k, hk⟩; apply hodd_x; exact ⟨y.valuation - k, by omega⟩
    exact Or.inr ⟨hodd_x, hodd_xp, hsq_goal⟩

/-- **Teorema q-ádico no lugar `q` (`condQ` em `ℚ_[q]`):**
    Para `q` primo ímpar e `p : ℕ` com `q ∤ p`, todo ponto `(x, y) ∈ E^(p,q)(ℚ_[q])` (`x ∉ {0, p, -2q}`)
    satisfaz: `v_q(x - p)` é par; se `v_q(x)` é par então `x - p ∈ (ℚ_[q]ˣ)²`, senão `-p·(x - p) ∈ (ℚ_[q]ˣ)²`. -/
theorem engrossada_padic_Q_sound {p q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hqp : ¬ q ∣ p)
    {x y : ℚ_[q]} (hcurve : y ^ 2 = x * (x - (p : ℚ_[q])) * (x + 2 * (q : ℚ_[q])))
    (hx0 : x ≠ 0) (hxp : x ≠ (p : ℚ_[q])) (hxq : x + 2 * (q : ℚ_[q]) ≠ 0) :
    Even (x - (p : ℚ_[q])).valuation ∧
    ((Even x.valuation ∧ IsSquare (x - (p : ℚ_[q]))) ∨
     (¬ Even x.valuation ∧ IsSquare (-(p : ℚ_[q]) * (x - (p : ℚ_[q]))))) := by
  have hq : q.Prime := Fact.out
  have hxp0 : x - (p : ℚ_[q]) ≠ 0 := sub_ne_zero.mpr hxp
  have hy0 : y ≠ 0 := by intro hy; subst hy; simp [hx0, hxp0, hxq] at hcurve
  have hq0 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hvq : (q : ℚ_[q]).valuation = 1 := Padic.valuation_p
  have h2_nd : ¬ (q : ℤ) ∣ (2 : ℤ) := fun hd =>
    hq2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)) hq.two_le)
  obtain ⟨hv2, h20⟩ := padic_val_int_eq_zero_of_not_dvd (p := q) h2_nd
  have hv2q : (2 * (q : ℚ_[q])).valuation = 1 := by
    rw [Padic.valuation_mul (by norm_num) hq0]; simpa [hvq] using hv2
  have h2q0 : (2 * (q : ℚ_[q])) ≠ 0 := mul_ne_zero (by norm_num) hq0
  have hp_nd : ¬ (q : ℤ) ∣ (p : ℤ) := fun hd => hqp (Int.natCast_dvd_natCast.mp hd)
  obtain ⟨hvp, hp0⟩ := padic_val_int_eq_zero_of_not_dvd (p := q) hp_nd
  have hp_eq : ((p : ℤ) : ℚ_[q]) = (p : ℚ_[q]) := by simp
  rw [hp_eq] at hvp hp0
  have hval_curve : 2 * y.valuation = x.valuation + (x - (p : ℚ_[q])).valuation + (x + 2 * (q : ℚ_[q])).valuation := by
    have h1 := congrArg Padic.valuation hcurve
    rw [sq, Padic.valuation_mul hy0 hy0, Padic.valuation_mul (mul_ne_zero hx0 hxp0) hxq,
        Padic.valuation_mul hx0 hxp0] at h1
    omega
  rcases lt_trichotomy x.valuation 0 with hlt | heq | hgt
  · -- Caso 1: v_q(x) < 0
    have hv2qx : 0 < ((2 * (q : ℚ_[q])) / x).valuation := by
      rw [padic_val_div h2q0 hx0, hv2q]; omega
    have hsq_2q : IsSquare (1 + (2 * (q : ℚ_[q])) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (div_ne_zero h2q0 hx0) hv2qx)
    have h_xx2q : x * (x + 2 * (q : ℚ_[q])) = x * x * (1 + (2 * (q : ℚ_[q])) / x) := by field_simp [hx0]
    have hsq_xx2q : IsSquare (x * (x + 2 * (q : ℚ_[q]))) := by
      rw [h_xx2q]; exact isSquare_mul ⟨x, rfl⟩ hsq_2q
    have hsq_xp : IsSquare (x - (p : ℚ_[q])) := by
      have h1 : IsSquare ((x * (x + 2 * (q : ℚ_[q]))) * (x - (p : ℚ_[q]))) :=
        ⟨y, by rw [← sq, hcurve]; ring⟩
      exact isSquare_of_mul_right (mul_ne_zero hx0 hxq) hsq_xx2q h1
    have hvpx : 0 < (-(p : ℚ_[q]) / x).valuation := by
      rw [padic_val_div (neg_ne_zero.mpr hp0) hx0, padic_val_neg, hvp]; omega
    have hsq_p : IsSquare (1 + -(p : ℚ_[q]) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (div_ne_zero (neg_ne_zero.mpr hp0) hx0) hvpx)
    have h_xp : x - (p : ℚ_[q]) = x * (1 + -(p : ℚ_[q]) / x) := by field_simp [hx0]; ring
    have hsq_x : IsSquare x := by
      rw [h_xp, mul_comm] at hsq_xp
      exact isSquare_of_mul_right (by intro h0; rw [h0, mul_zero] at h_xp; exact hxp0 h_xp) hsq_p hsq_xp
    have heven_x : Even x.valuation := by
      obtain ⟨t, ht⟩ := hsq_x
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    have heven_xp : Even (x - (p : ℚ_[q])).valuation := by
      obtain ⟨t, ht⟩ := hsq_xp
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hxp0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    exact ⟨heven_xp, Or.inl ⟨heven_x, hsq_xp⟩⟩
  · -- Caso 2: v_q(x) = 0
    have hv2qx : 0 < ((2 * (q : ℚ_[q])) / x).valuation := by
      rw [padic_val_div h2q0 hx0, hv2q, heq]; omega
    have hsq_2q : IsSquare (1 + (2 * (q : ℚ_[q])) / x) :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (div_ne_zero h2q0 hx0) hv2qx)
    have h_xx2q : x * (x + 2 * (q : ℚ_[q])) = x * x * (1 + (2 * (q : ℚ_[q])) / x) := by field_simp [hx0]
    have hsq_xx2q : IsSquare (x * (x + 2 * (q : ℚ_[q]))) := by
      rw [h_xx2q]; exact isSquare_mul ⟨x, rfl⟩ hsq_2q
    have hsq_xp : IsSquare (x - (p : ℚ_[q])) := by
      have h1 : IsSquare ((x * (x + 2 * (q : ℚ_[q]))) * (x - (p : ℚ_[q]))) :=
        ⟨y, by rw [← sq, hcurve]; ring⟩
      exact isSquare_of_mul_right (mul_ne_zero hx0 hxq) hsq_xx2q h1
    have heven_xp : Even (x - (p : ℚ_[q])).valuation := by
      obtain ⟨t, ht⟩ := hsq_xp
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hxp0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    exact ⟨heven_xp, Or.inl ⟨by rw [heq]; exact ⟨0, rfl⟩, hsq_xp⟩⟩
  · -- Caso 3: v_q(x) > 0
    have hvxp : 0 < (-(x / (p : ℚ_[q]))).valuation := by
      rw [padic_val_neg, padic_val_div hx0 hp0, hvp]; omega
    have hsq_1 : IsSquare (1 + -(x / (p : ℚ_[q]))) :=
      padic_one_add_isSquare_of_norm_lt_one hq2
        (padic_norm_lt_one_of_val_pos (neg_ne_zero.mpr (div_ne_zero hx0 hp0)) hvxp)
    have h_pxp : -(p : ℚ_[q]) * (x - (p : ℚ_[q])) =
        (p : ℚ_[q]) * (p : ℚ_[q]) * (1 + -(x / (p : ℚ_[q]))) := by field_simp [hp0]; ring
    have hsq_pxp : IsSquare (-(p : ℚ_[q]) * (x - (p : ℚ_[q]))) := by
      rw [h_pxp]; exact isSquare_mul ⟨(p : ℚ_[q]), rfl⟩ hsq_1
    have hv_xp : (x - (p : ℚ_[q])).valuation = 0 := by
      have hltp : ‖x‖ < ‖-(p : ℚ_[q])‖ := by
        rw [norm_neg, Padic.norm_eq_zpow_neg_valuation hp0, hvp, neg_zero, zpow_zero]
        exact padic_norm_lt_one_of_val_pos hx0 hgt
      have hnorm : ‖x - (p : ℚ_[q])‖ = 1 := by
        rw [sub_eq_add_neg, padic_norm_add_eq_right hltp, norm_neg,
            Padic.norm_eq_zpow_neg_valuation hp0, hvp]; simp
      rw [Padic.norm_eq_zpow_neg_valuation hxp0] at hnorm
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (q : ℝ) ^ (-(x - (p : ℚ_[q])).valuation) := one_lt_zpow₀ hq1 (by omega); linarith
      · have : (q : ℝ) ^ (-(x - (p : ℚ_[q])).valuation) < 1 := zpow_lt_one_of_neg₀ hq1 (by omega); linarith
    have hodd_x : ¬ Even x.valuation := by
      by_cases hx1 : x.valuation = 1
      · rw [hx1]; decide
      · have hxge2 : 2 ≤ x.valuation := by omega
        have hlt2q : ‖x‖ < ‖2 * (q : ℚ_[q])‖ := by
          rw [Padic.norm_eq_zpow_neg_valuation hx0, Padic.norm_eq_zpow_neg_valuation h2q0, hv2q]
          exact zpow_lt_zpow_right₀ (by exact_mod_cast hq.one_lt) (by omega)
        have hv_x2q : (x + 2 * (q : ℚ_[q])).valuation = 1 := by
          have hnorm : ‖x + 2 * (q : ℚ_[q])‖ = (q : ℝ) ^ (-1 : ℤ) := by
            rw [padic_norm_add_eq_right hlt2q, Padic.norm_eq_zpow_neg_valuation h2q0, hv2q]
          rw [Padic.norm_eq_zpow_neg_valuation hxq] at hnorm
          have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
          have := (zpow_right_inj₀ (by positivity) (ne_of_gt hq1)).mp hnorm
          omega
        intro ⟨k, hk⟩; omega
    exact ⟨by rw [hv_xp]; exact ⟨0, rfl⟩, Or.inr ⟨hodd_x, hsq_pxp⟩⟩

/-- **Teorema r-ádico no lugar `r = p + 2q` (`condR` em `ℚ_[r]`):**
    Para `r = p + 2q` primo ímpar com `r ∤ p`, todo ponto `(x, y) ∈ E^(p,q)(ℚ_[r])` (`x ∉ {0, p, -2q}`)
    satisfaz: `v_r(x)` é par; se `v_r(x - p)` é par então `x ∈ (ℚ_[r]ˣ)²`, senão `p·x ∈ (ℚ_[r]ˣ)²`. -/
theorem engrossada_padic_R_sound {p q r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hr : r = p + 2 * q) (hrp : ¬ r ∣ p)
    {x y : ℚ_[r]} (hcurve : y ^ 2 = x * (x - (p : ℚ_[r])) * (x + 2 * (q : ℚ_[r])))
    (hx0 : x ≠ 0) (hxp : x ≠ (p : ℚ_[r])) (hxq : x + 2 * (q : ℚ_[r]) ≠ 0) :
    Even x.valuation ∧
    ((Even (x - (p : ℚ_[r])).valuation ∧ IsSquare x) ∨
     (¬ Even (x - (p : ℚ_[r])).valuation ∧ IsSquare ((p : ℚ_[r]) * x))) := by
  have hrp' : r.Prime := Fact.out
  let x' : ℚ_[r] := x - (p : ℚ_[r])
  have hx'0 : x' ≠ 0 := sub_ne_zero.mpr hxp
  have h2q_eq : x + 2 * (q : ℚ_[r]) = x' + (r : ℚ_[r]) := by
    have : (r : ℚ_[r]) = (p : ℚ_[r]) + 2 * (q : ℚ_[r]) := by exact_mod_cast hr
    simp only [x', this]; ring
  have hcurve' : y ^ 2 = x' * (x' + (r : ℚ_[r])) * x := by
    rw [← h2q_eq, hcurve]; ring
  have hxq' : x' + (r : ℚ_[r]) ≠ 0 := h2q_eq ▸ hxq
  have hy0 : y ≠ 0 := by intro hy; subst hy; simp [hx'0, hxq', hx0] at hcurve'
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hrp'.ne_zero
  have hvr : (r : ℚ_[r]).valuation = 1 := Padic.valuation_p
  have hp_nd : ¬ (r : ℤ) ∣ (p : ℤ) := fun hd => hrp (Int.natCast_dvd_natCast.mp hd)
  obtain ⟨hvp, hp0⟩ := padic_val_int_eq_zero_of_not_dvd (p := r) hp_nd
  have hp_eq : ((p : ℤ) : ℚ_[r]) = (p : ℚ_[r]) := by simp
  rw [hp_eq] at hvp hp0
  have hval_curve : 2 * y.valuation = x'.valuation + (x' + (r : ℚ_[r])).valuation + x.valuation := by
    have h1 := congrArg Padic.valuation hcurve'
    rw [sq, Padic.valuation_mul hy0 hy0,
        Padic.valuation_mul (mul_ne_zero hx'0 (h2q_eq ▸ hxq)) hx0,
        Padic.valuation_mul hx'0 (h2q_eq ▸ hxq)] at h1
    omega
  rcases lt_trichotomy x'.valuation 0 with hlt | heq | hgt
  · -- Caso 1: v_r(x - p) < 0
    have hvrx : 0 < ((r : ℚ_[r]) / x').valuation := by
      rw [padic_val_div hr0 hx'0, hvr]; omega
    have hsq_r : IsSquare (1 + (r : ℚ_[r]) / x') :=
      padic_one_add_isSquare_of_norm_lt_one hr2
        (padic_norm_lt_one_of_val_pos (div_ne_zero hr0 hx'0) hvrx)
    have h_xxr : x' * (x' + (r : ℚ_[r])) = x' * x' * (1 + (r : ℚ_[r]) / x') := by field_simp [hx'0]
    have hsq_xxr : IsSquare (x' * (x' + (r : ℚ_[r]))) := by
      rw [h_xxr]; exact isSquare_mul ⟨x', rfl⟩ hsq_r
    have hsq_x : IsSquare x :=
      isSquare_of_mul_right (mul_ne_zero hx'0 (h2q_eq ▸ hxq)) hsq_xxr ⟨y, by rw [← sq, hcurve']⟩
    have hvpx : 0 < ((p : ℚ_[r]) / x').valuation := by
      rw [padic_val_div hp0 hx'0, hvp]; omega
    have hsq_p : IsSquare (1 + (p : ℚ_[r]) / x') :=
      padic_one_add_isSquare_of_norm_lt_one hr2
        (padic_norm_lt_one_of_val_pos (div_ne_zero hp0 hx'0) hvpx)
    have h_x : x = x' * (1 + (p : ℚ_[r]) / x') := by
      have : x = x' + (p : ℚ_[r]) := by simp [x']
      rw [this]; field_simp [hx'0]
    have hsq_x' : IsSquare x' := by
      rw [h_x, mul_comm] at hsq_x
      exact isSquare_of_mul_right (by intro h0; rw [h0, mul_zero] at h_x; exact hx0 h_x) hsq_p hsq_x
    have heven_x : Even x.valuation := by
      obtain ⟨t, ht⟩ := hsq_x
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    have heven_x' : Even x'.valuation := by
      obtain ⟨t, ht⟩ := hsq_x'
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx'0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    exact ⟨heven_x, Or.inl ⟨heven_x', hsq_x⟩⟩
  · -- Caso 2: v_r(x - p) = 0
    have hvrx : 0 < ((r : ℚ_[r]) / x').valuation := by
      rw [padic_val_div hr0 hx'0, hvr, heq]; omega
    have hsq_r : IsSquare (1 + (r : ℚ_[r]) / x') :=
      padic_one_add_isSquare_of_norm_lt_one hr2
        (padic_norm_lt_one_of_val_pos (div_ne_zero hr0 hx'0) hvrx)
    have h_xxr : x' * (x' + (r : ℚ_[r])) = x' * x' * (1 + (r : ℚ_[r]) / x') := by field_simp [hx'0]
    have hsq_xxr : IsSquare (x' * (x' + (r : ℚ_[r]))) := by
      rw [h_xxr]; exact isSquare_mul ⟨x', rfl⟩ hsq_r
    have hsq_x : IsSquare x :=
      isSquare_of_mul_right (mul_ne_zero hx'0 (h2q_eq ▸ hxq)) hsq_xxr ⟨y, by rw [← sq, hcurve']⟩
    have heven_x : Even x.valuation := by
      obtain ⟨t, ht⟩ := hsq_x
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; exact hx0 ht
      exact ⟨t.valuation, by rw [ht, Padic.valuation_mul ht0 ht0]⟩
    exact ⟨heven_x, Or.inl ⟨by change Even x'.valuation; rw [heq]; exact ⟨0, rfl⟩, hsq_x⟩⟩
  · -- Caso 3: v_r(x - p) > 0
    have hvxp : 0 < (x' / (p : ℚ_[r])).valuation := by
      rw [padic_val_div hx'0 hp0, hvp]; omega
    have hsq_1 : IsSquare (1 + x' / (p : ℚ_[r])) :=
      padic_one_add_isSquare_of_norm_lt_one hr2
        (padic_norm_lt_one_of_val_pos (div_ne_zero hx'0 hp0) hvxp)
    have h_px : (p : ℚ_[r]) * x = (p : ℚ_[r]) * (p : ℚ_[r]) * (1 + x' / (p : ℚ_[r])) := by
      have : x = x' + (p : ℚ_[r]) := by simp [x']
      rw [this]; field_simp [hp0]; ring
    have hsq_px : IsSquare ((p : ℚ_[r]) * x) := by
      rw [h_px]; exact isSquare_mul ⟨(p : ℚ_[r]), rfl⟩ hsq_1
    have hv_x : x.valuation = 0 := by
      have hltp : ‖x'‖ < ‖(p : ℚ_[r])‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation hp0, hvp, neg_zero, zpow_zero]
        exact padic_norm_lt_one_of_val_pos hx'0 hgt
      have hxe : x = x' + (p : ℚ_[r]) := by simp [x']
      have hnorm : ‖x‖ = 1 := by
        rw [hxe, padic_norm_add_eq_right hltp, Padic.norm_eq_zpow_neg_valuation hp0, hvp]; simp
      rw [Padic.norm_eq_zpow_neg_valuation hx0] at hnorm
      have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hrp'.one_lt
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : 1 < (r : ℝ) ^ (-x.valuation) := one_lt_zpow₀ hr1 (by omega); linarith
      · have : (r : ℝ) ^ (-x.valuation) < 1 := zpow_lt_one_of_neg₀ hr1 (by omega); linarith
    have hodd_x' : ¬ Even x'.valuation := by
      by_cases hx1 : x'.valuation = 1
      · rw [hx1]; decide
      · have hxge2 : 2 ≤ x'.valuation := by omega
        have hltr : ‖x'‖ < ‖(r : ℚ_[r])‖ := by
          rw [Padic.norm_eq_zpow_neg_valuation hx'0, Padic.norm_eq_zpow_neg_valuation hr0, hvr]
          exact zpow_lt_zpow_right₀ (by exact_mod_cast hrp'.one_lt) (by omega)
        have hv_xr : (x' + (r : ℚ_[r])).valuation = 1 := by
          have hnorm : ‖x' + (r : ℚ_[r])‖ = (r : ℝ) ^ (-1 : ℤ) := by
            rw [padic_norm_add_eq_right hltr, Padic.norm_eq_zpow_neg_valuation hr0, hvr]
          rw [Padic.norm_eq_zpow_neg_valuation (h2q_eq ▸ hxq)] at hnorm
          have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hrp'.one_lt
          have := (zpow_right_inj₀ (by positivity) (ne_of_gt hr1)).mp hnorm
          omega
        intro ⟨k, hk⟩; omega
    exact ⟨by rw [hv_x]; exact ⟨0, rfl⟩, Or.inr ⟨hodd_x', hsq_px⟩⟩

/-! ## 3. Lugar 2-ádico `ℚ_[2]` para TODOS os `(p, q)` ímpares (`cond2`: solidez + completude `↔`) -/

/-- Subgrupo de ordem 8 em `(ℚ_[2]ˣ / (ℚ_[2]ˣ)²)²` definido exatamente como em
    `TabelaSel2Engrossada.cond2`: gerado por `(-2pq, -p)`, `(p, pr)` e `(5, 1)`, com `r = p + 2q`. -/
def q2Cond2 (p q : ℤ) (c1 c2 : Bool × ZMod 8) : Prop :=
  let r : ZMod 8 := (p : ZMod 8) + 2 * (q : ZMod 8)
  c2.1 = false ∧
  ∃ β γ : Bool,
    c2.2 = (if c1.1 then -(p : ZMod 8) else 1) * (if β then (p : ZMod 8) * r else 1) ∧
    c1.2 = (if c1.1 then -((p : ZMod 8) * (q : ZMod 8)) else 1) *
           (if β then (p : ZMod 8) else 1) *
           (if γ then 5 else 1)

/-- **Completude 2-ádica universal em `ℚ_[2]` (via `hensels_lemma`):**
    Para TODOS os inteiros ímpares `p, q` (todas as 16 classes mod 8 simultaneamente) e CADA UM
    dos 8 pares `(c₁, c₂)` que satisfazem `q2Cond2 p q c1 c2`, existe um ponto afim explícito
    `(x, y) ∈ E^(p,q)(ℚ_[2])` (`x ∉ {0, p, -2q}`) realizando `(c₁, c₂)`. -/
theorem engrossada_padic2_complete {p q : ℤ} (hp : p % 2 ≠ 0) (hq : q % 2 ≠ 0)
    {c1 c2 : Bool × ZMod 8} (hvalid : q2Cond2 p q c1 c2) :
    ∃ (x y : ℚ_[2]) (hx0 : x ≠ 0) (hxp : x - (p : ℚ_[2]) ≠ 0) (_ : x + 2 * (q : ℚ_[2]) ≠ 0),
      y ^ 2 = x * (x - (p : ℚ_[2])) * (x + 2 * (q : ℚ_[2])) ∧
      q2SqClass hx0 = c1 ∧ q2SqClass hxp = c2 := by
  have hunit_odd : ∀ m : ℤ, m % 2 ≠ 0 → IsUnit (m : ℤ_[2]) := by
    intro m hm
    by_contra hnu
    have hmem : (m : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    have h0 : (m : ZMod 2) = 0 := by simpa using hmem
    exact hm (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp h0))
  have mkPoint : ∀ (c1 c2 : Bool × ZMod 8) (x : ℚ_[2]) (vx vp vq : ℤ) (ux up uq : ℤ),
      ux % 2 ≠ 0 → up % 2 ≠ 0 → uq % 2 ≠ 0 →
      (vx + vp + vq) % 2 = 0 → (ux * up * uq) % 8 = 1 →
      x = (2 : ℚ_[2]) ^ vx * (ux : ℚ_[2]) →
      x - (p : ℚ_[2]) = (2 : ℚ_[2]) ^ vp * (up : ℚ_[2]) →
      x + 2 * (q : ℚ_[2]) = (2 : ℚ_[2]) ^ vq * (uq : ℚ_[2]) →
      (vx % 2 != 0, (ux : ZMod 8)) = c1 →
      (vp % 2 != 0, (up : ZMod 8)) = c2 →
      ∃ (x y : ℚ_[2]) (hx0 : x ≠ 0) (hxp : x - (p : ℚ_[2]) ≠ 0) (_ : x + 2 * (q : ℚ_[2]) ≠ 0),
        y ^ 2 = x * (x - (p : ℚ_[2])) * (x + 2 * (q : ℚ_[2])) ∧
        q2SqClass hx0 = c1 ∧ q2SqClass hxp = c2 := by
    intro c1 c2 x vx vp vq ux up uq hux hup huq hveven hmod8 hx hxp_eq hxq_eq hc1 hc2
    have hux0 : (ux : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hup0 : (up : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have huq0 : (uq : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hx0 : x ≠ 0 := by rw [hx]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hux0
    have hxp : x - (p : ℚ_[2]) ≠ 0 := by
      rw [hxp_eq]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hup0
    have hxq : x + 2 * (q : ℚ_[2]) ≠ 0 := by
      rw [hxq_eq]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) huq0
    have hodd_prod : (ux * up * uq) % 2 ≠ 0 := by omega
    obtain ⟨t, ht⟩ := (padic2_intCast_isSquare_iff_mod8 hodd_prod).mpr hmod8
    let k : ℤ := (vx + vp + vq) / 2
    let y : ℚ_[2] := (2 : ℚ_[2]) ^ k * t
    have hy : y ^ 2 = x * (x - (p : ℚ_[2])) * (x + 2 * (q : ℚ_[2])) := by
      rw [hxp_eq, hxq_eq, hx]
      have h2k : ((2 : ℚ_[2]) ^ k) ^ 2 = (2 : ℚ_[2]) ^ vx * (2 : ℚ_[2]) ^ vp * (2 : ℚ_[2]) ^ vq := by
        rw [sq, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
        congr 1; omega
      have ht2 : t ^ 2 = (ux : ℚ_[2]) * (up : ℚ_[2]) * (uq : ℚ_[2]) := by
        rw [sq, ← ht]; push_cast; rfl
      calc y ^ 2 = ((2 : ℚ_[2]) ^ k) ^ 2 * t ^ 2 := by simp [y, mul_pow]
        _ = ((2 : ℚ_[2]) ^ vx * (2 : ℚ_[2]) ^ vp * (2 : ℚ_[2]) ^ vq) *
            ((ux : ℚ_[2]) * (up : ℚ_[2]) * (uq : ℚ_[2])) := by rw [h2k, ht2]
        _ = (2 : ℚ_[2]) ^ vx * (ux : ℚ_[2]) * ((2 : ℚ_[2]) ^ vp * (up : ℚ_[2])) *
            ((2 : ℚ_[2]) ^ vq * (uq : ℚ_[2])) := by ring
    have hq1 : q2SqClass hx0 = c1 := by
      rw [q2SqClass_eq_of_decomp hx0 vx (ux : ℤ_[2]) (hunit_odd ux hux) (by simpa using hx)]
      simpa [map_intCast] using hc1
    have hq2 : q2SqClass hxp = c2 := by
      rw [q2SqClass_eq_of_decomp hxp vp (up : ℤ_[2]) (hunit_odd up hup) (by simpa using hxp_eq)]
      simpa [map_intCast] using hc2
    exact ⟨x, y, hx0, hxp, hxq, hy, hq1, hq2⟩
  -- Escreve p = 2*a + 1, q = 2*b + 1 para aritmética mod 8 uniforme
  have odd_sq : ∀ m : ℤ, m % 2 ≠ 0 → (m * m) % 8 = 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k + 1 := ⟨(m - 1) / 2, by omega⟩
    have : (2 * k + 1) * (2 * k + 1) = 4 * k * (k + 1) + 1 := by ring
    have h2 : 2 ∣ k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j * (2 * j + 1), by ring⟩
      · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
    obtain ⟨t, ht⟩ := h2
    have : (2 * k + 1) * (2 * k + 1) = 8 * t + 1 := by linear_combination 4 * ht
    omega
  have hmod8_eq : ∀ a b : ℤ, a % 8 = b % 8 → (a : ZMod 8) = (b : ZMod 8) := by
    intro a b h
    have hd : (8 : ℤ) ∣ a - b := by omega
    have h0 : ((a - b : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 8).mpr hd
    push_cast at h0; exact sub_eq_zero.mp h0
  have odd_mul : ∀ a b : ℤ, a % 2 ≠ 0 → b % 2 ≠ 0 → (a * b) % 2 ≠ 0 := by
    intro a b ha hb
    have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rw [Int.mul_emod, ha1, hb1]; norm_num
  have odd_neg : ∀ a : ℤ, a % 2 ≠ 0 → (-a) % 2 ≠ 0 := by intro a ha; omega
  have odd_add_mul2 : ∀ a c : ℤ, a % 2 ≠ 0 → (a + 2 * c) % 2 ≠ 0 := by
    intro a c ha
    rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]; exact ha
  have mod8_mul1 : ∀ a b : ℤ, a % 8 = 1 → b % 8 = 1 → (a * b) % 8 = 1 := by
    intro a b ha hb; rw [Int.mul_emod, ha, hb]; norm_num
  have mod8_add_mul8 : ∀ a c : ℤ, a % 8 = 1 → (a + 8 * c) % 8 = 1 := by
    intro a c ha; rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]; exact ha
  have hp_sq : (p * p) % 8 = 1 := odd_sq p hp
  have hq_sq : (q * q) % 8 = 1 := odd_sq q hq
  let r : ℤ := p + 2 * q
  have hr_odd : r % 2 ≠ 0 := odd_add_mul2 p q hp
  have hr_sq : (r * r) % 8 = 1 := odd_sq r hr_odd
  have hp_u8 : (p : ZMod 8) * (p : ZMod 8) = 1 := by
    have : ((p * p : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := hmod8_eq (p * p) 1 hp_sq
    simpa using this
  have hpr_odd : (p * r) % 2 ≠ 0 := odd_mul p r hp hr_odd
  have hqr_odd : (q * r) % 2 ≠ 0 := odd_mul q r hq hr_odd
  have hpq_odd : (p * q) % 2 ≠ 0 := odd_mul p q hp hq
  rcases c1 with ⟨α, u1⟩
  rcases c2 with ⟨a2, u2⟩
  obtain ⟨ha2, β, γ, hu2, hu1⟩ := hvalid
  dsimp only at ha2 hu2 hu1
  subst ha2
  cases α <;> cases β <;> cases γ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at hu1 hu2 <;>
    rw [hu1, hu2]
  · -- (false, false, false): x = 1/16
    refine mkPoint _ _ ((2 : ℚ_[2]) ^ (-4 : ℤ)) (-4) (-4) (-4) 1 (1 - 16 * p) (1 + 32 * q)
      (by omega) (by omega) (by omega) (by omega) ?_
      (by ring) (by push_cast; norm_num; ring) (by push_cast; norm_num; ring)
      rfl (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
              have hd : (8 : ℤ) ∣ (1 - 16 * p) - 1 := ⟨-2 * p, by ring⟩
              have h0 : (((1 - 16 * p) - 1 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
              push_cast at h0 ⊢; exact sub_eq_zero.mp h0)
    have : 1 * (1 - 16 * p) * (1 + 32 * q) = 1 + 8 * (4 * q - 2 * p - 64 * p * q) := by ring
    rw [this]; exact mod8_add_mul8 1 _ (by norm_num)
  · -- (false, false, true): x = 5/4
    refine mkPoint _ _ ((2 : ℚ_[2]) ^ (-2 : ℤ) * 5) (-2) (-2) (-2) 5 (5 - 4 * p) (5 + 8 * q)
      (by omega) (by omega) (by omega) (by omega) ?_
      (by ring) (by push_cast; norm_num; ring) (by push_cast; norm_num; ring)
      (by simp) (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
                    obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, p = 2 * kp + 1 := ⟨(p - 1) / 2, by omega⟩
                    have hd : (8 : ℤ) ∣ (5 - 4 * p) - 1 := ⟨-kp, by rw [hkp]; ring⟩
                    have h0 : (((5 - 4 * p) - 1 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
                    push_cast at h0 ⊢; exact sub_eq_zero.mp h0)
    obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, p = 2 * kp + 1 := ⟨(p - 1) / 2, by omega⟩
    have : 5 * (5 - 4 * p) * (5 + 8 * q) = 1 + 8 * (3 + 5 * q - 25 * kp - 40 * kp * q) := by rw [hkp]; ring
    rw [this]; exact mod8_add_mul8 1 _ (by norm_num)
  · -- (false, true, false): x = p + 16*p*r
    refine mkPoint _ _ (((p + 16 * p * r : ℤ) : ℚ_[2])) 0 4 0 (p + 16 * p * r) (p * r) (r + 16 * p * r)
      (by have h : p + 16 * p * r = p + 2 * (8 * p * r) := by ring
          rw [h]; exact odd_add_mul2 p _ hp)
      hpr_odd
      (by have h : r + 16 * p * r = r + 2 * (8 * p * r) := by ring
          rw [h]; exact odd_add_mul2 r _ hr_odd)
      (by omega) ?_
      (by simp) (by push_cast; norm_num; ring) (by simp only [r]; push_cast; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          have hd : (8 : ℤ) ∣ (p + 16 * p * r) - p := ⟨2 * p * r, by ring⟩
          have h0 : (((p + 16 * p * r) - p : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          push_cast at h0 ⊢; exact sub_eq_zero.mp h0)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩; simp [r])
    have : (p + 16 * p * r) * (p * r) * (r + 16 * p * r) =
        (p * p) * (r * r) + 8 * (2 * p * p * r * r * (p + r + 16 * p * r)) := by ring
    rw [this]; exact mod8_add_mul8 _ _ (mod8_mul1 _ _ hp_sq hr_sq)
  · -- (false, true, true): x = p + 4*p*r
    refine mkPoint _ _ (((p + 4 * p * r : ℤ) : ℚ_[2])) 0 2 0 (p + 4 * p * r) (p * r) (r + 4 * p * r)
      (by have h : p + 4 * p * r = p + 2 * (2 * p * r) := by ring
          rw [h]; exact odd_add_mul2 p _ hp)
      hpr_odd
      (by have h : r + 4 * p * r = r + 2 * (2 * p * r) := by ring
          rw [h]; exact odd_add_mul2 r _ hr_odd)
      (by omega) ?_
      (by simp) (by push_cast; norm_num; ring) (by simp only [r]; push_cast; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          obtain ⟨kr, hkr⟩ : ∃ kr : ℤ, r = 2 * kr + 1 := ⟨(r - 1) / 2, by omega⟩
          have hd : (8 : ℤ) ∣ (p + 4 * p * r) - p * 5 := ⟨p * kr, by rw [hkr]; ring⟩
          have h0 : (((p + 4 * p * r) - p * 5 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          push_cast at h0 ⊢; exact sub_eq_zero.mp h0)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩; simp [r])
    obtain ⟨s, hs⟩ : ∃ s : ℤ, p + r = 2 * s := ⟨(p + r) / 2, by omega⟩
    have h1 : (p + 4 * p * r) * (p * r) * (r + 4 * p * r) =
        (p * p) * (r * r) + 8 * ((p * r) * (p * r) * (s + 2 * p * r)) := by
      have : (p + 4 * p * r) * (p * r) * (r + 4 * p * r) =
          (p * p) * (r * r) + 4 * (p * r) * (p * r) * (p + r) + 16 * (p * r) * (p * r) * (p * r) := by ring
      rw [this, hs]; ring
    rw [h1]; exact mod8_add_mul8 _ _ (mod8_mul1 _ _ hp_sq hr_sq)
  · -- (true, false, false): x = -32*p*q
    refine mkPoint _ _ (((-32 * p * q : ℤ) : ℚ_[2])) 5 0 1 (-p * q) (-p - 32 * p * q) (q - 16 * p * q)
      (by have h : -p * q = -(p * q) := by ring
          rw [h]; exact odd_neg _ hpq_odd)
      (by have h : -p - 32 * p * q = (-p) + 2 * (-16 * p * q) := by ring
          rw [h]; exact odd_add_mul2 (-p) _ (odd_neg p hp))
      (by have h : q - 16 * p * q = q + 2 * (-8 * p * q) := by ring
          rw [h]; exact odd_add_mul2 q _ hq)
      (by omega) ?_
      (by push_cast; norm_num; ring) (by push_cast; norm_num; ring) (by push_cast; norm_num; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩; push_cast; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          have hd : (8 : ℤ) ∣ (-p - 32 * p * q) - (-p) := ⟨-4 * p * q, by ring⟩
          have h0 : (((-p - 32 * p * q) - (-p) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          push_cast at h0 ⊢; exact sub_eq_zero.mp h0)
    have : (-p * q) * (-p - 32 * p * q) * (q - 16 * p * q) =
        (p * p) * (q * q) + 8 * (2 * p * p * q * q * (2 * q - p - 32 * p * q)) := by ring
    rw [this]; exact mod8_add_mul8 _ _ (mod8_mul1 _ _ hp_sq hq_sq)
  · -- (true, false, true): x = -40*p*q
    refine mkPoint _ _ (((-40 * p * q : ℤ) : ℚ_[2])) 3 0 1 (-5 * p * q) (-p - 40 * p * q) (q - 20 * p * q)
      (by have h : -5 * p * q = (-5) * (p * q) := by ring
          rw [h]; exact odd_mul (-5) _ (by omega) hpq_odd)
      (by have h : -p - 40 * p * q = (-p) + 2 * (-20 * p * q) := by ring
          rw [h]; exact odd_add_mul2 (-p) _ (odd_neg p hp))
      (by have h : q - 20 * p * q = q + 2 * (-10 * p * q) := by ring
          rw [h]; exact odd_add_mul2 q _ hq)
      (by omega) ?_
      (by push_cast; norm_num; ring) (by push_cast; norm_num; ring) (by push_cast; norm_num; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩; push_cast; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          have hd : (8 : ℤ) ∣ (-p - 40 * p * q) - (-p) := ⟨-5 * p * q, by ring⟩
          have h0 : (((-p - 40 * p * q) - (-p) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          push_cast at h0 ⊢; exact sub_eq_zero.mp h0)
    obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, p = 2 * kp + 1 := ⟨(p - 1) / 2, by omega⟩
    have h1 : (-5 * p * q) * (-p - 40 * p * q) * (q - 20 * p * q) =
        (p * p) * (q * q) * (5 - 100 * p + 200 * q - 4000 * p * q) := by ring
    have h2 : (5 - 100 * p + 200 * q - 4000 * p * q) % 8 = 1 := by
      have : 5 - 100 * p + 200 * q - 4000 * p * q =
          1 + 8 * (-12 - 25 * kp + 25 * q - 500 * p * q) := by rw [hkp]; ring
      rw [this]; exact mod8_add_mul8 1 _ (by norm_num)
    rw [h1]; exact mod8_mul1 _ _ (mod8_mul1 _ _ hp_sq hq_sq) h2
  · -- (true, true, false): x = -2*q + 32*q*r
    refine mkPoint _ _ (((-2 * q + 32 * q * r : ℤ) : ℚ_[2])) 1 0 5 (-q + 16 * q * r) (-r + 32 * q * r) (q * r)
      (by have h : -q + 16 * q * r = (-q) + 2 * (8 * q * r) := by ring
          rw [h]; exact odd_add_mul2 (-q) _ (odd_neg q hq))
      (by have h : -r + 32 * q * r = (-r) + 2 * (16 * q * r) := by ring
          rw [h]; exact odd_add_mul2 (-r) _ (odd_neg r hr_odd))
      hqr_odd
      (by omega) ?_
      (by push_cast; norm_num; ring)
      (by simp only [r]; push_cast; norm_num; ring)
      (by push_cast; norm_num; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          have hd : (8 : ℤ) ∣ (-q + 16 * q * r) - (-q) := ⟨2 * q * r, by ring⟩
          have h0 : (((-q + 16 * q * r) - (-q) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          have h1 : ((-q + 16 * q * r : ℤ) : ZMod 8) = -(q : ZMod 8) := by
            push_cast at h0 ⊢; exact sub_eq_zero.mp h0
          rw [h1]; linear_combination (q : ZMod 8) * hp_u8)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          have hd : (8 : ℤ) ∣ (-r + 32 * q * r) - (-r) := ⟨4 * q * r, by ring⟩
          have h0 : (((-r + 32 * q * r) - (-r) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          have h1 : ((-r + 32 * q * r : ℤ) : ZMod 8) = -(r : ZMod 8) := by
            push_cast at h0 ⊢; exact sub_eq_zero.mp h0
          rw [h1]; simp only [r]; push_cast
          linear_combination ((p : ZMod 8) + 2 * (q : ZMod 8)) * hp_u8)
    have : (-q + 16 * q * r) * (-r + 32 * q * r) * (q * r) =
        (q * q) * (r * r) + 8 * (2 * q * q * r * r * (32 * q * r - 2 * q - r)) := by ring
    rw [this]; exact mod8_add_mul8 _ _ (mod8_mul1 _ _ hq_sq hr_sq)
  · -- (true, true, true): x = -2*q + 40*q*r
    refine mkPoint _ _ (((-2 * q + 40 * q * r : ℤ) : ℚ_[2])) 1 0 3 (-q + 20 * q * r) (-r + 40 * q * r) (5 * q * r)
      (by have h : -q + 20 * q * r = (-q) + 2 * (10 * q * r) := by ring
          rw [h]; exact odd_add_mul2 (-q) _ (odd_neg q hq))
      (by have h : -r + 40 * q * r = (-r) + 2 * (20 * q * r) := by ring
          rw [h]; exact odd_add_mul2 (-r) _ (odd_neg r hr_odd))
      (by have h : 5 * q * r = 5 * (q * r) := by ring
          rw [h]; exact odd_mul 5 _ (by omega) hqr_odd)
      (by omega) ?_
      (by push_cast; norm_num; ring)
      (by simp only [r]; push_cast; norm_num; ring)
      (by push_cast; norm_num; ring)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          obtain ⟨kr, hkr⟩ : ∃ kr : ℤ, r = 2 * kr + 1 := ⟨(r - 1) / 2, by omega⟩
          have hd : (8 : ℤ) ∣ (-q + 20 * q * r) - (-5 * q) := ⟨3 * q + 5 * q * kr, by rw [hkr]; ring⟩
          have h0 : (((-q + 20 * q * r) - (-5 * q) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          have h1 : ((-q + 20 * q * r : ℤ) : ZMod 8) = -5 * (q : ZMod 8) := by
            push_cast at h0 ⊢; exact sub_eq_zero.mp h0
          rw [h1]; linear_combination 5 * (q : ZMod 8) * hp_u8)
      (by simp only [Prod.mk.injEq]; refine ⟨rfl, ?_⟩
          have hd : (8 : ℤ) ∣ (-r + 40 * q * r) - (-r) := ⟨5 * q * r, by ring⟩
          have h0 : (((-r + 40 * q * r) - (-r) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
          have h1 : ((-r + 40 * q * r : ℤ) : ZMod 8) = -(r : ZMod 8) := by
            push_cast at h0 ⊢; exact sub_eq_zero.mp h0
          rw [h1]; simp only [r]; push_cast
          linear_combination ((p : ZMod 8) + 2 * (q : ZMod 8)) * hp_u8)
    obtain ⟨kr, hkr⟩ : ∃ kr : ℤ, r = 2 * kr + 1 := ⟨(r - 1) / 2, by omega⟩
    have h1 : (-q + 20 * q * r) * (-r + 40 * q * r) * (5 * q * r) =
        (q * q) * (r * r) * (5 - 100 * r - 200 * q + 4000 * q * r) := by ring
    have h2 : (5 - 100 * r - 200 * q + 4000 * q * r) % 8 = 1 := by
      have : 5 - 100 * r - 200 * q + 4000 * q * r =
          1 + 8 * (-12 - 25 * kr - 25 * q + 500 * q * r) := by rw [hkr]; ring
      rw [this]; exact mod8_add_mul8 1 _ (by norm_num)
    rw [h1]; exact mod8_mul1 _ _ (mod8_mul1 _ _ hq_sq hr_sq) h2

/-- **Solidez 2-ádica universal em `ℚ_[2]`:**
    Para TODOS os inteiros ímpares `p, q` e TODO ponto afim `(x, y) ∈ E^(p,q)(ℚ_[2])`
    (`x ∉ {0, p, -2q}`), o par de classes de quadrado de `(x, x - p)` satisfaz `q2Cond2 p q`. -/
theorem engrossada_padic2_sound {p q : ℤ} (hp : p % 2 ≠ 0) (hq : q % 2 ≠ 0)
    {x y : ℚ_[2]} (hcurve : y ^ 2 = x * (x - (p : ℚ_[2])) * (x + 2 * (q : ℚ_[2])))
    (hx0 : x ≠ 0) (hxp0 : x - (p : ℚ_[2]) ≠ 0) (hxq0 : x + 2 * (q : ℚ_[2]) ≠ 0) :
    q2Cond2 p q (q2SqClass hx0) (q2SqClass hxp0) := by
  have hprod_sq : IsSquare (x * (x - (p : ℚ_[2])) * (x + 2 * (q : ℚ_[2]))) :=
    ⟨y, by rw [← sq, hcurve]⟩
  obtain ⟨hv_even, hu_prod⟩ := padic2_mul_isSquare_iff hx0 hxp0 hxq0 hprod_sq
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
  have hmod_p : PadicInt.toZModPow 3 (p : ℤ_[2]) = (p : ZMod 8) := by simp [map_intCast]
  have hmod_q : PadicInt.toZModPow 3 (q : ℤ_[2]) = (q : ZMod 8) := by simp [map_intCast]
  have hp_u8 : IsUnit (p : ZMod 8) := by
    have h1 : (p % 8) = 1 ∨ (p % 8) = 3 ∨ (p % 8) = 5 ∨ (p % 8) = 7 := by omega
    have heq : ∀ a : ℤ, p % 8 = a → (p : ZMod 8) = (a : ZMod 8) := by
      intro a ha
      have hd : (8 : ℤ) ∣ p - a := by omega
      have h0 : ((p - a : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (p - a) 8).mpr hd
      push_cast at h0; exact sub_eq_zero.mp h0
    rcases h1 with h | h | h | h <;> rw [heq _ h] <;> decide
  have hq_u8 : IsUnit (q : ZMod 8) := by
    have h1 : (q % 8) = 1 ∨ (q % 8) = 3 ∨ (q % 8) = 5 ∨ (q % 8) = 7 := by omega
    have heq : ∀ a : ℤ, q % 8 = a → (q : ZMod 8) = (a : ZMod 8) := by
      intro a ha
      have hd : (8 : ℤ) ∣ q - a := by omega
      have h0 : ((q - a : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (q - a) 8).mpr hd
      push_cast at h0; exact sub_eq_zero.mp h0
    rcases h1 with h | h | h | h <;> rw [heq _ h] <;> decide
  set v : ℤ := x.valuation with hv_def
  let ux : ℤ_[2] := unitPart2 hx0
  have hux_unit : IsUnit ux := unitPart_isUnit hx0
  have hx_decomp : x = (2 : ℚ_[2]) ^ v * (ux : ℚ_[2]) := by
    change x = (2 : ℚ_[2]) ^ v * (x * (2 : ℚ_[2]) ^ (-v))
    rw [mul_comm ((2 : ℚ_[2]) ^ v), mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; simp
  have hq1_val : q2SqClass hx0 = (v % 2 != 0, PadicInt.toZModPow 3 ux) :=
    q2SqClass_eq_of_decomp hx0 v ux hux_unit hx_decomp
  have hux_u8 : IsUnit (PadicInt.toZModPow 3 ux) := hux_unit.map _
  -- Análise completa por casos de v = v_2(x)
  by_cases hv_lt : v ≤ -3
  · -- Caso A: v ≤ -3 ⇒ ((false, 1), (false, 1)), i.e. (β=false, γ=false)
    let k1 : ℕ := (-v).toNat
    have hk1 : (k1 : ℤ) = -v := Int.toNat_of_nonneg (by omega)
    let up : ℤ_[2] := ux - (2 : ℤ_[2]) ^ k1 * (p : ℤ_[2])
    let uq : ℤ_[2] := ux + (2 : ℤ_[2]) ^ (k1 + 1) * (q : ℤ_[2])
    have hup_mod : PadicInt.toZModPow 3 up = PadicInt.toZModPow 3 ux := by
      simp [up, h2pow3_0 k1 (by omega)]
    have huq_mod : PadicInt.toZModPow 3 uq = PadicInt.toZModPow 3 ux := by
      simp [uq, h2pow3_0 (k1 + 1) (by omega)]
    have hup_u : IsUnit up := padic2_isUnit_of_toZModPow3 (hup_mod ▸ hux_u8)
    have huq_u : IsUnit uq := padic2_isUnit_of_toZModPow3 (huq_mod ▸ hux_u8)
    have hxp_d : x - (p : ℚ_[2]) = (2 : ℚ_[2]) ^ v * (up : ℚ_[2]) := by
      rw [hx_decomp]
      have hcoe : (up : ℚ_[2]) = (ux : ℚ_[2]) - (2 : ℚ_[2]) ^ k1 * (p : ℚ_[2]) := by
        simp [up, hcoe2pow]
      rw [hcoe, mul_sub, ← mul_assoc, ← zpow_natCast, hk1,
          ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; simp
    have hxq_d : x + 2 * (q : ℚ_[2]) = (2 : ℚ_[2]) ^ v * (uq : ℚ_[2]) := by
      rw [hx_decomp]
      have hcoe : (uq : ℚ_[2]) = (ux : ℚ_[2]) + (2 : ℚ_[2]) ^ (k1 + 1) * (q : ℚ_[2]) := by
        simp [uq, hcoe2pow]
      rw [hcoe, mul_add, pow_succ, ← mul_assoc, ← mul_assoc, ← zpow_natCast, hk1,
          ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; simp
    have hqp := q2SqClass_eq_of_decomp hxp0 v up hup_u hxp_d
    have hqq := q2SqClass_eq_of_decomp hxq0 v uq huq_u hxq_d
    have hv_p := padic2_val_eq_of_decomp hxp0 v up hup_u hxp_d
    have hv_q := padic2_val_eq_of_decomp hxq0 v uq huq_u hxq_d
    rw [hv_p, hv_q] at hv_even
    have hv_ev : v % 2 = 0 := by omega
    rw [hq1_val, hqp, hqq, hup_mod, huq_mod] at hu_prod
    have hux1 : PadicInt.toZModPow 3 ux = 1 := by
      have h1 : ∀ t : ZMod 8, IsUnit t → t * t * t = 1 → t = 1 := by decide
      exact h1 _ hux_u8 hu_prod
    unfold q2Cond2
    rw [hq1_val, hqp, hup_mod, hux1, hv_ev]
    exact ⟨by simp, false, false, by simp, by simp⟩
  · by_cases hv_m2 : v = -2
    · -- Caso B: v = -2 ⇒ ((false, 5), (false, 1)), i.e. (β=false, γ=true)
      let up : ℤ_[2] := ux - 4 * (p : ℤ_[2])
      let uq : ℤ_[2] := ux + 8 * (q : ℤ_[2])
      have hup_mod : PadicInt.toZModPow 3 up = PadicInt.toZModPow 3 ux + 4 := by
        have h1 : PadicInt.toZModPow 3 up = PadicInt.toZModPow 3 ux - 4 * (p : ZMod 8) := by
          simp [up, hmod4, hmod_p]
        rw [h1]
        have h2 : ∀ t a : ZMod 8, IsUnit a → t - 4 * a = t + 4 := by decide
        exact h2 _ _ hp_u8
      have huq_mod : PadicInt.toZModPow 3 uq = PadicInt.toZModPow 3 ux := by
        have h8 : PadicInt.toZModPow 3 (8 : ℤ_[2]) = 0 := by
          change PadicInt.toZModPow 3 ((8 : ℕ) : ℤ_[2]) = 0; rw [map_natCast]; decide
        simp [uq, h8]
      have hup_u : IsUnit up := padic2_isUnit_of_toZModPow3 (by
        rw [hup_mod]
        have h : ∀ t : ZMod 8, IsUnit t → IsUnit (t + 4) := by decide
        exact h _ hux_u8)
      have huq_u : IsUnit uq := padic2_isUnit_of_toZModPow3 (huq_mod ▸ hux_u8)
      have hxp_d : x - (p : ℚ_[2]) = (2 : ℚ_[2]) ^ (-2 : ℤ) * (up : ℚ_[2]) := by
        rw [hx_decomp, hv_m2]
        have hcoe : (up : ℚ_[2]) = (ux : ℚ_[2]) - 4 * (p : ℚ_[2]) := by simp [up, hcoe4]
        rw [hcoe]; norm_num; ring
      have hxq_d : x + 2 * (q : ℚ_[2]) = (2 : ℚ_[2]) ^ (-2 : ℤ) * (uq : ℚ_[2]) := by
        rw [hx_decomp, hv_m2]
        have hcoe : (uq : ℚ_[2]) = (ux : ℚ_[2]) + 8 * (q : ℚ_[2]) := by simp [uq, hcoe8]
        rw [hcoe]; norm_num; ring
      have hqp := q2SqClass_eq_of_decomp hxp0 (-2) up hup_u hxp_d
      have hqq := q2SqClass_eq_of_decomp hxq0 (-2) uq huq_u hxq_d
      rw [hq1_val, hqp, hqq, hup_mod, huq_mod] at hu_prod
      have hux5 : PadicInt.toZModPow 3 ux = 5 := by
        have h1 : ∀ t : ZMod 8, IsUnit t → t * (t + 4) * t = 1 → t = 5 := by decide
        exact h1 _ hux_u8 hu_prod
      unfold q2Cond2
      rw [hq1_val, hqp, hup_mod, hux5, hv_m2]
      exact ⟨by simp, false, true, by simp; decide, by simp⟩
    · by_cases hv_m1 : v = -1
      · -- Caso C: v = -1 (impossível: soma das valorações é -3, ímpar)
        let up : ℤ_[2] := ux - 2 * (p : ℤ_[2])
        let uq : ℤ_[2] := ux + 4 * (q : ℤ_[2])
        have hup_u : IsUnit up := padic2_isUnit_of_toZModPow3 (by
          have h1 : PadicInt.toZModPow 3 up = PadicInt.toZModPow 3 ux - 2 * (p : ZMod 8) := by
            simp [up, hmod2, hmod_p]
          rw [h1]
          have h2 : ∀ t a : ZMod 8, IsUnit t → IsUnit (t - 2 * a) := by decide
          exact h2 _ _ hux_u8)
        have huq_u : IsUnit uq := padic2_isUnit_of_toZModPow3 (by
          have h1 : PadicInt.toZModPow 3 uq = PadicInt.toZModPow 3 ux + 4 * (q : ZMod 8) := by
            simp [uq, hmod4, hmod_q]
          rw [h1]
          have h2 : ∀ t a : ZMod 8, IsUnit t → IsUnit (t + 4 * a) := by decide
          exact h2 _ _ hux_u8)
        have hxp_d : x - (p : ℚ_[2]) = (2 : ℚ_[2]) ^ (-1 : ℤ) * (up : ℚ_[2]) := by
          rw [hx_decomp, hv_m1]
          have hcoe : (up : ℚ_[2]) = (ux : ℚ_[2]) - 2 * (p : ℚ_[2]) := by simp [up, hcoe2]
          rw [hcoe]; norm_num; ring
        have hxq_d : x + 2 * (q : ℚ_[2]) = (2 : ℚ_[2]) ^ (-1 : ℤ) * (uq : ℚ_[2]) := by
          rw [hx_decomp, hv_m1]
          have hcoe : (uq : ℚ_[2]) = (ux : ℚ_[2]) + 4 * (q : ℚ_[2]) := by simp [uq, hcoe4]
          rw [hcoe]; norm_num; ring
        have hv_p := padic2_val_eq_of_decomp hxp0 (-1) up hup_u hxp_d
        have hv_q := padic2_val_eq_of_decomp hxq0 (-1) uq huq_u hxq_d
        rw [hv_m1, hv_p, hv_q] at hv_even
        omega
      · by_cases hv_0 : v = 0
        · -- Caso D: v = 0 ⇒ ux ∈ {p, 5p} (mod 8), v(x - p) par, u_p = p*r (β=true, γ=false/true)
          let uq : ℤ_[2] := ux + 2 * (q : ℤ_[2])
          have huq_mod : PadicInt.toZModPow 3 uq = PadicInt.toZModPow 3 ux + 2 * (q : ZMod 8) := by
            simp [uq, hmod2, hmod_q]
          have huq_u : IsUnit uq := padic2_isUnit_of_toZModPow3 (by
            rw [huq_mod]
            have h1 : ∀ t a : ZMod 8, IsUnit t → IsUnit (t + 2 * a) := by decide
            exact h1 _ _ hux_u8)
          have hxq_d : x + 2 * (q : ℚ_[2]) = (2 : ℚ_[2]) ^ (0 : ℤ) * (uq : ℚ_[2]) := by
            rw [hx_decomp, hv_0]; simp [uq, hcoe2]
          have hqq := q2SqClass_eq_of_decomp hxq0 0 uq huq_u hxq_d
          have hv_q := padic2_val_eq_of_decomp hxq0 0 uq huq_u hxq_d
          rw [hv_0, hv_q] at hv_even
          let dxp : ℤ_[2] := ux - (p : ℤ_[2])
          have hdxp_coe : (dxp : ℚ_[2]) = x - (p : ℚ_[2]) := by rw [hx_decomp, hv_0]; simp [dxp]
          have hdxp_ne : dxp ≠ 0 := fun h0 => hxp0 (by rw [← hdxp_coe, h0]; simp)
          have hdxp_val : (x - (p : ℚ_[2])).valuation = (dxp.valuation : ℤ) := by
            rw [← hdxp_coe]; exact PadicInt.valuation_coe dxp
          have hdxp_mod : PadicInt.toZModPow 3 dxp = PadicInt.toZModPow 3 ux - (p : ZMod 8) := by
            simp [dxp, hmod_p]
          -- dxp é par (ux e p são ímpares) e tem valoração par ⇒ dxp.valuation ≥ 2 ⇒ 4 ∣ (ux - p)
          have hdxp_ge1 : 1 ≤ dxp.valuation := by
            rw [← PadicInt.mem_span_pow_iff_le_valuation dxp hdxp_ne 1,
                ← PadicInt.ker_toZModPow 1]
            show PadicInt.toZModPow 1 dxp = 0
            have hcast := PadicInt.cast_toZModPow (p := 2) 1 3 (by norm_num) dxp
            rw [← hcast, hdxp_mod]
            have h1 : ∀ t a : ZMod 8, IsUnit t → IsUnit a → ZMod.cast (t - a) = (0 : ZMod 2) := by decide
            exact h1 _ _ hux_u8 hp_u8
          have hdxp_ge2 : 2 ≤ dxp.valuation := by omega
          have hdxp_mod4 : ZMod.cast (PadicInt.toZModPow 3 ux - (p : ZMod 8)) = (0 : ZMod 4) := by
            rw [← hdxp_mod]
            have hcast := PadicInt.cast_toZModPow (p := 2) 2 3 (by norm_num) dxp
            rw [hcast]
            rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 2]
            exact (PadicInt.mem_span_pow_iff_le_valuation dxp hdxp_ne 2).mpr hdxp_ge2
          have hux_p5p : PadicInt.toZModPow 3 ux = (p : ZMod 8) ∨
              PadicInt.toZModPow 3 ux = (p : ZMod 8) * 5 := by
            have h1 : ∀ t a : ZMod 8, IsUnit t → IsUnit a →
                ZMod.cast (t - a) = (0 : ZMod 4) → t = a ∨ t = a * 5 := by decide
            exact h1 _ _ hux_u8 hp_u8 hdxp_mod4
          have hqp_par : (q2SqClass hxp0).1 = false := by unfold q2SqClass; simp; omega
          rw [hq1_val, hqq, huq_mod] at hu_prod
          unfold q2Cond2
          refine ⟨hqp_par, ?_⟩
          rw [hq1_val, hv_0]
          rcases hux_p5p with h1 | h5
          · rw [h1] at hu_prod ⊢
            refine ⟨true, false, ?_, by simp⟩
            have hsolve : ∀ a b s : ZMod 8, IsUnit a → IsUnit b →
                a * s * (a + 2 * b) = 1 → s = a * (a + 2 * b) := by decide
            simpa using hsolve (p : ZMod 8) (q : ZMod 8) (q2SqClass hxp0).2 hp_u8 hq_u8 hu_prod
          · rw [h5] at hu_prod ⊢
            refine ⟨true, true, ?_, by simp⟩
            have hsolve : ∀ a b s : ZMod 8, IsUnit a → IsUnit b →
                (a * 5) * s * (a * 5 + 2 * b) = 1 → s = a * (a + 2 * b) := by decide
            simpa using hsolve (p : ZMod 8) (q : ZMod 8) (q2SqClass hxp0).2 hp_u8 hq_u8 hu_prod
        · by_cases hv_1 : v = 1
          · -- Caso E: v = 1 ⇒ ux ∈ {-q, -5q} (mod 8), u_p = -r (α=true, β=true, γ=false/true)
            let up : ℤ_[2] := 2 * ux - (p : ℤ_[2])
            have hup_mod : PadicInt.toZModPow 3 up = 2 * PadicInt.toZModPow 3 ux - (p : ZMod 8) := by
              simp [up, hmod2, hmod_p]
            have hup_u : IsUnit up := padic2_isUnit_of_toZModPow3 (by
              rw [hup_mod]
              have h1 : ∀ t a : ZMod 8, IsUnit a → IsUnit (2 * t - a) := by decide
              exact h1 _ _ hp_u8)
            have hxp_d : x - (p : ℚ_[2]) = (2 : ℚ_[2]) ^ (0 : ℤ) * (up : ℚ_[2]) := by
              rw [hx_decomp, hv_1]
              have hcoe : (up : ℚ_[2]) = 2 * (ux : ℚ_[2]) - (p : ℚ_[2]) := by simp [up, hcoe2]
              rw [hcoe]; norm_num
            have hqp := q2SqClass_eq_of_decomp hxp0 0 up hup_u hxp_d
            have hv_p := padic2_val_eq_of_decomp hxp0 0 up hup_u hxp_d
            rw [hv_1, hv_p] at hv_even
            let dxq : ℤ_[2] := 2 * (ux + (q : ℤ_[2]))
            have hdxq_coe : (dxq : ℚ_[2]) = x + 2 * (q : ℚ_[2]) := by
              rw [hx_decomp, hv_1]
              have hcoe : (dxq : ℚ_[2]) = 2 * ((ux : ℚ_[2]) + (q : ℚ_[2])) := by simp [dxq, hcoe2]
              rw [hcoe]; norm_num; ring
            have hdxq_ne : dxq ≠ 0 := fun h0 => hxq0 (by rw [← hdxq_coe, h0]; simp)
            have hdxq_val : (x + 2 * (q : ℚ_[2])).valuation = (dxq.valuation : ℤ) := by
              rw [← hdxq_coe]; exact PadicInt.valuation_coe dxq
            have hdxq_mod : PadicInt.toZModPow 3 dxq = 2 * (PadicInt.toZModPow 3 ux + (q : ZMod 8)) := by
              simp [dxq, hmod2, hmod_q]
            have hdxq_ge2 : 2 ≤ dxq.valuation := by
              rw [← PadicInt.mem_span_pow_iff_le_valuation dxq hdxq_ne 2,
                  ← PadicInt.ker_toZModPow 2]
              show PadicInt.toZModPow 2 dxq = 0
              have hcast := PadicInt.cast_toZModPow (p := 2) 2 3 (by norm_num) dxq
              rw [← hcast, hdxq_mod]
              have h1 : ∀ t b : ZMod 8, IsUnit t → IsUnit b →
                  ZMod.cast (2 * (t + b)) = (0 : ZMod 4) := by decide
              exact h1 _ _ hux_u8 hq_u8
            have hdxq_ge3 : 3 ≤ dxq.valuation := by omega
            have hdxq_0mod8 : PadicInt.toZModPow 3 dxq = 0 := by
              rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 3]
              exact (PadicInt.mem_span_pow_iff_le_valuation dxq hdxq_ne 3).mpr hdxq_ge3
            rw [hdxq_mod] at hdxq_0mod8
            have hux_q5q : PadicInt.toZModPow 3 ux = -((p : ZMod 8) * (q : ZMod 8)) * (p : ZMod 8) ∨
                PadicInt.toZModPow 3 ux = -((p : ZMod 8) * (q : ZMod 8)) * (p : ZMod 8) * 5 := by
              have h1 : ∀ t a b : ZMod 8, IsUnit t → IsUnit a → IsUnit b →
                  2 * (t + b) = 0 → t = -(a * b) * a ∨ t = -(a * b) * a * 5 := by decide
              exact h1 _ _ _ hux_u8 hp_u8 hq_u8 hdxq_0mod8
            have hup_eq : PadicInt.toZModPow 3 up = -(p : ZMod 8) * ((p : ZMod 8) * ((p : ZMod 8) + 2 * (q : ZMod 8))) := by
              rw [hup_mod]
              have h1 : ∀ t a b : ZMod 8, IsUnit a → IsUnit b →
                  2 * (t + b) = 0 → 2 * t - a = -a * (a * (a + 2 * b)) := by decide
              exact h1 _ _ _ hp_u8 hq_u8 hdxq_0mod8
            unfold q2Cond2
            rw [hq1_val, hqp, hup_eq, hv_1]
            refine ⟨by simp, ?_⟩
            rcases hux_q5q with h1 | h5
            · exact ⟨true, false, by simp, by simp [h1]⟩
            · exact ⟨true, true, by simp, by simp [h5]⟩
          · -- Caso F: v ≥ 2 ⇒ v ≥ 3 ímpar, u_p = -p, u_x ∈ {-pq, -5pq} (α=true, β=false, γ=false/true)
            have hv_ge2 : 2 ≤ v := by omega
            let k : ℕ := (v - 1).toNat
            have hk : (k : ℤ) = v - 1 := Int.toNat_of_nonneg (by omega)
            have hk_ge1 : 1 ≤ k := by omega
            let uq : ℤ_[2] := (2 : ℤ_[2]) ^ k * ux + (q : ℤ_[2])
            let up : ℤ_[2] := (2 : ℤ_[2]) ^ (k + 1) * ux - (p : ℤ_[2])
            have h2k_even : (PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k)).val % 2 = 0 := by
              rw [map_pow, map_ofNat]
              have hpow : (2 : ZMod 8) ^ k = 2 * (2 : ZMod 8) ^ (k - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
              rw [hpow]
              have h1 : ∀ a : ZMod 8, ((2 : ZMod 8) * a).val % 2 = 0 := by decide
              exact h1 _
            have huq_u : IsUnit uq := padic2_isUnit_of_toZModPow3 (by
              have h1 : PadicInt.toZModPow 3 uq =
                  PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) * PadicInt.toZModPow 3 ux + (q : ZMod 8) := by
                simp [uq, hmod_q]
              rw [h1]
              have h2 : ∀ a t b : ZMod 8, a.val % 2 = 0 → IsUnit b → IsUnit (a * t + b) := by decide
              exact h2 _ _ _ h2k_even hq_u8)
            have hup_u : IsUnit up := padic2_isUnit_of_toZModPow3 (by
              have hpk : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ (k + 1)) =
                  2 * PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) := by
                rw [pow_succ' (2 : ℤ_[2]), map_mul, map_ofNat]
              have h1 : PadicInt.toZModPow 3 up =
                  2 * PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) * PadicInt.toZModPow 3 ux - (p : ZMod 8) := by
                simp [up, hpk, hmod_p, mul_assoc]
              rw [h1]
              have h2 : ∀ a t b : ZMod 8, IsUnit b → IsUnit (2 * a * t - b) := by decide
              exact h2 _ _ _ hp_u8)
            have hxq_d : x + 2 * (q : ℚ_[2]) = (2 : ℚ_[2]) ^ (1 : ℤ) * (uq : ℚ_[2]) := by
              rw [hx_decomp]
              have hcoe : (uq : ℚ_[2]) = (2 : ℚ_[2]) ^ k * (ux : ℚ_[2]) + (q : ℚ_[2]) := by
                simp [uq, hcoe2pow]
              rw [hcoe, mul_add, ← mul_assoc, zpow_one, ← zpow_natCast,
                  ← zpow_one_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), hk]
              have hv_eq : (1 : ℤ) + (v - 1) = v := by omega
              rw [hv_eq]
            have hxp_d : x - (p : ℚ_[2]) = (2 : ℚ_[2]) ^ (0 : ℤ) * (up : ℚ_[2]) := by
              rw [hx_decomp]
              have hcoe : (up : ℚ_[2]) = (2 : ℚ_[2]) ^ (k + 1) * (ux : ℚ_[2]) - (p : ℚ_[2]) := by
                simp [up, hcoe2pow]
              rw [hcoe, zpow_zero, one_mul, pow_succ, ← zpow_natCast, hk,
                  ← zpow_add_one₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
              have hv_eq : (v - 1) + 1 = v := by omega
              rw [hv_eq]
            have hqq := q2SqClass_eq_of_decomp hxq0 1 uq huq_u hxq_d
            have hqp := q2SqClass_eq_of_decomp hxp0 0 up hup_u hxp_d
            have hv_q := padic2_val_eq_of_decomp hxq0 1 uq huq_u hxq_d
            have hv_p := padic2_val_eq_of_decomp hxp0 0 up hup_u hxp_d
            rw [hv_q, hv_p] at hv_even
            have hv_ge3 : 3 ≤ v := by omega
            have hk_ge2 : 2 ≤ k := by omega
            have h2k1_0 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ (k + 1)) = 0 := h2pow3_0 (k + 1) (by omega)
            have hup_mod : PadicInt.toZModPow 3 up = -(p : ZMod 8) := by
              simp [up, h2k1_0, hmod_p]
            have huq_q5q : PadicInt.toZModPow 3 uq = (q : ZMod 8) ∨
                PadicInt.toZModPow 3 uq = (q : ZMod 8) * 5 := by
              have h1 : PadicInt.toZModPow 3 uq =
                  PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) * PadicInt.toZModPow 3 ux + (q : ZMod 8) := by
                simp [uq, hmod_q]
              rw [h1]
              by_cases hk2 : k = 2
              · have h4 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) = 4 := by
                  rw [hk2, map_pow, map_ofNat]; decide
                rw [h4]
                have h5 : ∀ t b : ZMod 8, IsUnit t → IsUnit b → (4 : ZMod 8) * t + b = b * 5 := by decide
                exact Or.inr (h5 _ _ hux_u8 hq_u8)
              · have h0 : PadicInt.toZModPow 3 ((2 : ℤ_[2]) ^ k) = 0 := h2pow3_0 k (by omega)
                rw [h0, zero_mul, zero_add]; exact Or.inl rfl
            rw [hq1_val, hqp, hqq, hup_mod] at hu_prod
            have hv_odd : (v % 2 != 0) = true := by simp; omega
            unfold q2Cond2
            rw [hq1_val, hqp, hup_mod, hv_odd]
            refine ⟨by simp, ?_⟩
            rcases huq_q5q with h1 | h5
            · rw [h1] at hu_prod
              have hux_eq : PadicInt.toZModPow 3 ux = -((p : ZMod 8) * (q : ZMod 8)) := by
                have h : ∀ t a b : ZMod 8, IsUnit a → IsUnit b → t * (-a) * b = 1 → t = -(a * b) := by decide
                exact h _ _ _ hp_u8 hq_u8 hu_prod
              exact ⟨false, false, by simp, by simp [hux_eq]⟩
            · rw [h5] at hu_prod
              have hux_eq : PadicInt.toZModPow 3 ux = -((p : ZMod 8) * (q : ZMod 8)) * 5 := by
                have h : ∀ t a b : ZMod 8, IsUnit a → IsUnit b → t * (-a) * (b * 5) = 1 → t = -(a * b) * 5 := by decide
                exact h _ _ _ hp_u8 hq_u8 hu_prod
              exact ⟨false, true, by simp, by simp [hux_eq]⟩

/-! ## 4. Ponte direta global-para-local para os 5 predicados de `TabelaSel2Engrossada.Sel` -/

/-- Estrutura idêntica a `EngrossamentoTresPrimos.Elem` (expoentes mod 2 em `⟨-1, 2, p, q, r⟩`). -/
structure Elem where
  m1 : Bool
  d2 : Bool
  dp : Bool
  dq : Bool
  dr : Bool
deriving DecidableEq

def pot {M : Type} [One M] (a : M) : Bool → M
  | true => a
  | false => 1

def valInt (p q r : ℕ) (e : Elem) : ℤ :=
  pot (-1 : ℤ) e.m1 * pot (2 : ℤ) e.d2 * pot (p : ℤ) e.dp * pot (q : ℤ) e.dq * pot (r : ℤ) e.dr

def foraP (q r : ℕ) (e : Elem) : ℤ :=
  pot (-1 : ℤ) e.m1 * pot (2 : ℤ) e.d2 * pot (q : ℤ) e.dq * pot (r : ℤ) e.dr

def foraQ (p r : ℕ) (e : Elem) : ℤ :=
  pot (-1 : ℤ) e.m1 * pot (2 : ℤ) e.d2 * pot (p : ℤ) e.dp * pot (r : ℤ) e.dr

def foraR (p q : ℕ) (e : Elem) : ℤ :=
  pot (-1 : ℤ) e.m1 * pot (2 : ℤ) e.d2 * pot (p : ℤ) e.dp * pot (q : ℤ) e.dq

def u8 (p q r : ℕ) (e : Elem) : ZMod 8 :=
  pot (-1 : ZMod 8) e.m1 * pot (p : ZMod 8) e.dp * pot (q : ZMod 8) e.dq * pot (r : ZMod 8) e.dr

/-- As 5 condições exatas de `TabelaSel2Engrossada.Sel p q r`. -/
def condInf (e1 e2 : Elem) : Prop := e1.m1 = e2.m1
def condP (p q r : ℕ) [Fact p.Prime] (e1 e2 : Elem) : Prop :=
  e1.dp = e2.dp ∧ legendreSym p (foraP q r e1 * foraP q r e2) = pot (legendreSym p (2 * (q : ℤ))) e1.dp
def condQ (p q r : ℕ) [Fact q.Prime] (e1 e2 : Elem) : Prop :=
  e2.dq = false ∧ legendreSym q (foraQ p r e2) = pot (legendreSym q (-(p : ℤ))) e1.dq
def condR (p q r : ℕ) [Fact r.Prime] (e1 e2 : Elem) : Prop :=
  e1.dr = false ∧ legendreSym r (foraR p q e1) = pot (legendreSym r (p : ℤ)) e2.dr
def cond2 (p q r : ℕ) (e1 e2 : Elem) : Prop :=
  e2.d2 = false ∧ ∃ β γ : Bool,
    u8 p q r e2 = pot (-(p : ZMod 8)) e1.d2 * pot ((p : ZMod 8) * (r : ZMod 8)) β ∧
    u8 p q r e1 = pot (-((p : ZMod 8) * (q : ZMod 8))) e1.d2 * pot (p : ZMod 8) β * pot (5 : ZMod 8) γ

private lemma pot_ne_zero {a : ℤ} (ha : a ≠ 0) (b : Bool) : pot a b ≠ 0 := by
  cases b <;> simp [pot, ha]

private lemma pot_not_dvd {ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ} (h : ¬ (ℓ : ℤ) ∣ a) (b : Bool) :
    ¬ (ℓ : ℤ) ∣ pot a b := by
  have hℓ : ℓ.Prime := Fact.out
  cases b
  · simp only [pot]; intro hd
    have hle : ℓ ≤ 1 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)
    exact absurd hle (by have := hℓ.two_le; omega)
  · exact h

private lemma not_dvd_mul_of_prime {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℤ}
    (ha : ¬ (ℓ : ℤ) ∣ a) (hb : ¬ (ℓ : ℤ) ∣ b) : ¬ (ℓ : ℤ) ∣ (a * b) := by
  have hℓ : ℓ.Prime := Fact.out
  intro hd
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)).dvd_or_dvd hd with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma odd_primes_coprime_triple {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (_hp2 : p ≠ 2) (_hq2 : q ≠ 2) (hr : r = p + 2 * q) :
    ¬ p ∣ q ∧ ¬ p ∣ r ∧ ¬ q ∣ p ∧ ¬ q ∣ r ∧ ¬ r ∣ p ∧ ¬ r ∣ q ∧ r ≠ 2 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hrp : r.Prime := Fact.out
  have hpq_ne : p ≠ q := by
    intro h; subst h
    have hr3 : r = 3 * p := by omega
    have h3d : 3 ∣ r := ⟨p, hr3⟩
    have h3 : r = 3 := (hrp.eq_one_or_self_of_dvd 3 h3d).resolve_left (by norm_num) |>.symm
    have hp1 : p = 1 := by omega
    exact hp.ne_one hp1
  have hpq : ¬ p ∣ q := fun h => hpq_ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqp : ¬ q ∣ p := fun h => hpq_ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hpr_ne : p ≠ r := by have := hq.pos; omega
  have hqr_ne : q ≠ r := by have := hp.pos; omega
  have hpr : ¬ p ∣ r := fun h => hpr_ne ((Nat.prime_dvd_prime_iff_eq hp hrp).mp h)
  have hqr : ¬ q ∣ r := fun h => hqr_ne ((Nat.prime_dvd_prime_iff_eq hq hrp).mp h)
  have hrp_nd : ¬ r ∣ p := fun h => hpr_ne.symm ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h)
  have hrq_nd : ¬ r ∣ q := fun h => hqr_ne.symm ((Nat.prime_dvd_prime_iff_eq hrp hq).mp h)
  have hr2 : r ≠ 2 := by have := hp.two_le; have := hq.two_le; omega
  exact ⟨hpq, hpr, hqp, hqr, hrp_nd, hrq_nd, hr2⟩

/-- **Teorema global-para-local completo (`engrossada_global_point_in_Sel`):**
    Seja `(p, q, r = p + 2q)` qualquer trio de primos ímpares, e seja `(x, y) ∈ ℚ²` um ponto afim
    racional em `E^(p,q) : y² = x(x − p)(x + 2q)` (`x ∉ {0, p, -2q}`).
    Se `(e₁, e₂) : Elem × Elem` representam as classes de quadrado racionais de `(x, x − p)` em
    `⟨−1, 2, p, q, r⟩ / □`, isto é, existem `t₁, t₂ ∈ ℚˣ` com `x = valInt(e₁)·t₁²` e
    `x − p = valInt(e₂)·t₂²`, então `(e₁, e₂)` satisfaz TODAS as cinco condições locais de
    `TabelaSel2Engrossada.Sel p q r`:
      `condInf e1 e2 ∧ condP p q r e1 e2 ∧ condQ p q r e1 e2 ∧ condR p q r e1 e2 ∧ cond2 p q r e1 e2`. -/
theorem engrossada_global_point_in_Sel {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q)
    {x y : ℚ} (hcurve : y ^ 2 = x * (x - p) * (x + 2 * q))
    (hx0 : x ≠ 0) (hxp : x ≠ p) (hxq : x ≠ -(2 * (q : ℚ)))
    {e1 e2 : Elem} {t1 t2 : ℚ} (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0)
    (hrep1 : x = (valInt p q r e1 : ℚ) * t1 ^ 2)
    (hrep2 : x - p = (valInt p q r e2 : ℚ) * t2 ^ 2) :
    condInf e1 e2 ∧ condP p q r e1 e2 ∧ condQ p q r e1 e2 ∧
    condR p q r e1 e2 ∧ cond2 p q r e1 e2 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hrp : r.Prime := Fact.out
  obtain ⟨hpq, hpr, hqp, hqr, hrp_nd, hrq_nd, hr2⟩ := odd_primes_coprime_triple hp2 hq2 hr
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hr_pos : (0 : ℤ) < r := by exact_mod_cast hrp.pos
  -- 1. Lugar real: condInf
  have hInf : condInf e1 e2 := by
    have hcurveR : (y : ℝ) ^ 2 = (x : ℝ) * ((x : ℝ) - (p : ℝ)) * ((x : ℝ) + 2 * (q : ℝ)) := by
      exact_mod_cast hcurve
    have hpos : 0 < (x : ℝ) * ((x : ℝ) - (p : ℝ)) :=
      engrossada_real_same_sign (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos) hcurveR
        (by exact_mod_cast hx0) (by exact_mod_cast hxp) (by exact_mod_cast hxq)
    have hrep1R : (x : ℝ) = (valInt p q r e1 : ℝ) * (t1 : ℝ) ^ 2 := by exact_mod_cast hrep1
    have hrep2R : (x : ℝ) - (p : ℝ) = (valInt p q r e2 : ℝ) * (t2 : ℝ) ^ 2 := by exact_mod_cast hrep2
    rw [hrep2R, hrep1R] at hpos
    have ht12_pos : 0 < (t1 : ℝ) ^ 2 * (t2 : ℝ) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (by exact_mod_cast ht1)) (sq_pos_of_ne_zero (by exact_mod_cast ht2))
    have hv_pos : 0 < (valInt p q r e1 : ℝ) * (valInt p q r e2 : ℝ) := by
      have hfactor : (valInt p q r e1 : ℝ) * (t1 : ℝ) ^ 2 * ((valInt p q r e2 : ℝ) * (t2 : ℝ) ^ 2) =
          ((valInt p q r e1 : ℝ) * (valInt p q r e2 : ℝ)) * ((t1 : ℝ) ^ 2 * (t2 : ℝ) ^ 2) := by ring
      rw [hfactor] at hpos
      exact pos_of_mul_pos_left hpos (le_of_lt ht12_pos)
    have hpart_pos : ∀ e : Elem, (0 : ℝ) < ((pot (2 : ℤ) e.d2 * pot (p : ℤ) e.dp *
        pot (q : ℤ) e.dq * pot (r : ℤ) e.dr : ℤ) : ℝ) := by
      intro e
      have h2 : (0 : ℝ) < ((pot (2 : ℤ) e.d2 : ℤ) : ℝ) := by cases e.d2 <;> norm_num [pot]
      have h3 : (0 : ℝ) < ((pot (p : ℤ) e.dp : ℤ) : ℝ) := by cases e.dp <;> simp [pot]; exact_mod_cast hp.pos
      have h4 : (0 : ℝ) < ((pot (q : ℤ) e.dq : ℤ) : ℝ) := by cases e.dq <;> simp [pot]; exact_mod_cast hq.pos
      have h5 : (0 : ℝ) < ((pot (r : ℤ) e.dr : ℤ) : ℝ) := by cases e.dr <;> simp [pot]; exact_mod_cast hrp.pos
      push_cast; exact mul_pos (mul_pos (mul_pos h2 h3) h4) h5
    have hv_eq : ∀ e : Elem, (valInt p q r e : ℝ) = ((pot (-1 : ℤ) e.m1 : ℤ) : ℝ) *
        ((pot (2 : ℤ) e.d2 * pot (p : ℤ) e.dp * pot (q : ℤ) e.dq * pot (r : ℤ) e.dr : ℤ) : ℝ) := by
      intro e; unfold valInt; push_cast; ring
    rw [hv_eq e1, hv_eq e2] at hv_pos
    have hprod_pos : 0 < ((pot (2 : ℤ) e1.d2 * pot (p : ℤ) e1.dp * pot (q : ℤ) e1.dq * pot (r : ℤ) e1.dr : ℤ) : ℝ) *
        ((pot (2 : ℤ) e2.d2 * pot (p : ℤ) e2.dp * pot (q : ℤ) e2.dq * pot (r : ℤ) e2.dr : ℤ) : ℝ) :=
      mul_pos (hpart_pos e1) (hpart_pos e2)
    have hsign_pos : 0 < ((pot (-1 : ℤ) e1.m1 : ℤ) : ℝ) * ((pot (-1 : ℤ) e2.m1 : ℤ) : ℝ) := by
      have hf : ((pot (-1 : ℤ) e1.m1 : ℤ) : ℝ) *
          ((pot (2 : ℤ) e1.d2 * pot (p : ℤ) e1.dp * pot (q : ℤ) e1.dq * pot (r : ℤ) e1.dr : ℤ) : ℝ) *
          (((pot (-1 : ℤ) e2.m1 : ℤ) : ℝ) *
          ((pot (2 : ℤ) e2.d2 * pot (p : ℤ) e2.dp * pot (q : ℤ) e2.dq * pot (r : ℤ) e2.dr : ℤ) : ℝ)) =
          (((pot (-1 : ℤ) e1.m1 : ℤ) : ℝ) * ((pot (-1 : ℤ) e2.m1 : ℤ) : ℝ)) *
          (((pot (2 : ℤ) e1.d2 * pot (p : ℤ) e1.dp * pot (q : ℤ) e1.dq * pot (r : ℤ) e1.dr : ℤ) : ℝ) *
           ((pot (2 : ℤ) e2.d2 * pot (p : ℤ) e2.dp * pot (q : ℤ) e2.dq * pot (r : ℤ) e2.dr : ℤ) : ℝ)) := by ring
      rw [hf] at hv_pos
      exact pos_of_mul_pos_left hv_pos (le_of_lt hprod_pos)
    unfold condInf
    by_contra hne
    cases h1 : e1.m1 <;> cases h2 : e2.m1 <;> rw [h1, h2] at hsign_pos hne
    · exact hne rfl
    · norm_num [pot] at hsign_pos
    · norm_num [pot] at hsign_pos
    · exact hne rfl
  -- Helper para valoração p-ádica de `valInt` num primo ímpar `ℓ ∈ {p, q, r}`
  have valInt_split_P : ∀ e : Elem, valInt p q r e = pot (p : ℤ) e.dp * foraP q r e := fun e => by
    unfold valInt foraP; ring
  have valInt_split_Q : ∀ e : Elem, valInt p q r e = pot (q : ℤ) e.dq * foraQ p r e := fun e => by
    unfold valInt foraQ; ring
  have valInt_split_R : ∀ e : Elem, valInt p q r e = pot (r : ℤ) e.dr * foraR p q e := fun e => by
    unfold valInt foraR; ring
  -- 2. Lugar p: condP
  have hP : condP p q r e1 e2 := by
    have hcurveP : (y : ℚ_[p]) ^ 2 = (x : ℚ_[p]) * ((x : ℚ_[p]) - (p : ℚ_[p])) *
        ((x : ℚ_[p]) + 2 * (q : ℚ_[p])) := by exact_mod_cast hcurve
    have hx0P : (x : ℚ_[p]) ≠ 0 := by exact_mod_cast hx0
    have hxpP : (x : ℚ_[p]) ≠ (p : ℚ_[p]) := by exact_mod_cast hxp
    have hxqP : (x : ℚ_[p]) + 2 * (q : ℚ_[p]) ≠ 0 := by
      intro h; apply hxq; exact_mod_cast eq_neg_of_add_eq_zero_left h
    have hsound := engrossada_padic_P_sound hp2 hpq hcurveP hx0P hxpP hxqP
    have hforaP_nd : ∀ e : Elem, ¬ (p : ℤ) ∣ foraP q r e := fun e => by
      unfold foraP
      refine not_dvd_mul_of_prime (not_dvd_mul_of_prime (not_dvd_mul_of_prime ?_ ?_) ?_) ?_
      · exact pot_not_dvd (by intro hd; have := Int.natAbs_dvd_natAbs.mpr hd; simp at this; exact hp.ne_one this) _
      · exact pot_not_dvd (fun hd => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)) hp.two_le)) _
      · exact pot_not_dvd (fun hd => hpq (Int.natCast_dvd_natCast.mp hd)) _
      · exact pot_not_dvd (fun hd => hpr (Int.natCast_dvd_natCast.mp hd)) _
    have hv_e : ∀ e : Elem, ((valInt p q r e : ℤ) : ℚ_[p]).valuation = if e.dp then 1 else 0 := by
      intro e
      rw [valInt_split_P e, Int.cast_mul]
      obtain ⟨hv_f, hf0⟩ := padic_val_int_eq_zero_of_not_dvd (p := p) (hforaP_nd e)
      cases e.dp <;> simp [pot, hv_f, Padic.valuation_mul,
        Nat.cast_ne_zero.mpr hp.ne_zero, hf0]
    have ht1P : (t1 : ℚ_[p]) ≠ 0 := by exact_mod_cast ht1
    have ht2P : (t2 : ℚ_[p]) ≠ 0 := by exact_mod_cast ht2
    have hv_x : (x : ℚ_[p]).valuation = ((valInt p q r e1 : ℤ) : ℚ_[p]).valuation + 2 * (t1 : ℚ_[p]).valuation := by
      have h1 : (x : ℚ_[p]) = ((valInt p q r e1 : ℤ) : ℚ_[p]) * ((t1 : ℚ_[p]) * (t1 : ℚ_[p])) := by
        rw [← sq]; exact_mod_cast hrep1
      have hne1 : ((valInt p q r e1 : ℤ) : ℚ_[p]) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact hx0P h1
      rw [h1, Padic.valuation_mul hne1 (mul_ne_zero ht1P ht1P), Padic.valuation_mul ht1P ht1P]; omega
    have hv_xp : ((x : ℚ_[p]) - (p : ℚ_[p])).valuation =
        ((valInt p q r e2 : ℤ) : ℚ_[p]).valuation + 2 * (t2 : ℚ_[p]).valuation := by
      have h1 : (x : ℚ_[p]) - (p : ℚ_[p]) = ((valInt p q r e2 : ℤ) : ℚ_[p]) * ((t2 : ℚ_[p]) * (t2 : ℚ_[p])) := by
        rw [← sq]; exact_mod_cast hrep2
      have hne2 : ((valInt p q r e2 : ℤ) : ℚ_[p]) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact sub_ne_zero.mpr hxpP h1
      rw [h1, Padic.valuation_mul hne2 (mul_ne_zero ht2P ht2P), Padic.valuation_mul ht2P ht2P]; omega
    have hpar1 : Even (x : ℚ_[p]).valuation ↔ e1.dp = false := by
      rw [hv_x, hv_e e1]
      cases e1.dp
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨fun _ => trivial, fun _ => ⟨(t1 : ℚ_[p]).valuation, by omega⟩⟩
      · simp only [↓reduceIte, Bool.true_eq_false]
        exact ⟨fun ⟨k, hk⟩ => by omega, fun h => absurd h (by decide)⟩
    have hpar2 : Even ((x : ℚ_[p]) - (p : ℚ_[p])).valuation ↔ e2.dp = false := by
      rw [hv_xp, hv_e e2]
      cases e2.dp
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨fun _ => trivial, fun _ => ⟨(t2 : ℚ_[p]).valuation, by omega⟩⟩
      · simp only [↓reduceIte, Bool.true_eq_false]
        exact ⟨fun ⟨k, hk⟩ => by omega, fun h => absurd h (by decide)⟩
    have hprod_nd : ¬ (p : ℤ) ∣ (foraP q r e1 * foraP q r e2) :=
      not_dvd_mul_of_prime (hforaP_nd e1) (hforaP_nd e2)
    have h2q_nd : ¬ (p : ℤ) ∣ (2 * (q : ℤ)) :=
      not_dvd_mul_of_prime
        (fun hd => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)) hp.two_le))
        (fun hd => hpq (Int.natCast_dvd_natCast.mp hd))
    unfold condP
    rcases hsound with ⟨he1, he2, hsq⟩ | ⟨ho1, ho2, hsq⟩
    · have hd1 : e1.dp = false := hpar1.mp he1
      have hd2 : e2.dp = false := hpar2.mp he2
      refine ⟨by rw [hd1, hd2], ?_⟩
      rw [hd1]; simp only [pot]
      have hxxp : (x : ℚ_[p]) * ((x : ℚ_[p]) - (p : ℚ_[p])) =
          ((t1 : ℚ_[p]) * (t2 : ℚ_[p])) * ((t1 : ℚ_[p]) * (t2 : ℚ_[p])) *
            ((foraP q r e1 * foraP q r e2 : ℤ) : ℚ_[p]) := by
        have h1 : (x : ℚ_[p]) = ((foraP q r e1 : ℤ) : ℚ_[p]) * (t1 : ℚ_[p]) ^ 2 := by
          have := valInt_split_P e1; rw [hd1] at this; simp [pot] at this
          rw [← this]; exact_mod_cast hrep1
        have h2 : (x : ℚ_[p]) - (p : ℚ_[p]) = ((foraP q r e2 : ℤ) : ℚ_[p]) * (t2 : ℚ_[p]) ^ 2 := by
          have := valInt_split_P e2; rw [hd2] at this; simp [pot] at this
          rw [← this]; exact_mod_cast hrep2
        rw [h2, h1]; push_cast; ring
      rw [hxxp] at hsq
      have hsq_f : IsSquare ((foraP q r e1 * foraP q r e2 : ℤ) : ℚ_[p]) :=
        isSquare_of_mul_right (mul_ne_zero (mul_ne_zero ht1P ht2P) (mul_ne_zero ht1P ht2P))
          ⟨(t1 : ℚ_[p]) * (t2 : ℚ_[p]), rfl⟩ hsq
      exact (padic_intCast_isSquare_iff_legendre hp2 hprod_nd).mp hsq_f
    · have hd1 : e1.dp = true := by cases h : e1.dp <;> [exact absurd (hpar1.mpr h) ho1; rfl]
      have hd2 : e2.dp = true := by cases h : e2.dp <;> [exact absurd (hpar2.mpr h) ho2; rfl]
      refine ⟨by rw [hd1, hd2], ?_⟩
      rw [hd1]; simp only [pot]
      have hxxp : (2 * (q : ℚ_[p])) * ((x : ℚ_[p]) * ((x : ℚ_[p]) - (p : ℚ_[p]))) =
          ((p : ℚ_[p]) * (t1 : ℚ_[p]) * (t2 : ℚ_[p])) * ((p : ℚ_[p]) * (t1 : ℚ_[p]) * (t2 : ℚ_[p])) *
            (((2 * (q : ℤ)) * (foraP q r e1 * foraP q r e2) : ℤ) : ℚ_[p]) := by
        have h1 : (x : ℚ_[p]) = (p : ℚ_[p]) * ((foraP q r e1 : ℤ) : ℚ_[p]) * (t1 : ℚ_[p]) ^ 2 := by
          have := valInt_split_P e1; rw [hd1] at this; simp [pot] at this
          have h1' : (x : ℚ_[p]) = ((valInt p q r e1 : ℤ) : ℚ_[p]) * (t1 : ℚ_[p]) ^ 2 := by exact_mod_cast hrep1
          rw [h1', this]; push_cast; ring
        have h2 : (x : ℚ_[p]) - (p : ℚ_[p]) = (p : ℚ_[p]) * ((foraP q r e2 : ℤ) : ℚ_[p]) * (t2 : ℚ_[p]) ^ 2 := by
          have := valInt_split_P e2; rw [hd2] at this; simp [pot] at this
          have h2' : (x : ℚ_[p]) - (p : ℚ_[p]) = ((valInt p q r e2 : ℤ) : ℚ_[p]) * (t2 : ℚ_[p]) ^ 2 := by exact_mod_cast hrep2
          rw [h2', this]; push_cast; ring
        rw [h2, h1]; push_cast; ring
      rw [hxxp] at hsq
      have hfac0 : (p : ℚ_[p]) * (t1 : ℚ_[p]) * (t2 : ℚ_[p]) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) ht1P) ht2P
      have hsq_f : IsSquare (((2 * (q : ℤ)) * (foraP q r e1 * foraP q r e2) : ℤ) : ℚ_[p]) :=
        isSquare_of_mul_right (mul_ne_zero hfac0 hfac0) ⟨_, rfl⟩ hsq
      have hleg1 : legendreSym p ((2 * (q : ℤ)) * (foraP q r e1 * foraP q r e2)) = 1 :=
        (padic_intCast_isSquare_iff_legendre hp2 (not_dvd_mul_of_prime h2q_nd hprod_nd)).mp hsq_f
      rw [legendreSym.mul] at hleg1
      have hleg_sq : legendreSym p (2 * (q : ℤ)) * legendreSym p (2 * (q : ℤ)) = 1 := by
        rcases legendreSym.eq_one_or_neg_one (p := p) (a := 2 * (q : ℤ)) (by
          intro h0; exact h2q_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (q : ℤ)) p).mp h0)) with h | h <;>
          rw [h] <;> ring
      linear_combination legendreSym p (2 * (q : ℤ)) * hleg1 -
        legendreSym p (foraP q r e1 * foraP q r e2) * hleg_sq
  -- 3. Lugar q: condQ
  have hQ : condQ p q r e1 e2 := by
    have hcurveQ : (y : ℚ_[q]) ^ 2 = (x : ℚ_[q]) * ((x : ℚ_[q]) - (p : ℚ_[q])) *
        ((x : ℚ_[q]) + 2 * (q : ℚ_[q])) := by exact_mod_cast hcurve
    have hx0Q : (x : ℚ_[q]) ≠ 0 := by exact_mod_cast hx0
    have hxpQ : (x : ℚ_[q]) ≠ (p : ℚ_[q]) := by exact_mod_cast hxp
    have hxqQ : (x : ℚ_[q]) + 2 * (q : ℚ_[q]) ≠ 0 := by
      intro h; apply hxq; exact_mod_cast eq_neg_of_add_eq_zero_left h
    obtain ⟨he2_val, hsound⟩ := engrossada_padic_Q_sound hq2 hqp hcurveQ hx0Q hxpQ hxqQ
    have hforaQ_nd : ∀ e : Elem, ¬ (q : ℤ) ∣ foraQ p r e := fun e => by
      unfold foraQ
      refine not_dvd_mul_of_prime (not_dvd_mul_of_prime (not_dvd_mul_of_prime ?_ ?_) ?_) ?_
      · exact pot_not_dvd (by intro hd; have := Int.natAbs_dvd_natAbs.mpr hd; simp at this; exact hq.ne_one this) _
      · exact pot_not_dvd (fun hd => hq2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)) hq.two_le)) _
      · exact pot_not_dvd (fun hd => hqp (Int.natCast_dvd_natCast.mp hd)) _
      · exact pot_not_dvd (fun hd => hqr (Int.natCast_dvd_natCast.mp hd)) _
    have hv_e : ∀ e : Elem, ((valInt p q r e : ℤ) : ℚ_[q]).valuation = if e.dq then 1 else 0 := by
      intro e
      rw [valInt_split_Q e, Int.cast_mul]
      obtain ⟨hv_f, hf0⟩ := padic_val_int_eq_zero_of_not_dvd (p := q) (hforaQ_nd e)
      cases e.dq <;> simp [pot, hv_f, Padic.valuation_mul,
        Nat.cast_ne_zero.mpr hq.ne_zero, hf0]
    have ht1Q : (t1 : ℚ_[q]) ≠ 0 := by exact_mod_cast ht1
    have ht2Q : (t2 : ℚ_[q]) ≠ 0 := by exact_mod_cast ht2
    have hv_x : (x : ℚ_[q]).valuation = ((valInt p q r e1 : ℤ) : ℚ_[q]).valuation + 2 * (t1 : ℚ_[q]).valuation := by
      have h1 : (x : ℚ_[q]) = ((valInt p q r e1 : ℤ) : ℚ_[q]) * ((t1 : ℚ_[q]) * (t1 : ℚ_[q])) := by
        rw [← sq]; exact_mod_cast hrep1
      have hne1 : ((valInt p q r e1 : ℤ) : ℚ_[q]) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact hx0Q h1
      rw [h1, Padic.valuation_mul hne1 (mul_ne_zero ht1Q ht1Q), Padic.valuation_mul ht1Q ht1Q]; omega
    have hv_xp : ((x : ℚ_[q]) - (p : ℚ_[q])).valuation =
        ((valInt p q r e2 : ℤ) : ℚ_[q]).valuation + 2 * (t2 : ℚ_[q]).valuation := by
      have h1 : (x : ℚ_[q]) - (p : ℚ_[q]) = ((valInt p q r e2 : ℤ) : ℚ_[q]) * ((t2 : ℚ_[q]) * (t2 : ℚ_[q])) := by
        rw [← sq]; exact_mod_cast hrep2
      have hne2 : ((valInt p q r e2 : ℤ) : ℚ_[q]) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact sub_ne_zero.mpr hxpQ h1
      rw [h1, Padic.valuation_mul hne2 (mul_ne_zero ht2Q ht2Q), Padic.valuation_mul ht2Q ht2Q]; omega
    have hpar1 : Even (x : ℚ_[q]).valuation ↔ e1.dq = false := by
      rw [hv_x, hv_e e1]
      cases e1.dq
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨fun _ => trivial, fun _ => ⟨(t1 : ℚ_[q]).valuation, by omega⟩⟩
      · simp only [↓reduceIte, Bool.true_eq_false]
        exact ⟨fun ⟨k, hk⟩ => by omega, fun h => absurd h (by decide)⟩
    have hd2 : e2.dq = false := by
      rw [hv_xp, hv_e e2] at he2_val
      cases h : e2.dq
      · rfl
      · rw [h] at he2_val; rcases he2_val with ⟨k, hk⟩; simp at hk; omega
    have hxp_eqQ : (x : ℚ_[q]) - (p : ℚ_[q]) = ((foraQ p r e2 : ℤ) : ℚ_[q]) * ((t2 : ℚ_[q]) * (t2 : ℚ_[q])) := by
      have := valInt_split_Q e2; rw [hd2] at this; simp [pot] at this
      have h2' : (x : ℚ_[q]) - (p : ℚ_[q]) = ((valInt p q r e2 : ℤ) : ℚ_[q]) * (t2 : ℚ_[q]) ^ 2 := by exact_mod_cast hrep2
      rw [h2', this, sq]
    have hmp_nd : ¬ (q : ℤ) ∣ (-(p : ℤ)) := fun hd => hqp (Int.natCast_dvd_natCast.mp (dvd_neg.mp hd))
    unfold condQ
    refine ⟨hd2, ?_⟩
    rcases hsound with ⟨he1, hsq⟩ | ⟨ho1, hsq⟩
    · have hd1 : e1.dq = false := hpar1.mp he1
      rw [hd1]; simp only [pot]
      rw [hxp_eqQ, mul_comm] at hsq
      have hsq_f : IsSquare ((foraQ p r e2 : ℤ) : ℚ_[q]) :=
        isSquare_of_mul_right (mul_ne_zero ht2Q ht2Q) ⟨(t2 : ℚ_[q]), rfl⟩ hsq
      exact (padic_intCast_isSquare_iff_legendre hq2 (hforaQ_nd e2)).mp hsq_f
    · have hd1 : e1.dq = true := by cases h : e1.dq <;> [exact absurd (hpar1.mpr h) ho1; rfl]
      rw [hd1]; simp only [pot]
      have hsq' : IsSquare (((t2 : ℚ_[q]) * (t2 : ℚ_[q])) * (((-(p : ℤ)) * foraQ p r e2 : ℤ) : ℚ_[q])) := by
        have heq : -(p : ℚ_[q]) * ((x : ℚ_[q]) - (p : ℚ_[q])) =
            ((t2 : ℚ_[q]) * (t2 : ℚ_[q])) * (((-(p : ℤ)) * foraQ p r e2 : ℤ) : ℚ_[q]) := by
          rw [hxp_eqQ]; push_cast; ring
        rwa [← heq]
      have hsq_f : IsSquare (((-(p : ℤ)) * foraQ p r e2 : ℤ) : ℚ_[q]) :=
        isSquare_of_mul_right (mul_ne_zero ht2Q ht2Q) ⟨(t2 : ℚ_[q]), rfl⟩ hsq'
      have hleg1 : legendreSym q ((-(p : ℤ)) * foraQ p r e2) = 1 :=
        (padic_intCast_isSquare_iff_legendre hq2 (not_dvd_mul_of_prime hmp_nd (hforaQ_nd e2))).mp hsq_f
      rw [legendreSym.mul] at hleg1
      have hleg_sq : legendreSym q (-(p : ℤ)) * legendreSym q (-(p : ℤ)) = 1 := by
        rcases legendreSym.eq_one_or_neg_one (p := q) (a := -(p : ℤ)) (by
          intro h0; exact hmp_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(p : ℤ)) q).mp h0)) with h | h <;>
          rw [h] <;> ring
      linear_combination legendreSym q (-(p : ℤ)) * hleg1 - legendreSym q (foraQ p r e2) * hleg_sq
  -- 4. Lugar r: condR
  have hR : condR p q r e1 e2 := by
    have hcurveR : (y : ℚ_[r]) ^ 2 = (x : ℚ_[r]) * ((x : ℚ_[r]) - (p : ℚ_[r])) *
        ((x : ℚ_[r]) + 2 * (q : ℚ_[r])) := by exact_mod_cast hcurve
    have hx0R : (x : ℚ_[r]) ≠ 0 := by exact_mod_cast hx0
    have hxpR : (x : ℚ_[r]) ≠ (p : ℚ_[r]) := by exact_mod_cast hxp
    have hxqR : (x : ℚ_[r]) + 2 * (q : ℚ_[r]) ≠ 0 := by
      intro h; apply hxq; exact_mod_cast eq_neg_of_add_eq_zero_left h
    obtain ⟨he1_val, hsound⟩ := engrossada_padic_R_sound hr2 hr hrp_nd hcurveR hx0R hxpR hxqR
    have hforaR_nd : ∀ e : Elem, ¬ (r : ℤ) ∣ foraR p q e := fun e => by
      unfold foraR
      refine not_dvd_mul_of_prime (not_dvd_mul_of_prime (not_dvd_mul_of_prime ?_ ?_) ?_) ?_
      · exact pot_not_dvd (by intro hd; have := Int.natAbs_dvd_natAbs.mpr hd; simp at this; exact hrp.ne_one this) _
      · exact pot_not_dvd (fun hd => hr2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)) hrp.two_le)) _
      · exact pot_not_dvd (fun hd => hrp_nd (Int.natCast_dvd_natCast.mp hd)) _
      · exact pot_not_dvd (fun hd => hrq_nd (Int.natCast_dvd_natCast.mp hd)) _
    have hv_e : ∀ e : Elem, ((valInt p q r e : ℤ) : ℚ_[r]).valuation = if e.dr then 1 else 0 := by
      intro e
      rw [valInt_split_R e, Int.cast_mul]
      obtain ⟨hv_f, hf0⟩ := padic_val_int_eq_zero_of_not_dvd (p := r) (hforaR_nd e)
      cases e.dr <;> simp [pot, hv_f, Padic.valuation_mul,
        Nat.cast_ne_zero.mpr hrp.ne_zero, hf0]
    have ht1R : (t1 : ℚ_[r]) ≠ 0 := by exact_mod_cast ht1
    have ht2R : (t2 : ℚ_[r]) ≠ 0 := by exact_mod_cast ht2
    have hv_x : (x : ℚ_[r]).valuation = ((valInt p q r e1 : ℤ) : ℚ_[r]).valuation + 2 * (t1 : ℚ_[r]).valuation := by
      have h1 : (x : ℚ_[r]) = ((valInt p q r e1 : ℤ) : ℚ_[r]) * ((t1 : ℚ_[r]) * (t1 : ℚ_[r])) := by
        rw [← sq]; exact_mod_cast hrep1
      have hne1 : ((valInt p q r e1 : ℤ) : ℚ_[r]) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact hx0R h1
      rw [h1, Padic.valuation_mul hne1 (mul_ne_zero ht1R ht1R), Padic.valuation_mul ht1R ht1R]; omega
    have hv_xp : ((x : ℚ_[r]) - (p : ℚ_[r])).valuation =
        ((valInt p q r e2 : ℤ) : ℚ_[r]).valuation + 2 * (t2 : ℚ_[r]).valuation := by
      have h1 : (x : ℚ_[r]) - (p : ℚ_[r]) = ((valInt p q r e2 : ℤ) : ℚ_[r]) * ((t2 : ℚ_[r]) * (t2 : ℚ_[r])) := by
        rw [← sq]; exact_mod_cast hrep2
      have hne2 : ((valInt p q r e2 : ℤ) : ℚ_[r]) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact sub_ne_zero.mpr hxpR h1
      rw [h1, Padic.valuation_mul hne2 (mul_ne_zero ht2R ht2R), Padic.valuation_mul ht2R ht2R]; omega
    have hpar2 : Even ((x : ℚ_[r]) - (p : ℚ_[r])).valuation ↔ e2.dr = false := by
      rw [hv_xp, hv_e e2]
      cases e2.dr
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨fun _ => trivial, fun _ => ⟨(t2 : ℚ_[r]).valuation, by omega⟩⟩
      · simp only [↓reduceIte, Bool.true_eq_false]
        exact ⟨fun ⟨k, hk⟩ => by omega, fun h => absurd h (by decide)⟩
    have hd1 : e1.dr = false := by
      rw [hv_x, hv_e e1] at he1_val
      cases h : e1.dr
      · rfl
      · rw [h] at he1_val; rcases he1_val with ⟨k, hk⟩; simp at hk; omega
    have hx_eqR : (x : ℚ_[r]) = ((foraR p q e1 : ℤ) : ℚ_[r]) * ((t1 : ℚ_[r]) * (t1 : ℚ_[r])) := by
      have := valInt_split_R e1; rw [hd1] at this; simp [pot] at this
      have h1' : (x : ℚ_[r]) = ((valInt p q r e1 : ℤ) : ℚ_[r]) * (t1 : ℚ_[r]) ^ 2 := by exact_mod_cast hrep1
      rw [h1', this, sq]
    have hp_nd : ¬ (r : ℤ) ∣ (p : ℤ) := fun hd => hrp_nd (Int.natCast_dvd_natCast.mp hd)
    unfold condR
    refine ⟨hd1, ?_⟩
    rcases hsound with ⟨he2, hsq⟩ | ⟨ho2, hsq⟩
    · have hd2 : e2.dr = false := hpar2.mp he2
      rw [hd2]; simp only [pot]
      rw [hx_eqR, mul_comm] at hsq
      have hsq_f : IsSquare ((foraR p q e1 : ℤ) : ℚ_[r]) :=
        isSquare_of_mul_right (mul_ne_zero ht1R ht1R) ⟨(t1 : ℚ_[r]), rfl⟩ hsq
      exact (padic_intCast_isSquare_iff_legendre hr2 (hforaR_nd e1)).mp hsq_f
    · have hd2 : e2.dr = true := by cases h : e2.dr <;> [exact absurd (hpar2.mpr h) ho2; rfl]
      rw [hd2]; simp only [pot]
      have hsq' : IsSquare (((t1 : ℚ_[r]) * (t1 : ℚ_[r])) * (((p : ℤ) * foraR p q e1 : ℤ) : ℚ_[r])) := by
        have heq : (p : ℚ_[r]) * (x : ℚ_[r]) =
            ((t1 : ℚ_[r]) * (t1 : ℚ_[r])) * (((p : ℤ) * foraR p q e1 : ℤ) : ℚ_[r]) := by
          rw [hx_eqR]; push_cast; ring
        rwa [← heq]
      have hsq_f : IsSquare (((p : ℤ) * foraR p q e1 : ℤ) : ℚ_[r]) :=
        isSquare_of_mul_right (mul_ne_zero ht1R ht1R) ⟨(t1 : ℚ_[r]), rfl⟩ hsq'
      have hleg1 : legendreSym r ((p : ℤ) * foraR p q e1) = 1 :=
        (padic_intCast_isSquare_iff_legendre hr2 (not_dvd_mul_of_prime hp_nd (hforaR_nd e1))).mp hsq_f
      rw [legendreSym.mul] at hleg1
      have hleg_sq : legendreSym r (p : ℤ) * legendreSym r (p : ℤ) = 1 := by
        rcases legendreSym.eq_one_or_neg_one (p := r) (a := (p : ℤ)) (by
          intro h0; exact hp_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) r).mp h0)) with h | h <;>
          rw [h] <;> ring
      linear_combination legendreSym r (p : ℤ) * hleg1 - legendreSym r (foraR p q e1) * hleg_sq
  -- 5. Lugar 2: cond2
  have h2 : cond2 p q r e1 e2 := by
    have hp_odd : (p : ℤ) % 2 ≠ 0 := by
      have := hp.odd_of_ne_two hp2; rcases this with ⟨k, hk⟩; omega
    have hq_odd : (q : ℤ) % 2 ≠ 0 := by
      have := hq.odd_of_ne_two hq2; rcases this with ⟨k, hk⟩; omega
    have hr_odd : (r : ℤ) % 2 ≠ 0 := by
      have := hrp.odd_of_ne_two hr2; rcases this with ⟨k, hk⟩; omega
    have hcurve2 : (y : ℚ_[2]) ^ 2 = (x : ℚ_[2]) * ((x : ℚ_[2]) - ((p : ℤ) : ℚ_[2])) *
        ((x : ℚ_[2]) + 2 * ((q : ℤ) : ℚ_[2])) := by exact_mod_cast hcurve
    have hx02 : (x : ℚ_[2]) ≠ 0 := by exact_mod_cast hx0
    have hxp02 : (x : ℚ_[2]) - ((p : ℤ) : ℚ_[2]) ≠ 0 := by
      intro h; apply hxp; exact_mod_cast sub_eq_zero.mp h
    have hxq02 : (x : ℚ_[2]) + 2 * ((q : ℤ) : ℚ_[2]) ≠ 0 := by
      intro h; apply hxq; exact_mod_cast eq_neg_of_add_eq_zero_left h
    have hsound2 := engrossada_padic2_sound hp_odd hq_odd hcurve2 hx02 hxp02 hxq02
    -- Calcula q2SqClass de x e x - p a partir de e1, e2 e t1^2, t2^2
    have q2Class_elem_sq : ∀ (z : ℚ_[2]) (hz : z ≠ 0) (e : Elem) (t : ℚ_[2]) (ht : t ≠ 0),
        z = ((valInt p q r e : ℤ) : ℚ_[2]) * t ^ 2 →
        q2SqClass hz = (e.d2, u8 p q r e) := by
      intro z hz e t ht hzeq
      let oddPart : ℤ := pot (-1 : ℤ) e.m1 * pot (p : ℤ) e.dp * pot (q : ℤ) e.dq * pot (r : ℤ) e.dr
      have hodd : oddPart % 2 ≠ 0 := by
        have h1 : ∀ a : ℤ, a % 2 ≠ 0 → ∀ b : Bool, pot a b % 2 ≠ 0 := fun a ha b => by
          cases b
          · norm_num [pot]
          · exact ha
        have hm : ∀ a b : ℤ, a % 2 ≠ 0 → b % 2 ≠ 0 → (a * b) % 2 ≠ 0 := by
          intro a b ha hb
          have ha1 : a % 2 = 1 := by omega
          have hb1 : b % 2 = 1 := by omega
          rw [Int.mul_emod, ha1, hb1]; norm_num
        exact hm _ _ (hm _ _ (hm _ _ (h1 (-1) (by omega) e.m1) (h1 p hp_odd e.dp))
          (h1 q hq_odd e.dq)) (h1 r hr_odd e.dr)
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
      let v2e : ℤ := if e.d2 then 1 else 0
      have hv_split : ((valInt p q r e : ℤ) : ℚ_[2]) = (2 : ℚ_[2]) ^ v2e * (oddPart : ℚ_[2]) := by
        unfold valInt; simp only [oddPart, v2e]
        cases e.d2
        · simp [pot]
        · simp [pot]; ring
      have hz_decomp : z = (2 : ℚ_[2]) ^ (v2e + 2 * vt) *
          (((oddPart : ℤ_[2]) * (ut * ut) : ℤ_[2]) : ℚ_[2]) := by
        have hcoe : (((oddPart : ℤ_[2]) * (ut * ut) : ℤ_[2]) : ℚ_[2]) =
            (oddPart : ℚ_[2]) * ((ut : ℚ_[2]) * (ut : ℚ_[2])) := by simp
        have h2pow : (2 : ℚ_[2]) ^ v2e * ((2 : ℚ_[2]) ^ vt * (2 : ℚ_[2]) ^ vt) =
            (2 : ℚ_[2]) ^ (v2e + 2 * vt) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
          congr 1; omega
        rw [hzeq, hv_split, ht_decomp, hcoe, mul_pow, sq ((2 : ℚ_[2]) ^ vt), sq ((ut : ℚ_[2]))]
        linear_combination ((oddPart : ℚ_[2]) * ((ut : ℚ_[2]) * (ut : ℚ_[2]))) * h2pow
      have htot_unit : IsUnit ((oddPart : ℤ_[2]) * (ut * ut)) := hodd_unit.mul (hut_unit.mul hut_unit)
      rw [q2SqClass_eq_of_decomp hz (v2e + 2 * vt) _ htot_unit hz_decomp]
      apply Prod.ext
      · cases hd : e.d2
        · simp only [v2e, hd, Bool.false_eq_true, ↓reduceIte, zero_add]
          have h0 : (2 * vt) % 2 = 0 := Int.mul_emod_right 2 vt
          change ((2 * vt) % 2 != 0) = false
          rw [h0]; rfl
        · simp only [v2e, hd, ↓reduceIte]
          have h1 : (1 + 2 * vt) % 2 = 1 := by
            rw [Int.add_emod, Int.mul_emod_right]; norm_num
          change ((1 + 2 * vt) % 2 != 0) = true
          rw [h1]; rfl
      · rw [map_mul, map_mul]
        have hut_sq : PadicInt.toZModPow 3 ut * PadicInt.toZModPow 3 ut = 1 := by
          have hall : ∀ s : ZMod 8, IsUnit s → s * s = 1 := by decide
          exact hall _ (hut_unit.map _)
        rw [hut_sq, mul_one]
        have hcast : PadicInt.toZModPow 3 (oddPart : ℤ_[2]) = (oddPart : ZMod 8) := by simp [map_intCast]
        rw [hcast]
        unfold u8
        simp only [oddPart]
        cases e.m1 <;> cases e.dp <;> cases e.dq <;> cases e.dr <;> simp [pot]
    have hq1 := q2Class_elem_sq (x : ℚ_[2]) hx02 e1 (t1 : ℚ_[2]) (by exact_mod_cast ht1) (by exact_mod_cast hrep1)
    have hq2 := q2Class_elem_sq ((x : ℚ_[2]) - ((p : ℤ) : ℚ_[2])) hxp02 e2 (t2 : ℚ_[2])
      (by exact_mod_cast ht2) (by exact_mod_cast hrep2)
    unfold q2Cond2 at hsound2
    rw [hq1, hq2] at hsound2
    obtain ⟨hd2, β, γ, hcu2, hcu1⟩ := hsound2
    dsimp only at hd2 hcu2 hcu1
    have hr8 : (p : ZMod 8) + 2 * (q : ZMod 8) = (r : ZMod 8) := by
      have : ((p + 2 * q : ℕ) : ZMod 8) = (r : ZMod 8) := by rw [hr]
      simpa using this
    have hpz : ((p : ℤ) : ZMod 8) = (p : ZMod 8) := by simp
    have hqz : ((q : ℤ) : ZMod 8) = (q : ZMod 8) := by simp
    rw [hpz, hqz] at hcu2 hcu1
    rw [hr8] at hcu2
    unfold cond2
    refine ⟨hd2, β, γ, ?_, ?_⟩
    · cases hd1 : e1.d2 <;> cases β <;> rw [hd1] at hcu2 <;> simpa [pot] using hcu2
    · cases hd1 : e1.d2 <;> cases β <;> cases γ <;> rw [hd1] at hcu1 <;> simpa [pot] using hcu1
  exact ⟨hInf, hP, hQ, hR, h2⟩

end ImagensLocaisPadicasEngrossada

#print axioms ImagensLocaisPadicasEngrossada.engrossada_real_same_sign
#print axioms ImagensLocaisPadicasEngrossada.engrossada_padic_P_sound
#print axioms ImagensLocaisPadicasEngrossada.engrossada_padic_Q_sound
#print axioms ImagensLocaisPadicasEngrossada.engrossada_padic_R_sound
#print axioms ImagensLocaisPadicasEngrossada.engrossada_padic2_complete
#print axioms ImagensLocaisPadicasEngrossada.engrossada_padic2_sound
#print axioms ImagensLocaisPadicasEngrossada.engrossada_global_point_in_Sel
