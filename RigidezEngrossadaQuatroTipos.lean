/-
# Rigidez Universal de Sel₂ nos Quatro Tipos (PP, PE, EP, EE) da Família Engrossada

Para todo inteiro `n ≡ 5 (mod 8)` e todo primo ímpar `q₀` (`q₀ ∤ n`) com `(n / q₀) = -1`,
sobre a curva de Frey engrossada `E^(n, q₀) : y² = x(x − n)(x + 2q₀)` (`r = n + 2q₀`),
as condições locais p-ádicas exatas (formalizadas em `ImagensLocaisPadicasEngrossada.lean`)
produzem a rigidez completa do Paper 9 uniformemente nas quatro classes `q₀ mod 8 ∈ {1, 3, 5, 7}`:
  * `rigidez_engrossada_PP` : `n = p`, `r = ℓ` primos ⇒ `|Sel₂| = 4`.
  * `rigidez_engrossada_PE` : `n = p` primo, `r = q₁q₂` semiprimo ⇒ `|Sel₂| = 8`.
  * `rigidez_engrossada_EP` : `n = p₁p₂` semiprimo, `r = ℓ` primo ⇒ `|Sel₂| = 8`.
  * `rigidez_engrossada_EE` : `n = p₁p₂`, `r = q₁q₂` semiprimos ⇒ `|Sel₂| = 4 ∨ |Sel₂| = 16`.
  * `identidade_sel2_engrossada` : identidade exata de redução sobre qualquer conjunto finito
    `S` de pares `(n, q₀)` na meia-família `n ≡ 5 (mod 8)`, `(n / q₀) = -1`, `Ω(n), Ω(r) ≤ 2`:
      `∑ |Sel₂| + 8·#PP = 4·#S + 4·#{n primo} + 4·#{r primo} + 12·#EE₁₆`.

Compilação (`mathlib4-master`):
  lake env lean C:/Users/Leo/Desktop/rieman/engrossamento_tres_primos/RigidezEngrossadaQuatroTipos.lean
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace RigidezEngrossadaQuatroTipos

/-! ## 1. Caracteres mod 8 e aritmética de sinais `±1` -/

def chi4 (m : ℕ) : ℤ := if m % 4 = 1 then 1 else -1

def chi8 (m : ℕ) : ℤ := if m % 8 = 1 ∨ m % 8 = 7 then 1 else -1

def pot (a : ℤ) : Bool → ℤ
  | true => a
  | false => 1

def potZ8 (a : ZMod 8) : Bool → ZMod 8
  | true => a
  | false => 1

@[simp] lemma pot_true (a : ℤ) : pot a true = a := rfl
@[simp] lemma pot_false (a : ℤ) : pot a false = 1 := rfl
@[simp] lemma potZ8_true (a : ZMod 8) : potZ8 a true = a := rfl
@[simp] lemma potZ8_false (a : ZMod 8) : potZ8 a false = 1 := rfl

lemma leg_congr {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

lemma leg_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) = chi4 (p % 8) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩; omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  unfold chi4
  have h4 : (p % 8) % 4 = p % 4 := by omega
  rw [h4]
  by_cases h1 : p % 4 = 1
  · simp [h1, hodd]
  · have h3 : p % 4 = 3 := by omega
    simp [h3, hodd]

lemma leg_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 = chi8 (p % 8) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩; omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  unfold chi8
  have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hcases with h | h | h | h <;> simp [h, hodd]

lemma leg_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    legendreSym q p = (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * legendreSym p q := by
  by_cases hpq : p = q
  · subst hpq
    have h0 : legendreSym p (p : ℤ) = 0 :=
      (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
    rw [h0, mul_zero]
  · have h := legendreSym.quadratic_reciprocity hp2 hq2 hpq
    have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1 := by
      have hp : p.Prime := Fact.out
      have hq : q.Prime := Fact.out
      have hpo : p % 2 = 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩; omega
      have hqo : q % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; omega
      by_cases h1 : p % 4 = 3 ∧ q % 4 = 3
      · rw [if_pos h1]
        have hpo2 : (p / 2) % 2 = 1 := by omega
        have hqo2 : (q / 2) % 2 = 1 := by omega
        have hprod : (p / 2 * (q / 2)) % 2 = 1 := by rw [Nat.mul_mod, hpo2, hqo2]
        exact Odd.neg_one_pow ⟨(p / 2 * (q / 2)) / 2, by omega⟩
      · rw [if_neg h1]
        have hev : (p / 2 * (q / 2)) % 2 = 0 := by
          rw [Nat.mul_mod]
          have : p % 4 = 1 ∨ q % 4 = 1 := by omega
          rcases this with hp1 | hq1
          · have : (p / 2) % 2 = 0 := by omega
            simp [this]
          · have : (q / 2) % 2 = 0 := by omega
            simp [this]
        exact Even.neg_one_pow ⟨(p / 2 * (q / 2)) / 2, by omega⟩
    rw [hpow] at h
    have hsq : legendreSym p q * legendreSym p q = 1 := by
      have hnd : ¬ (p : ℤ) ∣ (q : ℤ) := by
        intro hd
        exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp (Int.natCast_dvd_natCast.mp hd))
      have hne : ((q : ℤ) : ZMod p) ≠ 0 :=
        fun h0 => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
      rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1 <;> rw [h1] <;> norm_num
    by_cases hc : p % 4 = 3 ∧ q % 4 = 3
    · rw [if_pos hc] at h ⊢
      linear_combination legendreSym p q * h - legendreSym q p * hsq
    · rw [if_neg hc] at h ⊢
      linear_combination legendreSym p q * h - legendreSym q p * hsq

lemma leg_sq_eq_one {p : ℕ} [Fact p.Prime] {a : ℤ} (h : ¬ (p : ℤ) ∣ a) :
    legendreSym p a * legendreSym p a = 1 := by
  have hne : (a : ZMod p) ≠ 0 := fun h0 => h ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1 <;> rw [h1] <;> norm_num

def cond2_check (n8 q8 : ZMod 8) (a : Bool) (u1 u2 : ZMod 8) : Bool :=
  let r8 : ZMod 8 := n8 + 2 * q8
  decide (∃ β γ : Bool,
    u2 = potZ8 (-n8) a * potZ8 (n8 * r8) β ∧
    u1 = potZ8 (-(n8 * q8)) a * potZ8 n8 β * potZ8 5 γ)

private lemma mod8_inv_mul {a b c : ℕ} (ha : a % 2 = 1) (h : (a * b) % 8 = c % 8) :
    b % 8 = (a % 8 * (c % 8)) % 8 := by
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hb8 : b % 8 < 8 := Nat.mod_lt b (by norm_num)
  have h1 : (a % 8 * (b % 8)) % 8 = c % 8 := by rw [← Nat.mul_mod, h]
  rw [← h1]
  rcases ha8 with h' | h' | h' | h' <;> rw [h'] <;> omega

private lemma rec_mod8 {a b : ℕ} [Fact a.Prime] [Fact b.Prime] (ha : a ≠ 2) (hb : b ≠ 2)
    (a8 b8 : ℕ) (ha8 : a % 8 = a8) (hb8 : b % 8 = b8) :
    legendreSym a b = (if a8 % 4 = 3 ∧ b8 % 4 = 3 then -1 else 1) * legendreSym b a := by
  have hr' := leg_reciprocity (p := b) (q := a) hb ha
  have h1 : a % 4 = a8 % 4 := by omega
  have h2 : b % 4 = b8 % 4 := by omega
  rw [hr', h1, h2]
  by_cases hc : a8 % 4 = 3 ∧ b8 % 4 = 3
  · rw [if_pos ⟨hc.2, hc.1⟩, if_pos hc]
  · have hc' : ¬ (b8 % 4 = 3 ∧ a8 % 4 = 3) := fun ⟨x, y⟩ => hc ⟨y, x⟩
    rw [if_neg hc', if_neg hc]

private lemma rec_mod8_swap {a b : ℕ} [Fact a.Prime] [Fact b.Prime] (ha : a ≠ 2) (hb : b ≠ 2)
    (a8 b8 : ℕ) (ha8 : a % 8 = a8) (hb8 : b % 8 = b8) :
    legendreSym a b = (if b8 % 4 = 3 ∧ a8 % 4 = 3 then -1 else 1) * legendreSym b a := by
  rw [rec_mod8 ha hb a8 b8 ha8 hb8]
  by_cases hc : a8 % 4 = 3 ∧ b8 % 4 = 3
  · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩]
  · have hc' : ¬ (b8 % 4 = 3 ∧ a8 % 4 = 3) := fun ⟨x, y⟩ => hc ⟨y, x⟩
    rw [if_neg hc, if_neg hc']

/-! ## 2. Caso PP (`n = p`, `r = ℓ` primos, `p ≡ 5 mod 8`, `(p / q₀) = -1`) -/

section CasePP

/-- Vetor de 5 bits livres `(m1, a, dq, dp, dr)` na descida local de `E^(p, q₀)` (`PP`). -/
abbrev BitsPP := Bool × Bool × Bool × Bool × Bool

/-- Predicado booleano de pertencimento a `Sel₂` em termos dos parâmetros mod 8 e símbolos. -/
def passPP (q8 : ℕ) (b : BitsPP) : Bool :=
  let (m1, a, dq, dp, dr) := b
  let p8 : ZMod 8 := 5
  let q8z : ZMod 8 := (q8 : ZMod 8)
  let r8 : ℕ := (5 + 2 * q8) % 8
  let r8z : ZMod 8 := (r8 : ZMod 8)
  let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 q8z dq * potZ8 p8 dp
  let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 p8 dp * potZ8 r8z dr
  -- Símbolos determinados por p ≡ 5 (mod 8), q₀ mod 8, (p/q₀) = -1, r = p + 2q₀:
  let s_p_q0 : ℤ := -1
  let s_r_q0 : ℤ := -1                  -- r ≡ p (mod q₀)
  let s_q0_p : ℤ := -1                  -- p ≡ 1 (mod 4) ⇒ (q₀/p) = (p/q₀) = -1
  let s_r_p  : ℤ := chi8 5 * s_q0_p     -- r ≡ 2q₀ (mod p)
  let s_p_r  : ℤ := s_r_p               -- p ≡ 1 (mod 4) ⇒ (p/r) = (r/p)
  let s_q0_r : ℤ := (if r8 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_r_q0
  -- cond2
  cond2_check p8 q8z a u1 u2 &&
  -- condQ: (d2 / q0) = (-p / q0)^dq
  decide (pot (chi4 q8) m1 * pot s_p_q0 dp * pot s_r_q0 dr = pot (chi4 q8 * s_p_q0) dq) &&
  -- condR: (d1 / r) = (p / r)^dr
  decide (pot (chi4 r8) m1 * pot (chi8 r8) a * pot s_q0_r dq * pot s_p_r dp = pot s_p_r dr) &&
  -- condP: (2^a * q0^dq * r^dr / p) = (2*q0 / p)^dp
  decide (pot (chi8 5) a * pot s_q0_p dq * pot s_r_p dr = pot (chi8 5 * s_q0_p) dp)

def cardPP (q8 : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : BitsPP => passPP q8 b = true)).card

theorem cardPP_eq_four : ∀ q8 ∈ ({1, 3, 5, 7} : Finset ℕ), cardPP q8 = 4 := by
  decide +kernel

/-- **Rigidez PP na meia-família engrossada `(p / q₀) = -1`:**
    Para todo trio primo `(p, q₀, r = p + 2q₀)` com `p ≡ 5 (mod 8)` e `(p / q₀) = -1`,
    o número exato de elementos que passam em todas as condições locais p-ádicas é `4`. -/
theorem rigidez_engrossada_PP {p q0 r : ℕ} [Fact p.Prime] [Fact q0.Prime] [Fact r.Prime]
    (hp5 : p % 8 = 5) (hq2 : q0 ≠ 2) (hr : r = p + 2 * q0)
    (hs : legendreSym q0 p = -1) :
    (Finset.univ.filter fun b : BitsPP =>
      let (m1, a, dq, dp, dr) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p dp
      let d2 : ℤ := pot (-1) m1 * pot p dp * pot r dr
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p : ZMod 8) dp
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p : ZMod 8) dp * potZ8 (r : ZMod 8) dr
      cond2_check (p : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-(p : ℤ))) dq ∧
      legendreSym r d1 = pot (legendreSym r p) dr ∧
      legendreSym p (pot 2 a * pot q0 dq * pot r dr) = pot (legendreSym p (2 * (q0 : ℤ))) dp).card = 4 := by
  have hp : p.Prime := Fact.out
  have hq : q0.Prime := Fact.out
  have hrp : r.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hr2 : r ≠ 2 := by have := hp.two_le; have := hq.two_le; omega
  have hq_odd : q0 % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; omega
  have hq8_mem : q0 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hr8 : r % 8 = (5 + 2 * (q0 % 8)) % 8 := by omega
  have hp_z8 : (p : ZMod 8) = 5 := by
    rw [← ZMod.natCast_mod p 8, hp5]; rfl
  have hq_z8 : (q0 : ZMod 8) = ((q0 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q0 8).symm
  have hr_z8 : (r : ZMod 8) = (((5 + 2 * (q0 % 8)) % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod r 8, hr8]
  -- Identidades de símbolos de Legendre
  have h_r_q0 : legendreSym q0 r = -1 := by
    rw [← hs]
    apply leg_congr
    have hmod : (r : ZMod q0) = (p : ZMod q0) + 2 * (q0 : ZMod q0) := by
      have := congr_arg (fun k : ℕ => (k : ZMod q0)) hr; push_cast at this; exact this
    simp [hmod]
  have h_q0_p : legendreSym p q0 = -1 := by
    have hrec := leg_reciprocity (p := p) (q := q0) hp2 hq2
    have hp4 : p % 4 ≠ 3 := by omega
    simp [hp4, hs] at hrec
    exact hrec.symm
  have h_r_p : legendreSym p r = chi8 5 * (-1) := by
    have h1 : legendreSym p r = legendreSym p (2 * (q0 : ℤ)) := by
      apply leg_congr
      have hmod : (r : ZMod p) = (p : ZMod p) + 2 * (q0 : ZMod p) := by
        have := congr_arg (fun k : ℕ => (k : ZMod p)) hr; push_cast at this; exact this
      simp [hmod]
    rw [h1, legendreSym.mul, leg_two hp2, hp5, h_q0_p]
  have h_p_r : legendreSym r p = chi8 5 * (-1) := by
    have hrec := leg_reciprocity (p := p) (q := r) hp2 hr2
    have hp4 : p % 4 ≠ 3 := by omega
    simp [hp4] at hrec
    rw [hrec, h_r_p]
  have h_q0_r : legendreSym r q0 = (if ((5 + 2 * (q0 % 8)) % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * (-1) := by
    rw [rec_mod8 hr2 hq2 ((5 + 2 * (q0 % 8)) % 8) (q0 % 8) hr8 rfl, h_r_q0]
  have h_neg_q0 : legendreSym q0 (-1) = chi4 (q0 % 8) := leg_neg_one hq2
  have h_neg_r : legendreSym r (-1) = chi4 ((5 + 2 * (q0 % 8)) % 8) := by
    rw [leg_neg_one hr2, hr8]
  have h_two_r : legendreSym r 2 = chi8 ((5 + 2 * (q0 % 8)) % 8) := by
    rw [leg_two hr2, hr8]
  have h_two_p : legendreSym p 2 = chi8 5 := by rw [leg_two hp2, hp5]
  have hpot : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ) (b : Bool),
      legendreSym ℓ (pot a b) = pot (legendreSym ℓ a) b := by
    intro ℓ _ a b; cases b <;> simp [pot]
  have heq : (Finset.univ.filter fun b : BitsPP =>
      let (m1, a, dq, dp, dr) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p dp
      let d2 : ℤ := pot (-1) m1 * pot p dp * pot r dr
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p : ZMod 8) dp
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p : ZMod 8) dp * potZ8 (r : ZMod 8) dr
      cond2_check (p : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-(p : ℤ))) dq ∧
      legendreSym r d1 = pot (legendreSym r p) dr ∧
      legendreSym p (pot 2 a * pot q0 dq * pot r dr) = pot (legendreSym p (2 * (q0 : ℤ))) dp) =
      Finset.univ.filter (fun b : BitsPP => passPP (q0 % 8) b = true) := by
    ext ⟨m1, a, dq, dp, dr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, passPP, Bool.and_eq_true, decide_eq_true_eq]
    rw [hp_z8, hq_z8, hr_z8]
    simp only [legendreSym.mul, hpot, h_neg_q0, hs, h_r_q0, h_neg_r, h_two_r, h_q0_r, h_p_r,
      h_two_p, h_q0_p, h_r_p]
    have hmp : legendreSym q0 (-(p : ℤ)) = chi4 (q0 % 8) * (-1) := by
      rw [show (-(p : ℤ)) = (-1) * (p : ℤ) by ring, legendreSym.mul, h_neg_q0, hs]
    rw [hmp]
    tauto
  rw [heq]
  exact cardPP_eq_four (q0 % 8) hq8_mem

end CasePP

/-! ## 3. Caso PE (`n = p` primo, `r = q₁q₂` semiprimo, `p ≡ 5 mod 8`, `(p / q₀) = -1`) -/

section CasePE

abbrev BitsPE := Bool × Bool × Bool × Bool × Bool × Bool

def passPE (q8 q18 : ℕ) (sq1q0 : ℤ) (b : BitsPE) : Bool :=
  let (m1, a, dq, dp, dr1, dr2) := b
  let p8 : ZMod 8 := 5
  let q8z : ZMod 8 := (q8 : ZMod 8)
  let r8 : ℕ := (5 + 2 * q8) % 8
  let q28 : ℕ := (q18 * r8) % 8
  let q18z : ZMod 8 := (q18 : ZMod 8)
  let q28z : ZMod 8 := (q28 : ZMod 8)
  let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 q8z dq * potZ8 p8 dp
  let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 p8 dp * potZ8 q18z dr1 * potZ8 q28z dr2
  let s_p_q0  : ℤ := -1
  let s_q0_p  : ℤ := -1
  let s_q1_q0 : ℤ := sq1q0
  let s_q2_q0 : ℤ := -sq1q0
  let s_q0_q1 : ℤ := (if q18 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_q1_q0
  let s_q0_q2 : ℤ := (if q28 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_q2_q0
  let s_p_q1  : ℤ := chi4 q18 * chi8 q18 * s_q0_q1
  let s_q1_p  : ℤ := s_p_q1
  let s_q2_p  : ℤ := chi8 5 * s_q0_p * s_q1_p
  let s_p_q2  : ℤ := s_q2_p
  cond2_check p8 q8z a u1 u2 &&
  decide (pot (chi4 q8) m1 * pot s_p_q0 dp * pot s_q1_q0 dr1 * pot s_q2_q0 dr2 =
          pot (chi4 q8 * s_p_q0) dq) &&
  decide (pot (chi4 q18) m1 * pot (chi8 q18) a * pot s_q0_q1 dq * pot s_p_q1 dp = pot s_p_q1 dr1) &&
  decide (pot (chi4 q28) m1 * pot (chi8 q28) a * pot s_q0_q2 dq * pot s_p_q2 dp = pot s_p_q2 dr2) &&
  decide (pot (chi8 5) a * pot s_q0_p dq * pot s_q1_p dr1 * pot s_q2_p dr2 =
          pot (chi8 5 * s_q0_p) dp)

def cardPE (q8 q18 : ℕ) (sq1q0 : ℤ) : ℕ :=
  (Finset.univ.filter (fun b : BitsPE => passPE q8 q18 sq1q0 b = true)).card

theorem cardPE_eq_eight :
    ∀ q8 ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ q18 ∈ ({1, 3, 5, 7} : Finset ℕ),
    ∀ sq1q0 ∈ ({-1, 1} : Finset ℤ),
    cardPE q8 q18 sq1q0 = 8 := by
  decide +kernel

/-- **Rigidez PE na meia-família engrossada `(p / q₀) = -1`:**
    Para todo `p ≡ 5 (mod 8)` primo, `q₀` primo ímpar com `(p / q₀) = -1`, e `p + 2q₀ = q₁q₂`
    com `q₁ ≠ q₂` primos ímpares, o número exato de soluções locais p-ádicas é `8`. -/
theorem rigidez_engrossada_PE {p q0 q1 q2 : ℕ}
    [Fact p.Prime] [Fact q0.Prime] [Fact q1.Prime] [Fact q2.Prime]
    (hp5 : p % 8 = 5) (hq2 : q0 ≠ 2) (h12 : q1 ≠ 2) (h22 : q2 ≠ 2)
    (hr : q1 * q2 = p + 2 * q0)
    (hs : legendreSym q0 p = -1) :
    (Finset.univ.filter fun b : BitsPE =>
      let (m1, a, dq, dp, dr1, dr2) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p dp
      let d2 : ℤ := pot (-1) m1 * pot p dp * pot q1 dr1 * pot q2 dr2
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p : ZMod 8) dp
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p : ZMod 8) dp * potZ8 (q1 : ZMod 8) dr1 * potZ8 (q2 : ZMod 8) dr2
      cond2_check (p : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-(p : ℤ))) dq ∧
      legendreSym q1 d1 = pot (legendreSym q1 p) dr1 ∧
      legendreSym q2 d1 = pot (legendreSym q2 p) dr2 ∧
      legendreSym p (pot 2 a * pot q0 dq * pot q1 dr1 * pot q2 dr2) =
        pot (legendreSym p (2 * (q0 : ℤ))) dp).card = 8 := by
  have hp : p.Prime := Fact.out
  have hq : q0.Prime := Fact.out
  have hq1p : q1.Prime := Fact.out
  have hq2p : q2.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hq_odd : q0 % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; omega
  have hq1_odd : q1 % 2 = 1 := by rcases hq1p.odd_of_ne_two h12 with ⟨k, hk⟩; omega
  have hq2_odd : q2 % 2 = 1 := by rcases hq2p.odd_of_ne_two h22 with ⟨k, hk⟩; omega
  have hq8_mem : q0 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hq18_mem : q1 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hq28_eq : q2 % 8 = (q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8 := by
    have h1 : (q1 * q2) % 8 = (5 + 2 * (q0 % 8)) % 8 := by omega
    have h2 := mod8_inv_mul hq1_odd h1
    simpa [Nat.mod_mod] using h2
  have hp_z8 : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod p 8, hp5]; rfl
  have hq_z8 : (q0 : ZMod 8) = ((q0 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q0 8).symm
  have hq1_z8 : (q1 : ZMod 8) = ((q1 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q1 8).symm
  have hq2_z8 : (q2 : ZMod 8) = (((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod q2 8, hq28_eq]
  have hq0_nd_q1 : ¬ (q0 : ℤ) ∣ (q1 : ℤ) := by
    intro hd
    have h1 : ((q1 * q2 : ℕ) : ZMod q0) = 0 := by
      have : (q0 : ℤ) ∣ ((q1 * q2 : ℕ) : ℤ) := by push_cast; exact dvd_mul_of_dvd_left hd _
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mpr this
    have hmod : ((q1 * q2 : ℕ) : ZMod q0) = (p : ZMod q0) + 2 * (q0 : ZMod q0) := by
      have := congr_arg (fun k : ℕ => (k : ZMod q0)) hr; push_cast at this; simpa using this
    have h2 : ((p : ℤ) : ZMod q0) = 0 := by
      simp [h1] at hmod; simpa using hmod.symm
    have : legendreSym q0 p = 0 := (legendreSym.eq_zero_iff q0 p).mpr h2
    omega
  have hp_nd_q1 : ¬ (p : ℤ) ∣ (q1 : ℤ) := by
    intro hd
    have h1 : (p : ℤ) ∣ (2 * (q0 : ℤ)) := by
      have hq12 : (p : ℤ) ∣ (q1 * q2 : ℤ) := dvd_mul_of_dvd_left hd _
      have heq : (2 * (q0 : ℤ)) = (q1 * q2 : ℤ) - (p : ℤ) := by
        have h' : (q1 : ℤ) * (q2 : ℤ) = (p : ℤ) + 2 * (q0 : ℤ) := by exact_mod_cast hr
        linarith
      rw [heq]; exact dvd_sub hq12 (dvd_refl _)
    have hp_nd_2 : ¬ (p : ℤ) ∣ 2 := fun h => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h)) hp.two_le)
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h1 with h2 | hq0d
    · exact hp_nd_2 h2
    · have hpq : p = q0 := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hq0d)
      subst hpq
      have h0 : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
      omega
  have hsq1q0_mem : legendreSym q0 q1 ∈ ({-1, 1} : Finset ℤ) := by
    have hne : ((q1 : ℤ) : ZMod q0) ≠ 0 := fun h0 => hq0_nd_q1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mp h0)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases legendreSym.eq_one_or_neg_one q0 hne with h | h <;> [exact Or.inr h; exact Or.inl h]
  have h_q0_p : legendreSym p q0 = -1 := by
    have hrec := leg_reciprocity (p := p) (q := q0) hp2 hq2
    have hp4 : p % 4 ≠ 3 := by omega
    simp [hp4, hs] at hrec; exact hrec.symm
  have h_q2_q0 : legendreSym q0 q2 = -legendreSym q0 q1 := by
    have hprod : legendreSym q0 q1 * legendreSym q0 q2 = -1 := by
      rw [← legendreSym.mul, ← hs]
      apply leg_congr
      have hmod : (q1 : ZMod q0) * (q2 : ZMod q0) = (p : ZMod q0) + 2 * (q0 : ZMod q0) := by
        have := congr_arg (fun k : ℕ => (k : ZMod q0)) hr; push_cast at this; exact this
      simp [hmod]
    have hsq := leg_sq_eq_one hq0_nd_q1
    linear_combination legendreSym q0 q1 * hprod - legendreSym q0 q2 * hsq
  have h_q0_q1 : legendreSym q1 q0 = (if (q1 % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * legendreSym q0 q1 :=
    rec_mod8 h12 hq2 (q1 % 8) (q0 % 8) rfl rfl
  have h_q0_q2 : legendreSym q2 q0 =
      (if ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * (-legendreSym q0 q1) := by
    rw [rec_mod8 h22 hq2 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) (q0 % 8) hq28_eq rfl, h_q2_q0]
  have h_p_q1 : legendreSym q1 p = chi4 (q1 % 8) * chi8 (q1 % 8) * legendreSym q1 q0 := by
    have h1 : legendreSym q1 (p : ℤ) = legendreSym q1 ((-1) * 2 * (q0 : ℤ)) := by
      apply leg_congr
      have hmod : (q1 : ZMod q1) * (q2 : ZMod q1) = (p : ZMod q1) + 2 * (q0 : ZMod q1) := by
        have := congr_arg (fun k : ℕ => (k : ZMod q1)) hr; push_cast at this; exact this
      rw [ZMod.natCast_self, zero_mul] at hmod
      push_cast; linear_combination -hmod
    rw [h1, legendreSym.mul, legendreSym.mul, leg_neg_one h12, leg_two h12]
  have h_q1_p : legendreSym p q1 = legendreSym q1 p := by
    have hrec := leg_reciprocity (p := p) (q := q1) hp2 h12
    have hp4 : p % 4 ≠ 3 := by omega
    simp [hp4] at hrec; exact hrec.symm
  have h_q2_p : legendreSym p q2 = chi8 5 * (-1) * legendreSym p q1 := by
    have hprod : legendreSym p q1 * legendreSym p q2 = chi8 5 * (-1) := by
      rw [← legendreSym.mul]
      have h1 : legendreSym p ((q1 : ℤ) * q2) = legendreSym p (2 * (q0 : ℤ)) := by
        apply leg_congr
        have hmod : (q1 : ZMod p) * (q2 : ZMod p) = (p : ZMod p) + 2 * (q0 : ZMod p) := by
          have := congr_arg (fun k : ℕ => (k : ZMod p)) hr; push_cast at this; exact this
        simp [hmod]
      rw [h1, legendreSym.mul, leg_two hp2, hp5, h_q0_p]
    have hsq := leg_sq_eq_one hp_nd_q1
    linear_combination legendreSym p q1 * hprod - legendreSym p q2 * hsq
  have h_p_q2 : legendreSym q2 p = chi8 5 * (-1) * legendreSym p q1 := by
    have hrec := leg_reciprocity (p := p) (q := q2) hp2 h22
    have hp4 : p % 4 ≠ 3 := by omega
    simp [hp4] at hrec; rw [hrec, h_q2_p]
  have hpot : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ) (b : Bool),
      legendreSym ℓ (pot a b) = pot (legendreSym ℓ a) b := by
    intro ℓ _ a b; cases b <;> simp [pot]
  have heq : (Finset.univ.filter fun b : BitsPE =>
      let (m1, a, dq, dp, dr1, dr2) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p dp
      let d2 : ℤ := pot (-1) m1 * pot p dp * pot q1 dr1 * pot q2 dr2
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p : ZMod 8) dp
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p : ZMod 8) dp * potZ8 (q1 : ZMod 8) dr1 * potZ8 (q2 : ZMod 8) dr2
      cond2_check (p : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-(p : ℤ))) dq ∧
      legendreSym q1 d1 = pot (legendreSym q1 p) dr1 ∧
      legendreSym q2 d1 = pot (legendreSym q2 p) dr2 ∧
      legendreSym p (pot 2 a * pot q0 dq * pot q1 dr1 * pot q2 dr2) =
        pot (legendreSym p (2 * (q0 : ℤ))) dp) =
      Finset.univ.filter (fun b : BitsPE =>
        passPE (q0 % 8) (q1 % 8) (legendreSym q0 q1) b = true) := by
    ext ⟨m1, a, dq, dp, dr1, dr2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, passPE, Bool.and_eq_true, decide_eq_true_eq]
    rw [hp_z8, hq_z8, hq1_z8, hq2_z8]
    have h_neg_q0 := leg_neg_one hq2
    have h_neg_q1 := leg_neg_one h12
    have h_two_q1 := leg_two h12
    have h_neg_q2 : legendreSym q2 (-1) = chi4 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) := by
      rw [leg_neg_one h22, hq28_eq]
    have h_two_q2 : legendreSym q2 2 = chi8 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) := by
      rw [leg_two h22, hq28_eq]
    have h_two_p : legendreSym p 2 = chi8 5 := by rw [leg_two hp2, hp5]
    have hmp : legendreSym q0 (-(p : ℤ)) = chi4 (q0 % 8) * (-1) := by
      rw [show (-(p : ℤ)) = (-1) * (p : ℤ) by ring, legendreSym.mul, h_neg_q0, hs]
    simp only [legendreSym.mul, hpot, h_neg_q0, hs, h_q2_q0, hmp, h_neg_q1, h_two_q1,
      h_neg_q2, h_two_q2, h_two_p, h_q0_p, h_q2_p, h_p_q2, h_q1_p, h_p_q1, h_q0_q1, h_q0_q2]
    tauto
  rw [heq]
  exact cardPE_eq_eight (q0 % 8) hq8_mem (q1 % 8) hq18_mem _ hsq1q0_mem

end CasePE

/-! ## 4. Caso EP (`n = p₁p₂` semiprimo, `r = ℓ` primo, `n ≡ 5 mod 8`, `(n / q₀) = -1`) -/

section CaseEP

abbrev BitsEP := Bool × Bool × Bool × Bool × Bool × Bool

def passEP (q8 p18 : ℕ) (sp1q0 : ℤ) (b : BitsEP) : Bool :=
  let (m1, a, dq, dp1, dp2, dr) := b
  let n8 : ZMod 8 := 5
  let q8z : ZMod 8 := (q8 : ZMod 8)
  let p28 : ℕ := (p18 * 5) % 8
  let r8 : ℕ := (5 + 2 * q8) % 8
  let p18z : ZMod 8 := (p18 : ZMod 8)
  let p28z : ZMod 8 := (p28 : ZMod 8)
  let r8z : ZMod 8 := (r8 : ZMod 8)
  let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 q8z dq * potZ8 p18z dp1 * potZ8 p28z dp2
  let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 p18z dp1 * potZ8 p28z dp2 * potZ8 r8z dr
  let s_n_q0  : ℤ := -1
  let s_r_q0  : ℤ := -1
  let s_p1_q0 : ℤ := sp1q0
  let s_p2_q0 : ℤ := -sp1q0
  let s_q0_p1 : ℤ := (if p18 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_p1_q0
  let s_q0_p2 : ℤ := (if p28 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_p2_q0
  let s_q0_r  : ℤ := (if r8 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_r_q0
  let s_r_p1  : ℤ := chi8 p18 * s_q0_p1
  let s_p1_r  : ℤ := (if p18 % 4 = 3 ∧ r8 % 4 = 3 then -1 else 1) * s_r_p1
  let s_p2_r  : ℤ := chi4 r8 * chi8 r8 * s_q0_r * s_p1_r
  let s_r_p2  : ℤ := (if p28 % 4 = 3 ∧ r8 % 4 = 3 then -1 else 1) * s_p2_r
  cond2_check n8 q8z a u1 u2 &&
  decide (pot (chi4 q8) m1 * pot s_p1_q0 dp1 * pot s_p2_q0 dp2 * pot s_r_q0 dr =
          pot (chi4 q8 * s_n_q0) dq) &&
  decide (pot (chi4 r8) m1 * pot (chi8 r8) a * pot s_q0_r dq * pot s_p1_r dp1 * pot s_p2_r dp2 =
          pot (s_p1_r * s_p2_r) dr) &&
  decide (pot (chi8 p18) a * pot s_q0_p1 dq * pot s_r_p1 dr = pot (chi8 p18 * s_q0_p1) dp1) &&
  decide (pot (chi8 p28) a * pot s_q0_p2 dq * pot s_r_p2 dr = pot (chi8 p28 * s_q0_p2) dp2)

def cardEP (q8 p18 : ℕ) (sp1q0 : ℤ) : ℕ :=
  (Finset.univ.filter (fun b : BitsEP => passEP q8 p18 sp1q0 b = true)).card

theorem cardEP_eq_eight :
    ∀ q8 ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ p18 ∈ ({1, 3, 5, 7} : Finset ℕ),
    ∀ sp1q0 ∈ ({-1, 1} : Finset ℤ),
    cardEP q8 p18 sp1q0 = 8 := by
  decide +kernel

/-- **Rigidez EP na meia-família engrossada `(p₁p₂ / q₀) = -1`:**
    Para `p₁p₂ ≡ 5 (mod 8)` semiprimo, `q₀` primo ímpar com `(p₁p₂ / q₀) = -1`, e `r = p₁p₂ + 2q₀`
    primo ímpar, o número exato de soluções locais p-ádicas é `8`. -/
theorem rigidez_engrossada_EP {p1 p2 q0 r : ℕ}
    [Fact p1.Prime] [Fact p2.Prime] [Fact q0.Prime] [Fact r.Prime]
    (hp12 : p1 ≠ 2) (hp22 : p2 ≠ 2) (hq2 : q0 ≠ 2)
    (hn5 : (p1 * p2) % 8 = 5) (hr : r = p1 * p2 + 2 * q0)
    (hs : legendreSym q0 ((p1 * p2 : ℕ) : ℤ) = -1) :
    (Finset.univ.filter fun b : BitsEP =>
      let (m1, a, dq, dp1, dp2, dr) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p1 dp1 * pot p2 dp2
      let d2 : ℤ := pot (-1) m1 * pot p1 dp1 * pot p2 dp2 * pot r dr
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2 * potZ8 (r : ZMod 8) dr
      cond2_check ((p1 * p2 : ℕ) : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-((p1 * p2 : ℕ) : ℤ))) dq ∧
      legendreSym r d1 = pot (legendreSym r ((p1 * p2 : ℕ) : ℤ)) dr ∧
      legendreSym p1 (pot 2 a * pot q0 dq * pot r dr) = pot (legendreSym p1 (2 * (q0 : ℤ))) dp1 ∧
      legendreSym p2 (pot 2 a * pot q0 dq * pot r dr) = pot (legendreSym p2 (2 * (q0 : ℤ))) dp2).card = 8 := by
  have hp1 : p1.Prime := Fact.out
  have hp2 : p2.Prime := Fact.out
  have hq : q0.Prime := Fact.out
  have hrp : r.Prime := Fact.out
  have hr2 : r ≠ 2 := by have := hp1.two_le; have := hp2.two_le; have := hq.two_le; omega
  have hq_odd : q0 % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; omega
  have hp1_odd : p1 % 2 = 1 := by rcases hp1.odd_of_ne_two hp12 with ⟨k, hk⟩; omega
  have hp2_odd : p2 % 2 = 1 := by rcases hp2.odd_of_ne_two hp22 with ⟨k, hk⟩; omega
  have hq8_mem : q0 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hp18_mem : p1 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hp28_eq : p2 % 8 = (p1 % 8 * 5) % 8 := mod8_inv_mul (c := 5) hp1_odd (by omega)
  have hr8 : r % 8 = (5 + 2 * (q0 % 8)) % 8 := by omega
  have hn_z8 : ((p1 * p2 : ℕ) : ZMod 8) = 5 := by rw [← ZMod.natCast_mod (p1 * p2) 8, hn5]; rfl
  have hq_z8 : (q0 : ZMod 8) = ((q0 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q0 8).symm
  have hp1_z8 : (p1 : ZMod 8) = ((p1 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p1 8).symm
  have hp2_z8 : (p2 : ZMod 8) = (((p1 % 8 * 5) % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod p2 8, hp28_eq]
  have hr_z8 : (r : ZMod 8) = (((5 + 2 * (q0 % 8)) % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod r 8, hr8]
  have hs_mul : legendreSym q0 p1 * legendreSym q0 p2 = -1 := by
    rw [← legendreSym.mul]; simpa using hs
  have hq0_nd_p1 : ¬ (q0 : ℤ) ∣ (p1 : ℤ) := by
    intro hd
    have h0 : legendreSym q0 p1 = 0 :=
      (legendreSym.eq_zero_iff q0 p1).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mpr hd)
    rw [h0, zero_mul] at hs_mul; omega
  have hr_nd_p1 : ¬ (r : ℤ) ∣ (p1 : ℤ) := by
    intro hd
    have h1 : p1 = r := (Nat.prime_dvd_prime_iff_eq hrp hp1).mp (Int.natCast_dvd_natCast.mp hd) |>.symm
    have := hp2.pos; have := hq.pos; nlinarith
  have hsp1q0_mem : legendreSym q0 p1 ∈ ({-1, 1} : Finset ℤ) := by
    have hne : ((p1 : ℤ) : ZMod q0) ≠ 0 := fun h0 => hq0_nd_p1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mp h0)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases legendreSym.eq_one_or_neg_one q0 hne with h | h <;> [exact Or.inr h; exact Or.inl h]
  have h_r_q0 : legendreSym q0 r = -1 := by
    rw [← hs]; apply leg_congr
    have hmod : (r : ZMod q0) = ((p1 * p2 : ℕ) : ZMod q0) + 2 * (q0 : ZMod q0) := by
      have := congr_arg (fun k : ℕ => (k : ZMod q0)) hr; push_cast at this; simpa using this
    simp [hmod]
  have h_p2_q0 : legendreSym q0 p2 = -legendreSym q0 p1 := by
    have hsq := leg_sq_eq_one hq0_nd_p1
    linear_combination legendreSym q0 p1 * hs_mul - legendreSym q0 p2 * hsq
  have h_q0_r : legendreSym r q0 = (if ((5 + 2 * (q0 % 8)) % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * (-1) := by
    rw [rec_mod8 hr2 hq2 ((5 + 2 * (q0 % 8)) % 8) (q0 % 8) hr8 rfl, h_r_q0]
  have h_q0_p1 : legendreSym p1 q0 = (if (p1 % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * legendreSym q0 p1 :=
    rec_mod8 hp12 hq2 (p1 % 8) (q0 % 8) rfl rfl
  have h_q0_p2 : legendreSym p2 q0 = (if ((p1 % 8 * 5) % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * (-legendreSym q0 p1) := by
    rw [rec_mod8 hp22 hq2 ((p1 % 8 * 5) % 8) (q0 % 8) hp28_eq rfl, h_p2_q0]
  have h_r_p1 : legendreSym p1 r = chi8 (p1 % 8) * legendreSym p1 q0 := by
    have h1 : legendreSym p1 (r : ℤ) = legendreSym p1 (2 * (q0 : ℤ)) := by
      apply leg_congr
      have hmod : (r : ZMod p1) = (p1 : ZMod p1) * (p2 : ZMod p1) + 2 * (q0 : ZMod p1) := by
        have := congr_arg (fun k : ℕ => (k : ZMod p1)) hr; push_cast at this; exact this
      simp [hmod]
    rw [h1, legendreSym.mul, leg_two hp12]
  have h_p1_r : legendreSym r p1 = (if (p1 % 8) % 4 = 3 ∧ ((5 + 2 * (q0 % 8)) % 8) % 4 = 3 then -1 else 1) * legendreSym p1 r :=
    rec_mod8_swap hr2 hp12 ((5 + 2 * (q0 % 8)) % 8) (p1 % 8) hr8 rfl
  have h_p2_r : legendreSym r p2 = chi4 ((5 + 2 * (q0 % 8)) % 8) * chi8 ((5 + 2 * (q0 % 8)) % 8) *
      legendreSym r q0 * legendreSym r p1 := by
    have hprod : legendreSym r p1 * legendreSym r p2 =
        chi4 ((5 + 2 * (q0 % 8)) % 8) * chi8 ((5 + 2 * (q0 % 8)) % 8) * legendreSym r q0 := by
      rw [← legendreSym.mul]
      have h1 : legendreSym r ((p1 : ℤ) * p2) = legendreSym r ((-1) * 2 * (q0 : ℤ)) := by
        apply leg_congr
        have hmod : (r : ZMod r) = (p1 : ZMod r) * (p2 : ZMod r) + 2 * (q0 : ZMod r) := by
          have := congr_arg (fun k : ℕ => (k : ZMod r)) hr; push_cast at this; exact this
        rw [ZMod.natCast_self] at hmod
        push_cast; linear_combination -hmod
      rw [h1, legendreSym.mul, legendreSym.mul, leg_neg_one hr2, leg_two hr2, hr8]
    have hsq := leg_sq_eq_one hr_nd_p1
    linear_combination legendreSym r p1 * hprod - legendreSym r p2 * hsq
  have h_r_p2 : legendreSym p2 r =
      (if ((p1 % 8 * 5) % 8) % 4 = 3 ∧ ((5 + 2 * (q0 % 8)) % 8) % 4 = 3 then -1 else 1) * legendreSym r p2 :=
    rec_mod8 hp22 hr2 ((p1 % 8 * 5) % 8) ((5 + 2 * (q0 % 8)) % 8) hp28_eq hr8
  have hpot : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ) (b : Bool),
      legendreSym ℓ (pot a b) = pot (legendreSym ℓ a) b := by
    intro ℓ _ a b; cases b <;> simp [pot]
  have heq : (Finset.univ.filter fun b : BitsEP =>
      let (m1, a, dq, dp1, dp2, dr) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p1 dp1 * pot p2 dp2
      let d2 : ℤ := pot (-1) m1 * pot p1 dp1 * pot p2 dp2 * pot r dr
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2 * potZ8 (r : ZMod 8) dr
      cond2_check ((p1 * p2 : ℕ) : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-((p1 * p2 : ℕ) : ℤ))) dq ∧
      legendreSym r d1 = pot (legendreSym r ((p1 * p2 : ℕ) : ℤ)) dr ∧
      legendreSym p1 (pot 2 a * pot q0 dq * pot r dr) = pot (legendreSym p1 (2 * (q0 : ℤ))) dp1 ∧
      legendreSym p2 (pot 2 a * pot q0 dq * pot r dr) = pot (legendreSym p2 (2 * (q0 : ℤ))) dp2) =
      Finset.univ.filter (fun b : BitsEP =>
        passEP (q0 % 8) (p1 % 8) (legendreSym q0 p1) b = true) := by
    ext ⟨m1, a, dq, dp1, dp2, dr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, passEP, Bool.and_eq_true, decide_eq_true_eq]
    rw [hn_z8, hq_z8, hp1_z8, hp2_z8, hr_z8]
    have h_neg_q0 := leg_neg_one hq2
    have h_neg_r : legendreSym r (-1) = chi4 ((5 + 2 * (q0 % 8)) % 8) := by rw [leg_neg_one hr2, hr8]
    have h_two_r : legendreSym r 2 = chi8 ((5 + 2 * (q0 % 8)) % 8) := by rw [leg_two hr2, hr8]
    have h_two_p1 := leg_two hp12
    have h_two_p2 : legendreSym p2 2 = chi8 ((p1 % 8 * 5) % 8) := by rw [leg_two hp22, hp28_eq]
    have hmn : legendreSym q0 (-((p1 * p2 : ℕ) : ℤ)) = chi4 (q0 % 8) * (-1) := by
      rw [show (-((p1 * p2 : ℕ) : ℤ)) = (-1) * ((p1 * p2 : ℕ) : ℤ) by ring, legendreSym.mul, h_neg_q0, hs]
    have hnr : legendreSym r ((p1 * p2 : ℕ) : ℤ) = legendreSym r p1 * legendreSym r p2 := by
      push_cast; rw [legendreSym.mul]
    simp only [legendreSym.mul, hpot, h_neg_q0, h_p2_q0, h_r_q0, hmn, h_neg_r, h_two_r,
      hnr, h_two_p1, h_two_p2, h_r_p2, h_p2_r, h_p1_r, h_r_p1, h_q0_r, h_q0_p1, h_q0_p2]
    tauto
  rw [heq]
  exact cardEP_eq_eight (q0 % 8) hq8_mem (p1 % 8) hp18_mem _ hsp1q0_mem

end CaseEP

/-! ## 5. Caso EE (`n = p₁p₂`, `r = q₁q₂` semiprimos, `n ≡ 5 mod 8`, `(n / q₀) = -1`) -/

section CaseEE

abbrev BitsEE := Bool × Bool × Bool × Bool × Bool × Bool × Bool

def passEE (q8 p18 q18 : ℕ) (sp1q0 sq1q0 sq1p1 : ℤ) (b : BitsEE) : Bool :=
  let (m1, a, dq, dp1, dp2, dr1, dr2) := b
  let n8 : ZMod 8 := 5
  let q8z : ZMod 8 := (q8 : ZMod 8)
  let p28 : ℕ := (p18 * 5) % 8
  let r8 : ℕ := (5 + 2 * q8) % 8
  let q28 : ℕ := (q18 * r8) % 8
  let p18z : ZMod 8 := (p18 : ZMod 8)
  let p28z : ZMod 8 := (p28 : ZMod 8)
  let q18z : ZMod 8 := (q18 : ZMod 8)
  let q28z : ZMod 8 := (q28 : ZMod 8)
  let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 q8z dq * potZ8 p18z dp1 * potZ8 p28z dp2
  let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 p18z dp1 * potZ8 p28z dp2 * potZ8 q18z dr1 * potZ8 q28z dr2
  let s_p1_q0 : ℤ := sp1q0
  let s_p2_q0 : ℤ := -sp1q0
  let s_q1_q0 : ℤ := sq1q0
  let s_q2_q0 : ℤ := -sq1q0
  let s_q0_p1 : ℤ := (if p18 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_p1_q0
  let s_q0_p2 : ℤ := (if p28 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_p2_q0
  let s_q0_q1 : ℤ := (if q18 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_q1_q0
  let s_q0_q2 : ℤ := (if q28 % 4 = 3 ∧ q8 % 4 = 3 then -1 else 1) * s_q2_q0
  let s_q1_p1 : ℤ := sq1p1
  let s_q2_p1 : ℤ := chi8 p18 * s_q0_p1 * sq1p1
  let s_p1_q1 : ℤ := (if p18 % 4 = 3 ∧ q18 % 4 = 3 then -1 else 1) * s_q1_p1
  let s_p2_q1 : ℤ := chi4 q18 * chi8 q18 * s_q0_q1 * s_p1_q1
  let s_q1_p2 : ℤ := (if p28 % 4 = 3 ∧ q18 % 4 = 3 then -1 else 1) * s_p2_q1
  let s_q2_p2 : ℤ := chi8 p28 * s_q0_p2 * s_q1_p2
  let s_p1_q2 : ℤ := (if p18 % 4 = 3 ∧ q28 % 4 = 3 then -1 else 1) * s_q2_p1
  let s_p2_q2 : ℤ := (if p28 % 4 = 3 ∧ q28 % 4 = 3 then -1 else 1) * s_q2_p2
  cond2_check n8 q8z a u1 u2 &&
  decide (pot (chi4 q8) m1 * pot s_p1_q0 dp1 * pot s_p2_q0 dp2 * pot s_q1_q0 dr1 * pot s_q2_q0 dr2 =
          pot (chi4 q8 * (-1)) dq) &&
  decide (pot (chi4 q18) m1 * pot (chi8 q18) a * pot s_q0_q1 dq * pot s_p1_q1 dp1 * pot s_p2_q1 dp2 =
          pot (s_p1_q1 * s_p2_q1) dr1) &&
  decide (pot (chi4 q28) m1 * pot (chi8 q28) a * pot s_q0_q2 dq * pot s_p1_q2 dp1 * pot s_p2_q2 dp2 =
          pot (s_p1_q2 * s_p2_q2) dr2) &&
  decide (pot (chi8 p18) a * pot s_q0_p1 dq * pot s_q1_p1 dr1 * pot s_q2_p1 dr2 =
          pot (chi8 p18 * s_q0_p1) dp1) &&
  decide (pot (chi8 p28) a * pot s_q0_p2 dq * pot s_q1_p2 dr1 * pot s_q2_p2 dr2 =
          pot (chi8 p28 * s_q0_p2) dp2)

def cardEE (q8 p18 q18 : ℕ) (sp1q0 sq1q0 sq1p1 : ℤ) : ℕ :=
  (Finset.univ.filter (fun b : BitsEE => passEE q8 p18 q18 sp1q0 sq1q0 sq1p1 b = true)).card

theorem cardEE_four_or_sixteen :
    ∀ q8 ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ p18 ∈ ({1, 3, 5, 7} : Finset ℕ),
    ∀ q18 ∈ ({1, 3, 5, 7} : Finset ℕ),
    ∀ sp1q0 ∈ ({-1, 1} : Finset ℤ), ∀ sq1q0 ∈ ({-1, 1} : Finset ℤ), ∀ sq1p1 ∈ ({-1, 1} : Finset ℤ),
    cardEE q8 p18 q18 sp1q0 sq1q0 sq1p1 = 4 ∨ cardEE q8 p18 q18 sp1q0 sq1q0 sq1p1 = 16 := by
  decide +kernel

/-- **Rigidez EE na meia-família engrossada `(p₁p₂ / q₀) = -1`:**
    Para `p₁p₂ ≡ 5 (mod 8)` e `q₁q₂ = p₁p₂ + 2q₀` semiprimos com `(p₁p₂ / q₀) = -1`,
    o número exato de soluções locais p-ádicas é `4` ou `16`. -/
theorem rigidez_engrossada_EE {p1 p2 q0 q1 q2 : ℕ}
    [Fact p1.Prime] [Fact p2.Prime] [Fact q0.Prime] [Fact q1.Prime] [Fact q2.Prime]
    (hp12 : p1 ≠ 2) (hp22 : p2 ≠ 2) (hq2 : q0 ≠ 2) (h12 : q1 ≠ 2) (h22 : q2 ≠ 2)
    (hn5 : (p1 * p2) % 8 = 5) (hr : q1 * q2 = p1 * p2 + 2 * q0)
    (hs : legendreSym q0 ((p1 * p2 : ℕ) : ℤ) = -1) :
    let c := (Finset.univ.filter fun b : BitsEE =>
      let (m1, a, dq, dp1, dp2, dr1, dr2) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p1 dp1 * pot p2 dp2
      let d2 : ℤ := pot (-1) m1 * pot p1 dp1 * pot p2 dp2 * pot q1 dr1 * pot q2 dr2
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2 * potZ8 (q1 : ZMod 8) dr1 * potZ8 (q2 : ZMod 8) dr2
      cond2_check ((p1 * p2 : ℕ) : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-((p1 * p2 : ℕ) : ℤ))) dq ∧
      legendreSym q1 d1 = pot (legendreSym q1 ((p1 * p2 : ℕ) : ℤ)) dr1 ∧
      legendreSym q2 d1 = pot (legendreSym q2 ((p1 * p2 : ℕ) : ℤ)) dr2 ∧
      legendreSym p1 (pot 2 a * pot q0 dq * pot q1 dr1 * pot q2 dr2) = pot (legendreSym p1 (2 * (q0 : ℤ))) dp1 ∧
      legendreSym p2 (pot 2 a * pot q0 dq * pot q1 dr1 * pot q2 dr2) = pot (legendreSym p2 (2 * (q0 : ℤ))) dp2).card
    c = 4 ∨ c = 16 := by
  have hp1 : p1.Prime := Fact.out
  have hp2 : p2.Prime := Fact.out
  have hq : q0.Prime := Fact.out
  have hq1p : q1.Prime := Fact.out
  have hq2p : q2.Prime := Fact.out
  have hq_odd : q0 % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; omega
  have hp1_odd : p1 % 2 = 1 := by rcases hp1.odd_of_ne_two hp12 with ⟨k, hk⟩; omega
  have hp2_odd : p2 % 2 = 1 := by rcases hp2.odd_of_ne_two hp22 with ⟨k, hk⟩; omega
  have hq1_odd : q1 % 2 = 1 := by rcases hq1p.odd_of_ne_two h12 with ⟨k, hk⟩; omega
  have hq2_odd : q2 % 2 = 1 := by rcases hq2p.odd_of_ne_two h22 with ⟨k, hk⟩; omega
  have hq8_mem : q0 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hp18_mem : p1 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hq18_mem : q1 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hp28_eq : p2 % 8 = (p1 % 8 * 5) % 8 := mod8_inv_mul (c := 5) hp1_odd (by omega)
  have hq28_eq : q2 % 8 = (q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8 := by
    have h1 : (q1 * q2) % 8 = (5 + 2 * (q0 % 8)) % 8 := by omega
    simpa [Nat.mod_mod] using mod8_inv_mul hq1_odd h1
  have hn_z8 : ((p1 * p2 : ℕ) : ZMod 8) = 5 := by rw [← ZMod.natCast_mod (p1 * p2) 8, hn5]; rfl
  have hq_z8 : (q0 : ZMod 8) = ((q0 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q0 8).symm
  have hp1_z8 : (p1 : ZMod 8) = ((p1 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p1 8).symm
  have hp2_z8 : (p2 : ZMod 8) = (((p1 % 8 * 5) % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod p2 8, hp28_eq]
  have hq1_z8 : (q1 : ZMod 8) = ((q1 % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q1 8).symm
  have hq2_z8 : (q2 : ZMod 8) = (((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod q2 8, hq28_eq]
  -- Coprimalidades básicas
  have hs_mul : legendreSym q0 p1 * legendreSym q0 p2 = -1 := by
    rw [← legendreSym.mul]; simpa using hs
  have hr_q0_mul : legendreSym q0 q1 * legendreSym q0 q2 = -1 := by
    rw [← legendreSym.mul, ← hs]; apply leg_congr
    have hmod : (q1 : ZMod q0) * (q2 : ZMod q0) = ((p1 * p2 : ℕ) : ZMod q0) + 2 * (q0 : ZMod q0) := by
      have := congr_arg (fun k : ℕ => (k : ZMod q0)) hr; push_cast at this; simpa using this
    simp [hmod]
  have hq0_nd_p1 : ¬ (q0 : ℤ) ∣ (p1 : ℤ) := by
    intro hd
    have h0 : legendreSym q0 p1 = 0 := (legendreSym.eq_zero_iff q0 p1).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mpr hd)
    rw [h0, zero_mul] at hs_mul; omega
  have hq0_nd_p2 : ¬ (q0 : ℤ) ∣ (p2 : ℤ) := by
    intro hd
    have h0 : legendreSym q0 p2 = 0 := (legendreSym.eq_zero_iff q0 p2).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mpr hd)
    rw [h0, mul_zero] at hs_mul; omega
  have hq0_nd_q1 : ¬ (q0 : ℤ) ∣ (q1 : ℤ) := by
    intro hd
    have h0 : legendreSym q0 q1 = 0 := (legendreSym.eq_zero_iff q0 q1).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mpr hd)
    rw [h0, zero_mul] at hr_q0_mul; omega
  have hp1_nd_q1 : ¬ (p1 : ℤ) ∣ (q1 : ℤ) := by
    intro hd
    have h1 : (p1 : ℤ) ∣ (2 * (q0 : ℤ)) := by
      have hq12 : (p1 : ℤ) ∣ (q1 * q2 : ℤ) := dvd_mul_of_dvd_left hd _
      have hp12' : (p1 : ℤ) ∣ (p1 * p2 : ℤ) := dvd_mul_right _ _
      have heq : (2 * (q0 : ℤ)) = (q1 * q2 : ℤ) - (p1 * p2 : ℤ) := by
        have h' : (q1 : ℤ) * (q2 : ℤ) = (p1 : ℤ) * (p2 : ℤ) + 2 * (q0 : ℤ) := by exact_mod_cast hr
        linarith
      rw [heq]; exact dvd_sub hq12 hp12'
    have hnd2 : ¬ (p1 : ℤ) ∣ 2 := fun h => hp12 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h)) hp1.two_le)
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp1)).dvd_or_dvd h1 with h2 | hq0d
    · exact hnd2 h2
    · have : p1 = q0 := (Nat.prime_dvd_prime_iff_eq hp1 hq).mp (Int.natCast_dvd_natCast.mp hq0d)
      exact hq0_nd_p1 (by rw [this])
  have hp2_nd_q1 : ¬ (p2 : ℤ) ∣ (q1 : ℤ) := by
    intro hd
    have h1 : (p2 : ℤ) ∣ (2 * (q0 : ℤ)) := by
      have hq12 : (p2 : ℤ) ∣ (q1 * q2 : ℤ) := dvd_mul_of_dvd_left hd _
      have hp12' : (p2 : ℤ) ∣ (p1 * p2 : ℤ) := dvd_mul_left _ _
      have heq : (2 * (q0 : ℤ)) = (q1 * q2 : ℤ) - (p1 * p2 : ℤ) := by
        have h' : (q1 : ℤ) * (q2 : ℤ) = (p1 : ℤ) * (p2 : ℤ) + 2 * (q0 : ℤ) := by exact_mod_cast hr
        linarith
      rw [heq]; exact dvd_sub hq12 hp12'
    have hnd2 : ¬ (p2 : ℤ) ∣ 2 := fun h => hp22 (le_antisymm (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h)) hp2.two_le)
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp2)).dvd_or_dvd h1 with h2 | hq0d
    · exact hnd2 h2
    · have : p2 = q0 := (Nat.prime_dvd_prime_iff_eq hp2 hq).mp (Int.natCast_dvd_natCast.mp hq0d)
      exact hq0_nd_p2 (by rw [this])
  have hq1_nd_p1 : ¬ (q1 : ℤ) ∣ (p1 : ℤ) := fun hd =>
    hp1_nd_q1 (Int.natCast_dvd_natCast.mpr (by rw [(Nat.prime_dvd_prime_iff_eq hq1p hp1).mp (Int.natCast_dvd_natCast.mp hd)]))
  have hsp1q0_mem : legendreSym q0 p1 ∈ ({-1, 1} : Finset ℤ) := by
    have hne : ((p1 : ℤ) : ZMod q0) ≠ 0 := fun h0 => hq0_nd_p1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mp h0)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases legendreSym.eq_one_or_neg_one q0 hne with h | h <;> [exact Or.inr h; exact Or.inl h]
  have hsq1q0_mem : legendreSym q0 q1 ∈ ({-1, 1} : Finset ℤ) := by
    have hne : ((q1 : ℤ) : ZMod q0) ≠ 0 := fun h0 => hq0_nd_q1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q0).mp h0)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases legendreSym.eq_one_or_neg_one q0 hne with h | h <;> [exact Or.inr h; exact Or.inl h]
  have hsq1p1_mem : legendreSym p1 q1 ∈ ({-1, 1} : Finset ℤ) := by
    have hne : ((q1 : ℤ) : ZMod p1) ≠ 0 := fun h0 => hp1_nd_q1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p1).mp h0)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases legendreSym.eq_one_or_neg_one p1 hne with h | h <;> [exact Or.inr h; exact Or.inl h]
  -- Todos os símbolos em função de (sp1q0, sq1q0, sq1p1)
  have h_p2_q0 : legendreSym q0 p2 = -legendreSym q0 p1 := by
    have hsq := leg_sq_eq_one hq0_nd_p1
    linear_combination legendreSym q0 p1 * hs_mul - legendreSym q0 p2 * hsq
  have h_q2_q0 : legendreSym q0 q2 = -legendreSym q0 q1 := by
    have hsq := leg_sq_eq_one hq0_nd_q1
    linear_combination legendreSym q0 q1 * hr_q0_mul - legendreSym q0 q2 * hsq
  have h_q0_p1 := rec_mod8 hp12 hq2 (p1 % 8) (q0 % 8) rfl rfl
  have h_q0_p2 : legendreSym p2 q0 = (if ((p1 % 8 * 5) % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * (-legendreSym q0 p1) := by
    rw [rec_mod8 hp22 hq2 ((p1 % 8 * 5) % 8) (q0 % 8) hp28_eq rfl, h_p2_q0]
  have h_q0_q1 := rec_mod8 h12 hq2 (q1 % 8) (q0 % 8) rfl rfl
  have h_q0_q2 : legendreSym q2 q0 = (if ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) % 4 = 3 ∧ (q0 % 8) % 4 = 3 then -1 else 1) * (-legendreSym q0 q1) := by
    rw [rec_mod8 h22 hq2 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) (q0 % 8) hq28_eq rfl, h_q2_q0]
  have h_q2_p1 : legendreSym p1 q2 = chi8 (p1 % 8) * legendreSym p1 q0 * legendreSym p1 q1 := by
    have hprod : legendreSym p1 q1 * legendreSym p1 q2 = chi8 (p1 % 8) * legendreSym p1 q0 := by
      rw [← legendreSym.mul]
      have h1 : legendreSym p1 ((q1 : ℤ) * q2) = legendreSym p1 (2 * (q0 : ℤ)) := by
        apply leg_congr
        have hmod : (q1 : ZMod p1) * (q2 : ZMod p1) = (p1 : ZMod p1) * (p2 : ZMod p1) + 2 * (q0 : ZMod p1) := by
          have := congr_arg (fun k : ℕ => (k : ZMod p1)) hr; push_cast at this; exact this
        simp [hmod]
      rw [h1, legendreSym.mul, leg_two hp12]
    have hsq := leg_sq_eq_one hp1_nd_q1
    linear_combination legendreSym p1 q1 * hprod - legendreSym p1 q2 * hsq
  have h_p1_q1 : legendreSym q1 p1 = (if (p1 % 8) % 4 = 3 ∧ (q1 % 8) % 4 = 3 then -1 else 1) * legendreSym p1 q1 :=
    rec_mod8_swap h12 hp12 (q1 % 8) (p1 % 8) rfl rfl
  have h_p2_q1 : legendreSym q1 p2 = chi4 (q1 % 8) * chi8 (q1 % 8) * legendreSym q1 q0 * legendreSym q1 p1 := by
    have hprod : legendreSym q1 p1 * legendreSym q1 p2 = chi4 (q1 % 8) * chi8 (q1 % 8) * legendreSym q1 q0 := by
      rw [← legendreSym.mul]
      have h1 : legendreSym q1 ((p1 : ℤ) * p2) = legendreSym q1 ((-1) * 2 * (q0 : ℤ)) := by
        apply leg_congr
        have hmod : (q1 : ZMod q1) * (q2 : ZMod q1) = (p1 : ZMod q1) * (p2 : ZMod q1) + 2 * (q0 : ZMod q1) := by
          have := congr_arg (fun k : ℕ => (k : ZMod q1)) hr; push_cast at this; exact this
        rw [ZMod.natCast_self, zero_mul] at hmod
        push_cast; linear_combination -hmod
      rw [h1, legendreSym.mul, legendreSym.mul, leg_neg_one h12, leg_two h12]
    have hsq := leg_sq_eq_one hq1_nd_p1
    linear_combination legendreSym q1 p1 * hprod - legendreSym q1 p2 * hsq
  have h_q1_p2 := rec_mod8 hp22 h12 ((p1 % 8 * 5) % 8) (q1 % 8) hp28_eq rfl
  have h_q2_p2 : legendreSym p2 q2 = chi8 ((p1 % 8 * 5) % 8) * legendreSym p2 q0 * legendreSym p2 q1 := by
    have hprod : legendreSym p2 q1 * legendreSym p2 q2 = chi8 ((p1 % 8 * 5) % 8) * legendreSym p2 q0 := by
      rw [← legendreSym.mul]
      have h1 : legendreSym p2 ((q1 : ℤ) * q2) = legendreSym p2 (2 * (q0 : ℤ)) := by
        apply leg_congr
        have hmod : (q1 : ZMod p2) * (q2 : ZMod p2) = (p1 : ZMod p2) * (p2 : ZMod p2) + 2 * (q0 : ZMod p2) := by
          have := congr_arg (fun k : ℕ => (k : ZMod p2)) hr; push_cast at this; exact this
        simp [hmod]
      rw [h1, legendreSym.mul, leg_two hp22, hp28_eq]
    have hsq := leg_sq_eq_one hp2_nd_q1
    linear_combination legendreSym p2 q1 * hprod - legendreSym p2 q2 * hsq
  have h_p1_q2 : legendreSym q2 p1 =
      (if (p1 % 8) % 4 = 3 ∧ ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) % 4 = 3 then -1 else 1) * legendreSym p1 q2 :=
    rec_mod8_swap h22 hp12 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) (p1 % 8) hq28_eq rfl
  have h_p2_q2 : legendreSym q2 p2 =
      (if ((p1 % 8 * 5) % 8) % 4 = 3 ∧ ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) % 4 = 3 then -1 else 1) * legendreSym p2 q2 :=
    rec_mod8_swap h22 hp22 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) ((p1 % 8 * 5) % 8) hq28_eq hp28_eq
  have hpot : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ) (b : Bool),
      legendreSym ℓ (pot a b) = pot (legendreSym ℓ a) b := by
    intro ℓ _ a b; cases b <;> simp [pot]
  have heq : (Finset.univ.filter fun b : BitsEE =>
      let (m1, a, dq, dp1, dp2, dr1, dr2) := b
      let d1 : ℤ := pot (-1) m1 * pot 2 a * pot q0 dq * pot p1 dp1 * pot p2 dp2
      let d2 : ℤ := pot (-1) m1 * pot p1 dp1 * pot p2 dp2 * pot q1 dr1 * pot q2 dr2
      let u1 : ZMod 8 := potZ8 (-1) m1 * potZ8 (q0 : ZMod 8) dq * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2
      let u2 : ZMod 8 := potZ8 (-1) m1 * potZ8 (p1 : ZMod 8) dp1 * potZ8 (p2 : ZMod 8) dp2 * potZ8 (q1 : ZMod 8) dr1 * potZ8 (q2 : ZMod 8) dr2
      cond2_check ((p1 * p2 : ℕ) : ZMod 8) (q0 : ZMod 8) a u1 u2 = true ∧
      legendreSym q0 d2 = pot (legendreSym q0 (-((p1 * p2 : ℕ) : ℤ))) dq ∧
      legendreSym q1 d1 = pot (legendreSym q1 ((p1 * p2 : ℕ) : ℤ)) dr1 ∧
      legendreSym q2 d1 = pot (legendreSym q2 ((p1 * p2 : ℕ) : ℤ)) dr2 ∧
      legendreSym p1 (pot 2 a * pot q0 dq * pot q1 dr1 * pot q2 dr2) = pot (legendreSym p1 (2 * (q0 : ℤ))) dp1 ∧
      legendreSym p2 (pot 2 a * pot q0 dq * pot q1 dr1 * pot q2 dr2) = pot (legendreSym p2 (2 * (q0 : ℤ))) dp2) =
      Finset.univ.filter (fun b : BitsEE =>
        passEE (q0 % 8) (p1 % 8) (q1 % 8) (legendreSym q0 p1) (legendreSym q0 q1) (legendreSym p1 q1) b = true) := by
    ext ⟨m1, a, dq, dp1, dp2, dr1, dr2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, passEE, Bool.and_eq_true, decide_eq_true_eq]
    rw [hn_z8, hq_z8, hp1_z8, hp2_z8, hq1_z8, hq2_z8]
    have h_neg_q0 := leg_neg_one hq2
    have h_neg_q1 := leg_neg_one h12
    have h_two_q1 := leg_two h12
    have h_neg_q2 : legendreSym q2 (-1) = chi4 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) := by
      rw [leg_neg_one h22, hq28_eq]
    have h_two_q2 : legendreSym q2 2 = chi8 ((q1 % 8 * ((5 + 2 * (q0 % 8)) % 8)) % 8) := by
      rw [leg_two h22, hq28_eq]
    have h_two_p1 := leg_two hp12
    have h_two_p2 : legendreSym p2 2 = chi8 ((p1 % 8 * 5) % 8) := by rw [leg_two hp22, hp28_eq]
    have hmn : legendreSym q0 (-((p1 * p2 : ℕ) : ℤ)) = chi4 (q0 % 8) * (-1) := by
      rw [show (-((p1 * p2 : ℕ) : ℤ)) = (-1) * ((p1 * p2 : ℕ) : ℤ) by ring, legendreSym.mul, h_neg_q0, hs]
    have hnq1 : legendreSym q1 ((p1 * p2 : ℕ) : ℤ) = legendreSym q1 p1 * legendreSym q1 p2 := by
      push_cast; rw [legendreSym.mul]
    have hnq2 : legendreSym q2 ((p1 * p2 : ℕ) : ℤ) = legendreSym q2 p1 * legendreSym q2 p2 := by
      push_cast; rw [legendreSym.mul]
    simp only [legendreSym.mul, hpot, h_neg_q0, h_p2_q0, h_q2_q0, hmn,
      h_neg_q1, h_two_q1, hnq1, h_neg_q2, h_two_q2, hnq2, h_two_p1, h_two_p2,
      h_p1_q2, h_p2_q2, h_q2_p1, h_q2_p2, h_q1_p2, h_p2_q1, h_p1_q1,
      h_q0_p1, h_q0_p2, h_q0_q1, h_q0_q2]
    tauto
  dsimp only
  rw [heq]
  exact cardEE_four_or_sixteen (q0 % 8) hq8_mem (p1 % 8) hp18_mem (q1 % 8) hq18_mem
    _ hsp1q0_mem _ hsq1q0_mem _ hsq1p1_mem

end CaseEE

/-! ## 6. Identidade exata de redução de Selmer na meia-família engrossada -/

/-- **Identidade exata de redução na meia-família engrossada:**
    Para qualquer conjunto finito `S` e função `fSel : α → ℕ` que satisfaz a rigidez `(4, 8, 8, {4, 16})`
    conforme os predicados `isP1` (`n` primo) e `isP2` (`r = n + 2q₀` primo), vale identicamente:
      `∑ x ∈ S, fSel x + 8 * #PP = 4 * #S + 4 * #P1 + 4 * #P2 + 12 * #EE₁₆`. -/
theorem identidade_sel2_engrossada {α : Type*} [DecidableEq α]
    (S : Finset α) (isP1 isP2 : α → Prop) [DecidablePred isP1] [DecidablePred isP2]
    (fSel : α → ℕ)
    (hPP : ∀ x ∈ S, isP1 x → isP2 x → fSel x = 4)
    (hPE : ∀ x ∈ S, isP1 x → ¬ isP2 x → fSel x = 8)
    (hEP : ∀ x ∈ S, ¬ isP1 x → isP2 x → fSel x = 8)
    (hEE : ∀ x ∈ S, ¬ isP1 x → ¬ isP2 x → fSel x = 4 ∨ fSel x = 16) :
    (∑ x ∈ S, fSel x) + 8 * (S.filter fun x => isP1 x ∧ isP2 x).card =
      4 * S.card + 4 * (S.filter isP1).card + 4 * (S.filter isP2).card +
      12 * (S.filter fun x => ¬ isP1 x ∧ ¬ isP2 x ∧ fSel x = 16).card := by
  have hpoint : ∀ x ∈ S,
      fSel x + 8 * (if isP1 x ∧ isP2 x then 1 else 0) =
      4 + 4 * (if isP1 x then 1 else 0) + 4 * (if isP2 x then 1 else 0) +
      12 * (if ¬ isP1 x ∧ ¬ isP2 x ∧ fSel x = 16 then 1 else 0) := by
    intro x hx
    by_cases h1 : isP1 x <;> by_cases h2 : isP2 x
    · have hf := hPP x hx h1 h2; simp [h1, h2, hf]
    · have hf := hPE x hx h1 h2; simp [h1, h2, hf]
    · have hf := hEP x hx h1 h2; simp [h1, h2, hf]
    · rcases hEE x hx h1 h2 with hf | hf <;> simp [h1, h2, hf]
  have hsum := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_boole, Nat.cast_id] at hsum
  simpa [mul_comm 4 S.card] using hsum

end RigidezEngrossadaQuatroTipos

#print axioms RigidezEngrossadaQuatroTipos.rigidez_engrossada_PP
#print axioms RigidezEngrossadaQuatroTipos.rigidez_engrossada_PE
#print axioms RigidezEngrossadaQuatroTipos.rigidez_engrossada_EP
#print axioms RigidezEngrossadaQuatroTipos.rigidez_engrossada_EE
#print axioms RigidezEngrossadaQuatroTipos.identidade_sel2_engrossada
