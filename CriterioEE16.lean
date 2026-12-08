/-
# O critério de EE₁₆ na classe n ≡ 5 (mod 8)  (04/12/2026)

Pedido do Leo: "prove o critério de EE₁₆ em lean".

O OBJETO é o `LocalSel2` de `costura_adelica/DescidaLocalSel2Frey.lean`, importado como módulo e sem
alteração: os elementos ((S₁, S₂), (sgn, a₁, a₃)), S₁ ⊆ fatores de n, S₂ ⊆ fatores de n + 2, que passam na
condição em ℝ × ℚ₂ da classe 5 e nas condições de símbolo em cada primo ímpar.

O QUE ESTÁ PROVADO AQUI
  Para primos p₁ ≠ p₂, q₁ ≠ q₂ com p₁p₂ ≡ 5 (mod 8) e p₁p₂ + 2 = q₁q₂ (o tipo EE da família do Paper 9):
  * `localSel2_EE_card` : se q₁ ≡ 1 ou 3 (mod 8), então
        (LocalSel2 {p₁, p₂} {q₁, q₂}).card = 16 se (q₁/p₁) = +1, e = 4 se (q₁/p₁) = −1.
    (`legendreSym p₁ q₁` é o símbolo (q₁/p₁).)
  * `localSel2_EE_sixteen_iff` : nas mesmas hipóteses, contagem = 16 ⟺ (q₁/p₁) = +1.
  * `simbolo_nos_dois_fatores` : nas mesmas hipóteses, (q₁/p₂) = (q₁/p₁).
  * `um_fator_e_do_tipo` : exatamente um dos dois fatores de n + 2 é ≡ 1 ou 3 (mod 8).
  * `localSel2_EE_card_four_or_sixteen` : sem escolher o fator, a contagem é 4 ou 16.
  * `concreteLocalSel2Card_EE` : o mesmo critério para `concreteLocalSel2Card n`, n = p₁p₂, n + 2 = q₁q₂.
  * `identidade_sel2` : num conjunto finito S de n ≡ 5 (mod 8), com n e n + 2 livres de quadrados e com
        no máximo dois fatores primos,
          Σ |LocalSel2(n)| + 8·#PP = 4·#S + 4·#{n primo} + 4·#{n + 2 primo} + 12·#EE₁₆,
        EE₁₆ = os n de S com n e n + 2 compostos e contagem 16. (No arquivo original havia a desigualdade.)

O QUE O ARQUIVO CONTA
  As soluções das condições de símbolo de `LocalSel2`. A comparação com as imagens locais da curva
  E^(n): y² = x(x − n)(x + 2) é por cálculo, fora deste arquivo: em 5.050 pares EE (X = 2·10⁷) o valor dado
  pelo símbolo é igual ao do instrumento de imagens locais (`ee16_criterio.py`, `previsoes_ee16.md`).

COMO A PROVA ANDA
  1. Os 16 pares (S₁, S₂) viram quatro bits (`Quad`); a contagem de `LocalSel2` é a contagem dos `Quad`
     que passam em quatro igualdades de símbolos (`card_real`, `ponte`).
  2. Todos os símbolos saem das classes módulo 8 e de s = (q₁/p₁) (`dados_eq`): q₁q₂ ≡ 2 módulo cada p,
     p₁p₂ ≡ −2 módulo cada q, e a reciprocidade quadrática.
  3. Nas 16 casas (classes, s) a contagem é feita pelo núcleo do Lean (`conta`).

COMO COMPILAR
  1. gerar o módulo do arquivo original (uma vez), na pasta do Mathlib local:
       lake env lean --root=C:/Users/Leo/Desktop/rieman/costura_adelica
            -o C:/Users/Leo/Desktop/rieman/barreira_b/modulos/DescidaLocalSel2Frey.olean
            C:/Users/Leo/Desktop/rieman/costura_adelica/DescidaLocalSel2Frey.lean
  2. com LEAN_PATH acrescido de C:\Users\Leo\Desktop\rieman\barreira_b\modulos:
       lake env lean C:/Users/Leo/Desktop/rieman/barreira_b/CriterioEE16.lean
-/
import DescidaLocalSel2Frey

open scoped BigOperators
open DescidaLocalSel2Frey

namespace CriterioEE16

/-! ## 1. Um subconjunto de um par é dois bits -/

/-- Os quatro bits: (e₁, e₂) escolhem S₁ ⊆ {p₁, p₂}; (f₁, f₂) escolhem S₂ ⊆ {q₁, q₂}. -/
structure Quad where
  e1 : Bool
  e2 : Bool
  f1 : Bool
  f2 : Bool
deriving DecidableEq, Fintype

/-- a^e para e ∈ {0, 1}. -/
def pot {M : Type} [One M] (a : M) : Bool → M
  | true => a
  | false => 1

@[simp] theorem pot_true {M : Type} [One M] (a : M) : pot a true = a := rfl
@[simp] theorem pot_false {M : Type} [One M] (a : M) : pot a false = 1 := rfl

/-- {a} ou ∅. -/
def parte (a : ℕ) : Bool → Finset ℕ
  | true => {a}
  | false => ∅

@[simp] theorem parte_true (a : ℕ) : parte a true = {a} := rfl
@[simp] theorem parte_false (a : ℕ) : parte a false = ∅ := rfl

/-- O subconjunto de {a, b} escolhido por dois bits. -/
def sub (a b : ℕ) (e f : Bool) : Finset ℕ := parte a e ∪ parte b f

/-- O produto do subconjunto. -/
def val (a b : ℕ) (e f : Bool) : ℕ := pot a e * pot b f

theorem prod_sub {a b : ℕ} (hab : a ≠ b) (e f : Bool) : ∏ x ∈ sub a b e f, x = val a b e f := by
  cases e <;> cases f
  · simp [sub, val]
  · simp [sub, val]
  · simp [sub, val]
  · rw [sub, val, parte_true, parte_true, pot_true, pot_true,
      Finset.prod_union (Finset.disjoint_singleton.mpr hab), Finset.prod_singleton,
      Finset.prod_singleton]

theorem sub_subset (a b : ℕ) (e f : Bool) : sub a b e f ⊆ {a, b} := by
  intro x hx
  rw [sub, Finset.mem_union] at hx
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases hx with h | h
  · left
    cases e
    · simp at h
    · simpa using h
  · right
    cases f
    · simp at h
    · simpa using h

theorem mem_sub_left {a b : ℕ} (hab : a ≠ b) (e f : Bool) : a ∈ sub a b e f ↔ e = true := by
  cases e <;> cases f <;> simp [sub, hab]

theorem mem_sub_right {a b : ℕ} (hab : a ≠ b) (e f : Bool) : b ∈ sub a b e f ↔ f = true := by
  cases e <;> cases f <;> simp [sub, hab.symm]

theorem sub_of_subset {a b : ℕ} {S : Finset ℕ} (hS : S ⊆ {a, b}) :
    sub a b (decide (a ∈ S)) (decide (b ∈ S)) = S := by
  ext x
  constructor
  · intro hx
    rw [sub, Finset.mem_union] at hx
    rcases hx with h | h
    · by_cases ha : a ∈ S
      · simp [ha] at h
        rw [h]
        exact ha
      · simp [ha] at h
    · by_cases hb : b ∈ S
      · simp [hb] at h
        rw [h]
        exact hb
      · simp [hb] at h
  · intro hx
    have h := hS hx
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rw [sub, Finset.mem_union]
    rcases h with h | h
    · left
      rw [h] at hx ⊢
      simp [hx]
    · right
      rw [h] at hx ⊢
      simp [hx]

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem val_mod8 (a b : ℕ) (e f : Bool) : val a b e f % 8 = val (a % 8) (b % 8) e f % 8 := by
  cases e <;> cases f <;> simp only [val, pot_true, pot_false, one_mul, mul_one, Nat.mod_mod]
  exact Nat.mul_mod a b 8

theorem dvd_val_left {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (e f : Bool) :
    a ∣ val a b e f ↔ e = true := by
  cases e <;> cases f <;> simp only [val, pot_true, pot_false, one_mul, mul_one]
  · exact ⟨fun h => absurd (Nat.dvd_one.mp h) ha.ne_one, fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨fun h => absurd ((Nat.prime_dvd_prime_iff_eq ha hb).mp h) hab,
      fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨fun _ => trivial, fun _ => dvd_rfl⟩
  · exact ⟨fun _ => trivial, fun _ => dvd_mul_right a b⟩

theorem dvd_val_right {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (e f : Bool) :
    b ∣ val a b e f ↔ f = true := by
  cases e <;> cases f <;> simp only [val, pot_true, pot_false, one_mul, mul_one]
  · exact ⟨fun h => absurd (Nat.dvd_one.mp h) hb.ne_one, fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨fun _ => trivial, fun _ => dvd_rfl⟩
  · exact ⟨fun h => absurd ((Nat.prime_dvd_prime_iff_eq hb ha).mp h) hab.symm,
      fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨fun _ => trivial, fun _ => dvd_mul_left b a⟩

/-! ## 2. As condições dos primos ímpares, em símbolos -/

theorem dvd_fator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : Bool) (u : ℕ) :
    p ∣ (if a then 2 else 1) * u ↔ p ∣ u := by
  rw [hp.dvd_mul]
  constructor
  · rintro (h | h)
    · exfalso
      cases a
      · have h1 : p ∣ 1 := h
        exact hp.ne_one (Nat.dvd_one.mp h1)
      · have h2 : p ∣ 2 := h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact h
  · exact Or.inr

theorem dvd_mkD1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (sgn a : Bool) (u : ℕ) :
    (p : ℤ) ∣ mkD1 sgn a u ↔ p ∣ u := by
  have hna : (mkD1 sgn a u).natAbs = (if a then 2 else 1) * u := by
    unfold mkD1
    cases sgn <;> cases a <;> simp [Int.natAbs_mul]
  rw [Int.natCast_dvd, hna, dvd_fator hp hp2]

theorem dvd_mkD3 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (a : Bool) (w : ℕ) :
    (q : ℤ) ∣ mkD3 a w ↔ q ∣ w := by
  have hna : (mkD3 a w).natAbs = (if a then 2 else 1) * w := by
    unfold mkD3
    cases a <;> simp [Int.natAbs_mul]
  rw [Int.natCast_dvd, hna, dvd_fator hq hq2]

theorem leg_pot {p : ℕ} [Fact p.Prime] (a : ℕ) (e : Bool) :
    legendreSym p ((pot a e : ℕ) : ℤ) = pot (legendreSym p (a : ℤ)) e := by
  cases e
  · simp [legendreSym.at_one]
  · simp

theorem leg_val {p : ℕ} [Fact p.Prime] (a b : ℕ) (e f : Bool) :
    legendreSym p ((val a b e f : ℕ) : ℤ) = pot (legendreSym p a) e * pot (legendreSym p b) f := by
  unfold val
  rw [Nat.cast_mul, legendreSym.mul, leg_pot, leg_pot]

theorem leg_se_dois {p : ℕ} [Fact p.Prime] (a : Bool) :
    legendreSym p (if a then (2 : ℤ) else 1) = pot (legendreSym p 2) a := by
  cases a
  · simp [legendreSym.at_one]
  · simp

theorem leg_se_sinal {q : ℕ} [Fact q.Prime] (sgn : Bool) :
    legendreSym q (if sgn then (1 : ℤ) else -1) = pot (legendreSym q (-1)) (!sgn) := by
  cases sgn
  · simp
  · simp [legendreSym.at_one]

theorem leg_mkD3 {p : ℕ} [Fact p.Prime] (a : Bool) (q1 q2 : ℕ) (f1 f2 : Bool) :
    legendreSym p (mkD3 a (val q1 q2 f1 f2)) =
      pot (legendreSym p 2) a * (pot (legendreSym p q1) f1 * pot (legendreSym p q2) f2) := by
  unfold mkD3
  rw [legendreSym.mul, leg_se_dois, leg_val]

theorem leg_mkD1 {q : ℕ} [Fact q.Prime] (sgn a : Bool) (p1 p2 : ℕ) (e1 e2 : Bool) :
    legendreSym q (mkD1 sgn a (val p1 p2 e1 e2)) =
      pot (legendreSym q (-1)) (!sgn) * pot (legendreSym q 2) a *
        (pot (legendreSym q p1) e1 * pot (legendreSym q p2) e2) := by
  unfold mkD1
  rw [legendreSym.mul, legendreSym.mul, leg_se_sinal, leg_se_dois, leg_val]

theorem oddN_iff {p : ℕ} [Fact p.Prime] {d1 d3 : ℤ} {t : Bool} (h : (p : ℤ) ∣ d1 ↔ t = true) :
    oddSolvableN d1 d3 p ↔ pot (legendreSym p 2) t * legendreSym p d3 = 1 := by
  rw [oddSolvableN_iff_legendre]
  cases t
  · have hn : ¬ (p : ℤ) ∣ d1 := fun hd => Bool.false_ne_true (h.mp hd)
    rw [if_neg hn, pot_false, one_mul]
  · rw [if_pos (h.mpr rfl), pot_true, legendreSym.mul]

theorem oddN2_iff {q : ℕ} [Fact q.Prime] {d1 d3 : ℤ} {t : Bool} (h : (q : ℤ) ∣ d3 ↔ t = true) :
    oddSolvableN2 d1 d3 q ↔
      pot (legendreSym q (-1) * legendreSym q 2) t * legendreSym q d1 = 1 := by
  rw [oddSolvableN2_iff_legendre]
  cases t
  · have hn : ¬ (q : ℤ) ∣ d3 := fun hd => Bool.false_ne_true (h.mp hd)
    rw [if_neg hn, pot_false, one_mul]
  · have h2 : (-2 : ℤ) * d1 = -1 * 2 * d1 := by ring
    rw [if_pos (h.mpr rfl), pot_true, h2, legendreSym.mul, legendreSym.mul]

/-- A condição num primo p que divide n. -/
theorem condN_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (sgn a : Bool) (u q1 q2 : ℕ)
    (f1 f2 t : Bool) (ht : p ∣ u ↔ t = true) :
    oddSolvableN (mkD1 sgn a u) (mkD3 a (val q1 q2 f1 f2)) p ↔
      pot (legendreSym p 2) t *
        (pot (legendreSym p 2) a * (pot (legendreSym p q1) f1 * pot (legendreSym p q2) f2)) = 1 := by
  rw [oddN_iff ((dvd_mkD1 Fact.out hp2 sgn a u).trans ht), leg_mkD3]

/-- A condição num primo q que divide n + 2. -/
theorem condN2_iff {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (sgn a : Bool) (w p1 p2 : ℕ)
    (e1 e2 t : Bool) (ht : q ∣ w ↔ t = true) :
    oddSolvableN2 (mkD1 sgn a (val p1 p2 e1 e2)) (mkD3 a w) q ↔
      pot (legendreSym q (-1) * legendreSym q 2) t *
        (pot (legendreSym q (-1)) (!sgn) * pot (legendreSym q 2) a *
          (pot (legendreSym q p1) e1 * pot (legendreSym q p2) e2)) = 1 := by
  rw [oddN2_iff ((dvd_mkD3 Fact.out hq2 a w).trans ht), leg_mkD1]

/-! ## 3. Os dados abstratos e a contagem abstrata -/

/-- As classes módulo 8 e os símbolos de que as condições dependem. -/
@[ext] structure Dados where
  P1 : ℕ
  P2 : ℕ
  Q1 : ℕ
  Q2 : ℕ
  /-- (2/p₁) -/
  dP1 : ℤ
  /-- (2/p₂) -/
  dP2 : ℤ
  /-- (−1/q₁) -/
  mQ1 : ℤ
  /-- (2/q₁) -/
  dQ1 : ℤ
  /-- (−1/q₂) -/
  mQ2 : ℤ
  /-- (2/q₂) -/
  dQ2 : ℤ
  /-- (q₁/p₁) -/
  x11 : ℤ
  /-- (q₂/p₁) -/
  x12 : ℤ
  /-- (q₁/p₂) -/
  x21 : ℤ
  /-- (q₂/p₂) -/
  x22 : ℤ
  /-- (p₁/q₁) -/
  y11 : ℤ
  /-- (p₁/q₂) -/
  y12 : ℤ
  /-- (p₂/q₁) -/
  y21 : ℤ
  /-- (p₂/q₂) -/
  y22 : ℤ

/-- O sinal forçado em ℚ₂. -/
def Dados.sg (D : Dados) (b : Quad) : Bool :=
  q2Sign (val D.P1 D.P2 b.e1 b.e2) (val D.Q1 D.Q2 b.f1 b.f2)

/-- O expoente de 2 forçado em ℚ₂. -/
def Dados.ex (D : Dados) (b : Quad) : Bool :=
  q2Exp2 (val D.P1 D.P2 b.e1 b.e2) (val D.Q1 D.Q2 b.f1 b.f2)

/-- As quatro condições, em símbolos. -/
def Dados.ok (D : Dados) (b : Quad) : Prop :=
  (pot D.dP1 b.e1 * (pot D.dP1 (D.ex b) * (pot D.x11 b.f1 * pot D.x12 b.f2)) = 1 ∧
   pot D.dP2 b.e2 * (pot D.dP2 (D.ex b) * (pot D.x21 b.f1 * pot D.x22 b.f2)) = 1) ∧
  (pot (D.mQ1 * D.dQ1) b.f1 *
      (pot D.mQ1 (!D.sg b) * pot D.dQ1 (D.ex b) * (pot D.y11 b.e1 * pot D.y21 b.e2)) = 1 ∧
   pot (D.mQ2 * D.dQ2) b.f2 *
      (pot D.mQ2 (!D.sg b) * pot D.dQ2 (D.ex b) * (pot D.y12 b.e1 * pot D.y22 b.e2)) = 1)

instance (D : Dados) (b : Quad) : Decidable (D.ok b) := by
  unfold Dados.ok
  infer_instance

/-- Os bits que passam. -/
def Dados.sel (D : Dados) : Finset Quad := Finset.univ.filter (fun b => D.ok b)

/-- Os dados de quatro primos. -/
noncomputable def dadosReal (p1 p2 q1 q2 : ℕ) [Fact p1.Prime] [Fact p2.Prime] [Fact q1.Prime]
    [Fact q2.Prime] : Dados where
  P1 := p1 % 8
  P2 := p2 % 8
  Q1 := q1 % 8
  Q2 := q2 % 8
  dP1 := legendreSym p1 2
  dP2 := legendreSym p2 2
  mQ1 := legendreSym q1 (-1)
  dQ1 := legendreSym q1 2
  mQ2 := legendreSym q2 (-1)
  dQ2 := legendreSym q2 2
  x11 := legendreSym p1 q1
  x12 := legendreSym p1 q2
  x21 := legendreSym p2 q1
  x22 := legendreSym p2 q2
  y11 := legendreSym q1 p1
  y12 := legendreSym q2 p1
  y21 := legendreSym q1 p2
  y22 := legendreSym q2 p2

/-- As condições reais dos quatro primos, para um par (u, w) dado. -/
def condReal (p1 p2 q1 q2 u w : ℕ) : Prop :=
  (oddSolvableN (mkD1 (q2Sign u w) (q2Exp2 u w) u) (mkD3 (q2Exp2 u w) w) p1 ∧
   oddSolvableN (mkD1 (q2Sign u w) (q2Exp2 u w) u) (mkD3 (q2Exp2 u w) w) p2) ∧
  (oddSolvableN2 (mkD1 (q2Sign u w) (q2Exp2 u w) u) (mkD3 (q2Exp2 u w) w) q1 ∧
   oddSolvableN2 (mkD1 (q2Sign u w) (q2Exp2 u w) u) (mkD3 (q2Exp2 u w) w) q2)

theorem isSplit_congr {m m' : ℕ} (h : m % 8 = m' % 8) : isSplitMod8 m = isSplitMod8 m' := by
  unfold isSplitMod8
  rw [h]

theorem q2Sign_congr {u u' w w' : ℕ} (hu : u % 8 = u' % 8) (hw : w % 8 = w' % 8) :
    q2Sign u w = q2Sign u' w' := by
  unfold q2Sign
  rw [isSplit_congr hu, isSplit_congr hw]

theorem q2Exp2_congr {u u' w w' : ℕ} (hu : u % 8 = u' % 8) (hw : w % 8 = w' % 8) :
    q2Exp2 u w = q2Exp2 u' w' := by
  have h4 : u % 4 = u' % 4 := by omega
  unfold q2Exp2
  rw [q2Sign_congr hu hw, h4]

/-- **A ponte.** As condições reais no par (u, w) dos bits b são as condições em símbolos. -/
theorem ponte {p1 p2 q1 q2 : ℕ} [Fact p1.Prime] [Fact p2.Prime] [Fact q1.Prime] [Fact q2.Prime]
    (hp1 : p1 ≠ 2) (hp2 : p2 ≠ 2) (hq1 : q1 ≠ 2) (hq2 : q2 ≠ 2) (hnp : p1 ≠ p2) (hnq : q1 ≠ q2)
    (b : Quad) :
    condReal p1 p2 q1 q2 (val p1 p2 b.e1 b.e2) (val q1 q2 b.f1 b.f2) ↔
      (dadosReal p1 p2 q1 q2).ok b := by
  have hs : q2Sign (val p1 p2 b.e1 b.e2) (val q1 q2 b.f1 b.f2) = (dadosReal p1 p2 q1 q2).sg b :=
    q2Sign_congr (val_mod8 p1 p2 b.e1 b.e2) (val_mod8 q1 q2 b.f1 b.f2)
  have ha : q2Exp2 (val p1 p2 b.e1 b.e2) (val q1 q2 b.f1 b.f2) = (dadosReal p1 p2 q1 q2).ex b :=
    q2Exp2_congr (val_mod8 p1 p2 b.e1 b.e2) (val_mod8 q1 q2 b.f1 b.f2)
  have P1 : p1.Prime := Fact.out
  have P2 : p2.Prime := Fact.out
  have Q1 : q1.Prime := Fact.out
  have Q2 : q2.Prime := Fact.out
  unfold condReal
  refine Iff.trans (and_congr
    (and_congr
      (condN_iff hp1 _ _ (val p1 p2 b.e1 b.e2) q1 q2 b.f1 b.f2 b.e1 (dvd_val_left P1 P2 hnp b.e1 b.e2))
      (condN_iff hp2 _ _ (val p1 p2 b.e1 b.e2) q1 q2 b.f1 b.f2 b.e2 (dvd_val_right P1 P2 hnp b.e1 b.e2)))
    (and_congr
      (condN2_iff hq1 _ _ (val q1 q2 b.f1 b.f2) p1 p2 b.e1 b.e2 b.f1 (dvd_val_left Q1 Q2 hnq b.f1 b.f2))
      (condN2_iff hq2 _ _ (val q1 q2 b.f1 b.f2) p1 p2 b.e1 b.e2 b.f2
        (dvd_val_right Q1 Q2 hnq b.f1 b.f2)))) ?_
  rw [hs, ha]
  exact Iff.rfl

/-- **A contagem de `LocalSel2` é a contagem dos bits.** -/
theorem card_real {p1 p2 q1 q2 : ℕ} [Fact p1.Prime] [Fact p2.Prime] [Fact q1.Prime] [Fact q2.Prime]
    (hp1 : p1 ≠ 2) (hp2 : p2 ≠ 2) (hq1 : q1 ≠ 2) (hq2 : q2 ≠ 2) (hnp : p1 ≠ p2) (hnq : q1 ≠ q2) :
    (LocalSel2 {p1, p2} {q1, q2}).card = (dadosReal p1 p2 q1 q2).sel.card := by
  rw [localSel2_card_eq_pairs_card]
  symm
  refine Finset.card_bij (fun (b : Quad) _ => (sub p1 p2 b.e1 b.e2, sub q1 q2 b.f1 b.f2)) ?_ ?_ ?_
  · intro b hb
    have hok : (dadosReal p1 p2 q1 q2).ok b := (Finset.mem_filter.mp hb).2
    have hc := (ponte hp1 hp2 hq1 hq2 hnp hnq b).mpr hok
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨sub_subset _ _ _ _, sub_subset _ _ _ _⟩, ?_⟩
    rw [prod_sub hnp, prod_sub hnq]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact hc
  · intro b _ b' _ h
    have h' : (sub p1 p2 b.e1 b.e2, sub q1 q2 b.f1 b.f2) =
        (sub p1 p2 b'.e1 b'.e2, sub q1 q2 b'.f1 b'.f2) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    obtain ⟨e1, e2, f1, f2⟩ := b
    obtain ⟨e1', e2', f1', f2'⟩ := b'
    simp only [Quad.mk.injEq]
    simp only at h1 h2
    refine ⟨bool_ext ?_, bool_ext ?_, bool_ext ?_, bool_ext ?_⟩
    · rw [← mem_sub_left hnp e1 e2, ← mem_sub_left hnp e1' e2', h1]
    · rw [← mem_sub_right hnp e1 e2, ← mem_sub_right hnp e1' e2', h1]
    · rw [← mem_sub_left hnq f1 f2, ← mem_sub_left hnq f1' f2', h2]
    · rw [← mem_sub_right hnq f1 f2, ← mem_sub_right hnq f1' f2', h2]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hS
    obtain ⟨⟨hS1, hS2⟩, hc⟩ := hS
    have e1 := sub_of_subset hS1
    have e2 := sub_of_subset hS2
    have hu := prod_sub hnp (decide (p1 ∈ S.1)) (decide (p2 ∈ S.1))
    have hw := prod_sub hnq (decide (q1 ∈ S.2)) (decide (q2 ∈ S.2))
    rw [e1] at hu
    rw [e2] at hw
    rw [hu, hw] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hc
    refine ⟨⟨decide (p1 ∈ S.1), decide (p2 ∈ S.1), decide (q1 ∈ S.2), decide (q2 ∈ S.2)⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ponte hp1 hp2 hq1 hq2 hnp hnq ⟨_, _, _, _⟩).mp hc⟩
    · exact Prod.ext e1 e2

/-! ## 4. Os símbolos saem das classes módulo 8 e de s = (q₁/p₁) -/

/-- (−1/n) para n ímpar, pela classe módulo 4. -/
def chi4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

/-- (2/n) para n ímpar, pela classe módulo 8. -/
def chi8 (n : ℕ) : ℤ := if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

/-- O sinal da reciprocidade quadrática. -/
def eps (m n : ℕ) : ℤ := if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1

theorem eps_sq (m n : ℕ) : eps m n * eps m n = 1 := by
  unfold eps; split_ifs <;> norm_num

theorem leg_menos_um {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : legendreSym p (-1) = chi4 (p % 8) := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
  have h2 : ¬ p % 2 = 0 := by omega
  have h : p % 8 % 4 = p % 4 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four, if_neg h2]
  unfold chi4
  rw [h]

theorem leg_dois {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : legendreSym p 2 = chi8 (p % 8) := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
  have h2 : ¬ p % 2 = 0 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, if_neg h2]
  unfold chi8
  rw [Nat.mod_mod]

theorem sinal_recip (m n : ℕ) (hm : m % 2 = 1) (hn : n % 2 = 1) :
    (-1 : ℤ) ^ (m / 2 * (n / 2)) = eps (m % 8) (n % 8) := by
  unfold eps
  by_cases h : m % 4 = 3 ∧ n % 4 = 3
  · have h' : m % 8 % 4 = 3 ∧ n % 8 % 4 = 3 := by omega
    rw [if_pos h']
    have h1 : m / 2 % 2 = 1 := by omega
    have h2 : n / 2 % 2 = 1 := by omega
    exact (Odd.mul (Nat.odd_iff.mpr h1) (Nat.odd_iff.mpr h2)).neg_one_pow
  · have h' : ¬ (m % 8 % 4 = 3 ∧ n % 8 % 4 = 3) := by omega
    rw [if_neg h']
    have h0 : m / 2 % 2 = 0 ∨ n / 2 % 2 = 0 := by omega
    rcases h0 with h0 | h0
    · exact (Even.mul_right (Nat.even_iff.mpr h0) _).neg_one_pow
    · exact (Even.mul_left (Nat.even_iff.mpr h0) _).neg_one_pow

/-- Reciprocidade quadrática na forma usada aqui. -/
theorem recip {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    legendreSym p q = legendreSym q p * eps (p % 8) (q % 8) := by
  have hp1 : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
  have hq1 : q % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : q.Prime)).resolve_left hq2
  have h := legendreSym.quadratic_reciprocity' hp2 hq2
  rw [sinal_recip p q hp1 hq1] at h
  have he := eps_sq (p % 8) (q % 8)
  rw [h]
  linear_combination (-(legendreSym p q)) * he

theorem leg_congr {q : ℕ} [Fact q.Prime] {a b : ℤ} (h : (a : ZMod q) = (b : ZMod q)) :
    legendreSym q a = legendreSym q b := by
  unfold legendreSym
  rw [h]

theorem leg_unidade {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    legendreSym p q = 1 ∨ legendreSym p q = -1 := by
  apply legendreSym.eq_one_or_neg_one
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h1 : p ∣ q := Int.natCast_dvd_natCast.mp h0
  exact h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp h1)

theorem leg_quadrado {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    legendreSym p q * legendreSym p q = 1 := by
  rcases leg_unidade h with h1 | h1 <;> rw [h1] <;> norm_num

/-- Os dados, calculados só com as classes módulo 8 e s = (q₁/p₁). -/
def dadosTab (P1 P2 Q1 Q2 : ℕ) (s : ℤ) : Dados where
  P1 := P1
  P2 := P2
  Q1 := Q1
  Q2 := Q2
  dP1 := chi8 P1
  dP2 := chi8 P2
  mQ1 := chi4 Q1
  dQ1 := chi8 Q1
  mQ2 := chi4 Q2
  dQ2 := chi8 Q2
  x11 := s
  x12 := chi8 P1 * s
  x21 := chi4 Q1 * chi8 Q1 * (s * eps Q1 P1) * eps P2 Q1
  x22 := chi8 P2 * (chi4 Q1 * chi8 Q1 * (s * eps Q1 P1) * eps P2 Q1)
  y11 := s * eps Q1 P1
  y12 := chi8 P1 * s * eps Q2 P1
  y21 := chi4 Q1 * chi8 Q1 * (s * eps Q1 P1)
  y22 := chi8 P2 * (chi4 Q1 * chi8 Q1 * (s * eps Q1 P1) * eps P2 Q1) * eps Q2 P2

/-- **Redução dos símbolos.** Com p₁p₂ + 2 = q₁q₂, todos os símbolos das condições saem das classes
módulo 8 e de s = (q₁/p₁). -/
theorem dados_eq {p1 p2 q1 q2 : ℕ} [Fact p1.Prime] [Fact p2.Prime] [Fact q1.Prime] [Fact q2.Prime]
    (hp1 : p1 ≠ 2) (hp2 : p2 ≠ 2) (hq1 : q1 ≠ 2) (hq2 : q2 ≠ 2)
    (hprod : p1 * p2 + 2 = q1 * q2) (h11 : p1 ≠ q1) (h21 : p2 ≠ q1) :
    dadosReal p1 p2 q1 q2 =
      dadosTab (p1 % 8) (p2 % 8) (q1 % 8) (q2 % 8) (legendreSym p1 q1) := by
  have hcast : ∀ m : ℕ, ((p1 * p2 + 2 : ℕ) : ZMod m) = ((q1 * q2 : ℕ) : ZMod m) := fun m => by
    rw [hprod]
  -- q₁q₂ ≡ 2 (mod p₁)
  have hx1 : legendreSym p1 q1 * legendreSym p1 q2 = legendreSym p1 2 := by
    rw [← legendreSym.mul]
    apply leg_congr
    have h0 := hcast p1
    have hz : ((p1 : ℕ) : ZMod p1) = 0 := ZMod.natCast_self p1
    push_cast at h0 ⊢
    linear_combination (p2 : ZMod p1) * hz - h0
  -- q₁q₂ ≡ 2 (mod p₂)
  have hx2 : legendreSym p2 q1 * legendreSym p2 q2 = legendreSym p2 2 := by
    rw [← legendreSym.mul]
    apply leg_congr
    have h0 := hcast p2
    have hz : ((p2 : ℕ) : ZMod p2) = 0 := ZMod.natCast_self p2
    push_cast at h0 ⊢
    linear_combination (p1 : ZMod p2) * hz - h0
  -- p₁p₂ ≡ −2 (mod q₁)
  have hy1 : legendreSym q1 p1 * legendreSym q1 p2 = legendreSym q1 (-1) * legendreSym q1 2 := by
    rw [← legendreSym.mul, ← legendreSym.mul]
    apply leg_congr
    have h0 := hcast q1
    have hz : ((q1 : ℕ) : ZMod q1) = 0 := ZMod.natCast_self q1
    push_cast at h0 ⊢
    linear_combination h0 + (q2 : ZMod q1) * hz
  have s11 := leg_quadrado (p := p1) (q := q1) h11
  have t11 := leg_quadrado (p := q1) (q := p1) h11.symm
  have s21 := leg_quadrado (p := p2) (q := q1) h21
  -- os oito símbolos cruzados, em função de s = (q₁/p₁)
  have e_y11 : legendreSym q1 p1 = legendreSym p1 q1 * eps (q1 % 8) (p1 % 8) := recip hq1 hp1
  have e_x12 : legendreSym p1 q2 = chi8 (p1 % 8) * legendreSym p1 q1 := by
    rw [← leg_dois hp1]
    linear_combination (legendreSym p1 q1) * hx1 - (legendreSym p1 q2) * s11
  have e_y21 : legendreSym q1 p2 =
      chi4 (q1 % 8) * chi8 (q1 % 8) * (legendreSym p1 q1 * eps (q1 % 8) (p1 % 8)) := by
    rw [← leg_menos_um hq1, ← leg_dois hq1, ← e_y11]
    linear_combination (legendreSym q1 p1) * hy1 - (legendreSym q1 p2) * t11
  have e_x21 : legendreSym p2 q1 =
      chi4 (q1 % 8) * chi8 (q1 % 8) * (legendreSym p1 q1 * eps (q1 % 8) (p1 % 8)) *
        eps (p2 % 8) (q1 % 8) := by
    rw [recip hp2 hq1, e_y21]
  have e_x22 : legendreSym p2 q2 = chi8 (p2 % 8) *
      (chi4 (q1 % 8) * chi8 (q1 % 8) * (legendreSym p1 q1 * eps (q1 % 8) (p1 % 8)) *
        eps (p2 % 8) (q1 % 8)) := by
    rw [← e_x21, ← leg_dois hp2]
    linear_combination (legendreSym p2 q1) * hx2 - (legendreSym p2 q2) * s21
  have e_y12 : legendreSym q2 p1 = chi8 (p1 % 8) * legendreSym p1 q1 * eps (q2 % 8) (p1 % 8) := by
    rw [recip hq2 hp1, e_x12]
  have e_y22 : legendreSym q2 p2 = chi8 (p2 % 8) *
      (chi4 (q1 % 8) * chi8 (q1 % 8) * (legendreSym p1 q1 * eps (q1 % 8) (p1 % 8)) *
        eps (p2 % 8) (q1 % 8)) * eps (q2 % 8) (p2 % 8) := by
    rw [recip hq2 hp2, e_x22]
  apply Dados.ext
  · rfl
  · rfl
  · rfl
  · rfl
  · exact leg_dois hp1
  · exact leg_dois hp2
  · exact leg_menos_um hq1
  · exact leg_dois hq1
  · exact leg_menos_um hq2
  · exact leg_dois hq2
  · rfl
  · exact e_x12
  · exact e_x21
  · exact e_x22
  · exact e_y11
  · exact e_y12
  · exact e_y21
  · exact e_y22

/-! ## 5. A contagem nas 16 casas -/

/-- Nas oito casas de classes da família (com q₁ ≡ 1 ou 3) e nos dois valores de s, a contagem é
16 para s = +1 e 4 para s = −1. -/
theorem conta (P1 P2 Q1 Q2 : ℕ) (s : ℤ)
    (hP : (P1 = 1 ∧ P2 = 5) ∨ (P1 = 5 ∧ P2 = 1) ∨ (P1 = 3 ∧ P2 = 7) ∨ (P1 = 7 ∧ P2 = 3))
    (hQ : (Q1 = 1 ∧ Q2 = 7) ∨ (Q1 = 3 ∧ Q2 = 5)) (hs : s = 1 ∨ s = -1) :
    (dadosTab P1 P2 Q1 Q2 s).sel.card = if s = 1 then 16 else 4 := by
  rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;> decide +kernel

/-- Nas mesmas casas, (q₁/p₂) = (q₁/p₁). -/
theorem x21_tab (P1 P2 Q1 Q2 : ℕ) (s : ℤ)
    (hP : (P1 = 1 ∧ P2 = 5) ∨ (P1 = 5 ∧ P2 = 1) ∨ (P1 = 3 ∧ P2 = 7) ∨ (P1 = 7 ∧ P2 = 3))
    (hQ : (Q1 = 1 ∧ Q2 = 7) ∨ (Q1 = 3 ∧ Q2 = 5)) :
    (dadosTab P1 P2 Q1 Q2 s).x21 = s := by
  rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dadosTab, chi4, chi8, eps]

/-! ## 6. As classes módulo 8 da família -/

theorem classes_n {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : a * b % 8 = 5) :
    (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨ (a = 3 ∧ b = 7) ∨ (a = 7 ∧ b = 3) := by
  interval_cases a <;> interval_cases b <;> omega

theorem classes_n2 {a b : ℕ} (hb : b < 8) (ha : a = 1 ∨ a = 3) (h : a * b % 8 = 7) :
    (a = 1 ∧ b = 7) ∨ (a = 3 ∧ b = 5) := by
  rcases ha with rfl | rfl <;> interval_cases b <;> omega

/-- Num produto ≡ 7 (mod 8), exatamente um dos dois fatores é ≡ 1 ou 3 (mod 8). -/
theorem um_fator_e_do_tipo {q1 q2 : ℕ} (h : q1 * q2 % 8 = 7) :
    ((q1 % 8 = 1 ∨ q1 % 8 = 3) ∧ ¬ (q2 % 8 = 1 ∨ q2 % 8 = 3)) ∨
    ((q2 % 8 = 1 ∨ q2 % 8 = 3) ∧ ¬ (q1 % 8 = 1 ∨ q1 % 8 = 3)) := by
  rw [Nat.mul_mod] at h
  have ha : q1 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hb : q2 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize q1 % 8 = a at *
  generalize q2 % 8 = b at *
  interval_cases a <;> interval_cases b <;> omega

/-- Um primo ímpar p que divide n não é fator de n + 2. -/
theorem ne_de_produto {p q m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p * m + 2 = q * k) : p ≠ q := by
  intro hpq
  rw [← hpq] at h
  have h1 : p ∣ p * m + 2 := h ▸ dvd_mul_right p k
  have h2 : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_right p m)).mp h1
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

/-! ## 7. O teorema -/

section Teorema

variable {p1 p2 q1 q2 : ℕ} [Fact p1.Prime] [Fact p2.Prime] [Fact q1.Prime] [Fact q2.Prime]

/-- **O critério de EE₁₆.** n = p₁p₂ ≡ 5 (mod 8), n + 2 = q₁q₂, q₁ o fator ≡ 1 ou 3 (mod 8):
a contagem de `LocalSel2` é 16 se (q₁/p₁) = +1 e 4 se (q₁/p₁) = −1. -/
theorem localSel2_EE_card (hnp : p1 ≠ p2) (hnq : q1 ≠ q2) (h5 : p1 * p2 % 8 = 5)
    (hprod : p1 * p2 + 2 = q1 * q2) (hqA : q1 % 8 = 1 ∨ q1 % 8 = 3) :
    (LocalSel2 {p1, p2} {q1, q2}).card = if legendreSym p1 q1 = 1 then 16 else 4 := by
  have hp1 : p1 ≠ 2 := by
    intro h
    rw [h] at h5
    omega
  have hp2 : p2 ≠ 2 := by
    intro h
    rw [h] at h5
    omega
  have hq1 : q1 ≠ 2 := by
    intro h
    rw [h] at hqA
    omega
  have h7 : q1 * q2 % 8 = 7 := by
    rw [← hprod]
    omega
  have hq2 : q2 ≠ 2 := by
    intro h
    rw [h] at h7
    omega
  have h11 : p1 ≠ q1 := ne_de_produto (Fact.out : p1.Prime) hp1 hprod
  have h21 : p2 ≠ q1 := ne_de_produto (Fact.out : p2.Prime) hp2 (by rw [mul_comm]; exact hprod)
  have hP := classes_n (Nat.mod_lt p1 (by norm_num)) (Nat.mod_lt p2 (by norm_num))
    (by rw [← Nat.mul_mod]; exact h5)
  have hQ := classes_n2 (Nat.mod_lt q2 (by norm_num)) hqA (by rw [← Nat.mul_mod]; exact h7)
  rw [card_real hp1 hp2 hq1 hq2 hnp hnq, dados_eq hp1 hp2 hq1 hq2 hprod h11 h21]
  exact conta _ _ _ _ _ hP hQ (leg_unidade h11)

/-- Contagem = 16 ⟺ (q₁/p₁) = +1. -/
theorem localSel2_EE_sixteen_iff (hnp : p1 ≠ p2) (hnq : q1 ≠ q2) (h5 : p1 * p2 % 8 = 5)
    (hprod : p1 * p2 + 2 = q1 * q2) (hqA : q1 % 8 = 1 ∨ q1 % 8 = 3) :
    (LocalSel2 {p1, p2} {q1, q2}).card = 16 ↔ legendreSym p1 q1 = 1 := by
  rw [localSel2_EE_card hnp hnq h5 hprod hqA]
  by_cases h : legendreSym p1 q1 = 1
  · simp [h]
  · simp [h]

/-- O símbolo não depende do fator de n escolhido: (q₁/p₂) = (q₁/p₁). -/
theorem simbolo_nos_dois_fatores (h5 : p1 * p2 % 8 = 5)
    (hprod : p1 * p2 + 2 = q1 * q2) (hqA : q1 % 8 = 1 ∨ q1 % 8 = 3) :
    legendreSym p2 q1 = legendreSym p1 q1 := by
  have hp1 : p1 ≠ 2 := by
    intro h
    rw [h] at h5
    omega
  have hp2 : p2 ≠ 2 := by
    intro h
    rw [h] at h5
    omega
  have hq1 : q1 ≠ 2 := by
    intro h
    rw [h] at hqA
    omega
  have h7 : q1 * q2 % 8 = 7 := by
    rw [← hprod]
    omega
  have hq2 : q2 ≠ 2 := by
    intro h
    rw [h] at h7
    omega
  have h11 : p1 ≠ q1 := ne_de_produto (Fact.out : p1.Prime) hp1 hprod
  have h21 : p2 ≠ q1 := ne_de_produto (Fact.out : p2.Prime) hp2 (by rw [mul_comm]; exact hprod)
  have hP := classes_n (Nat.mod_lt p1 (by norm_num)) (Nat.mod_lt p2 (by norm_num))
    (by rw [← Nat.mul_mod]; exact h5)
  have hQ := classes_n2 (Nat.mod_lt q2 (by norm_num)) hqA (by rw [← Nat.mul_mod]; exact h7)
  have h := congrArg Dados.x21 (dados_eq hp1 hp2 hq1 hq2 hprod h11 h21)
  rw [x21_tab _ _ _ _ _ hP hQ] at h
  exact h

/-- **A contagem em EE é 4 ou 16**, sem escolher o fator de n + 2. -/
theorem localSel2_EE_card_four_or_sixteen (hnp : p1 ≠ p2) (hnq : q1 ≠ q2) (h5 : p1 * p2 % 8 = 5)
    (hprod : p1 * p2 + 2 = q1 * q2) :
    (LocalSel2 {p1, p2} {q1, q2}).card = 4 ∨ (LocalSel2 {p1, p2} {q1, q2}).card = 16 := by
  have h7 : q1 * q2 % 8 = 7 := by
    rw [← hprod]
    omega
  rcases um_fator_e_do_tipo h7 with ⟨hA, -⟩ | ⟨hA, -⟩
  · rw [localSel2_EE_card hnp hnq h5 hprod hA]
    by_cases h : legendreSym p1 q1 = 1
    · simp [h]
    · simp [h]
  · rw [Finset.pair_comm q1 q2,
      localSel2_EE_card hnp hnq.symm h5 (by rw [hprod, mul_comm]) hA]
    by_cases h : legendreSym p1 q2 = 1
    · simp [h]
    · simp [h]

end Teorema

/-- **Forma concreta.** n = p₁p₂ ≡ 5 (mod 8), n + 2 = q₁q₂, q₁ ≡ 1 ou 3 (mod 8):
`concreteLocalSel2Card n` é 16 se o símbolo de Jacobi (q₁/p₁) é +1 e 4 se não. -/
theorem concreteLocalSel2Card_EE (n p1 p2 q1 q2 : ℕ) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hmod : n % 8 = 5) (hnp : p1 ≠ p2) (hnq : q1 ≠ q2)
    (hn : p1 * p2 = n) (hn2 : q1 * q2 = n + 2) (hqA : q1 % 8 = 1 ∨ q1 % 8 = 3) :
    concreteLocalSel2Card n = if jacobiSym q1 p1 = 1 then 16 else 4 := by
  haveI : Fact p1.Prime := ⟨hp1⟩
  haveI : Fact p2.Prime := ⟨hp2⟩
  haveI : Fact q1.Prime := ⟨hq1⟩
  haveI : Fact q2.Prime := ⟨hq2⟩
  unfold concreteLocalSel2Card
  have hpf1 : n.primeFactors = {p1, p2} := by
    rw [← hn, Nat.primeFactors_mul hp1.ne_zero hp2.ne_zero, hp1.primeFactors, hp2.primeFactors]
    ext x; simp
  have hpf2 : (n + 2).primeFactors = {q1, q2} := by
    rw [← hn2, Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero, hq1.primeFactors, hq2.primeFactors]
    ext x; simp
  rw [hpf1, hpf2, ← jacobiSym.legendreSym.to_jacobiSym]
  exact localSel2_EE_card hnp hnq (by rw [hn]; exact hmod) (by rw [hn, hn2]) hqA

/-! ## 8. A identidade exata da soma de Selmer (Paper 9, identidade (id_sel2)) -/

/-- **Identidade exata.** Num conjunto finito S de inteiros n ≡ 5 (mod 8), com n e n + 2 livres de
quadrados e com no máximo dois fatores primos cada,
  Σ_{n ∈ S} |LocalSel2(n)| + 8·#PP = 4·#S + 4·#{n primo} + 4·#{n + 2 primo} + 12·#EE₁₆,
onde EE₁₆ são os n de S com n e n + 2 compostos e contagem 16. -/
theorem identidade_sel2 (S : Finset ℕ)
    (hS : ∀ n ∈ S, n % 8 = 5 ∧
      (∏ p ∈ n.primeFactors, p = n) ∧ (∏ q ∈ (n + 2).primeFactors, q = n + 2) ∧
      n.primeFactors.card ≤ 2 ∧ (n + 2).primeFactors.card ≤ 2) :
    ∑ n ∈ S, concreteLocalSel2Card n +
        8 * (S.filter (fun n => n.Prime ∧ (n + 2).Prime)).card =
      4 * S.card + 4 * (S.filter (fun n => n.Prime)).card +
        4 * (S.filter (fun n => (n + 2).Prime)).card +
        12 * (S.filter (fun n => ¬ n.Prime ∧ ¬ (n + 2).Prime ∧
          concreteLocalSel2Card n = 16)).card := by
  classical
  have hpoint : ∀ n ∈ S,
      concreteLocalSel2Card n + (if n.Prime ∧ (n + 2).Prime then 8 else 0) =
      4 + (if n.Prime then 4 else 0) + (if (n + 2).Prime then 4 else 0) +
        (if ¬ n.Prime ∧ ¬ (n + 2).Prime ∧ concreteLocalSel2Card n = 16 then 12 else 0) := by
    intro n hn
    rcases hS n hn with ⟨hmod, hsq1, hsq2, hc1, hc2⟩
    -- os dois fatores de n + 2, quando n + 2 não é primo
    have fat2 : ¬ (n + 2).Prime → ∃ q1 q2 : ℕ, q1 ≠ q2 ∧ q1.Prime ∧ q2.Prime ∧ q1 * q2 = n + 2 ∧
        (n + 2).primeFactors = {q1, q2} := by
      intro hq
      have hne2 : (n + 2).primeFactors.Nonempty := by rw [Nat.nonempty_primeFactors]; omega
      have hge : 2 ≤ (n + 2).primeFactors.card := by
        by_contra hlt
        have h1 : (n + 2).primeFactors.card = 1 := by
          have := Finset.Nonempty.card_pos hne2; omega
        rcases Finset.card_eq_one.mp h1 with ⟨q, hqset⟩
        have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (hqset ▸ Finset.mem_singleton_self q)
        have hqeq : q = n + 2 := by simpa [hqset] using hsq2
        exact hq (hqeq ▸ hqpr)
      have hcard : (n + 2).primeFactors.card = 2 := by omega
      rcases Finset.card_eq_two.mp hcard with ⟨q1, q2, hne, hset⟩
      have hq1 : q1.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self q1 {q2})
      have hq2 : q2.Prime :=
        Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q2))
      have hprod : q1 * q2 = n + 2 := by simpa [hset, Finset.prod_pair hne] using hsq2
      exact ⟨q1, q2, hne, hq1, hq2, hprod, hset⟩
    -- os dois fatores de n, quando n não é primo
    have fat1 : ¬ n.Prime → ∃ p1 p2 : ℕ, p1 ≠ p2 ∧ p1.Prime ∧ p2.Prime ∧ p1 * p2 = n ∧
        n.primeFactors = {p1, p2} := by
      intro hp
      have hne1 : n.primeFactors.Nonempty := by rw [Nat.nonempty_primeFactors]; omega
      have hge : 2 ≤ n.primeFactors.card := by
        by_contra hlt
        have h1 : n.primeFactors.card = 1 := by
          have := Finset.Nonempty.card_pos hne1; omega
        rcases Finset.card_eq_one.mp h1 with ⟨p, hpset⟩
        have hppr : p.Prime := Nat.prime_of_mem_primeFactors (hpset ▸ Finset.mem_singleton_self p)
        have hpeq : p = n := by simpa [hpset] using hsq1
        exact hp (hpeq ▸ hppr)
      have hcard : n.primeFactors.card = 2 := by omega
      rcases Finset.card_eq_two.mp hcard with ⟨p1, p2, hne, hset⟩
      have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self p1 {p2})
      have hp2 : p2.Prime :=
        Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))
      have hprod : p1 * p2 = n := by simpa [hset, Finset.prod_pair hne] using hsq1
      exact ⟨p1, p2, hne, hp1, hp2, hprod, hset⟩
    by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime
    · -- PP: 4 + 8 = 4 + 4 + 4
      have h4 := concreteLocalSel2Card_PP n hp hq hmod
      simp [hp, hq, h4]
    · -- PE: 8 = 4 + 4
      obtain ⟨q1, q2, hne, hq1, hq2, hprod, -⟩ := fat2 hq
      have h8 := concreteLocalSel2Card_PE n q1 q2 hp hq1 hq2 hmod hne hprod
      simp [hp, hq, h8]
    · -- EP: 8 = 4 + 4
      obtain ⟨p1, p2, hne, hp1, hp2, hprod, -⟩ := fat1 hp
      have h8 := concreteLocalSel2Card_EP n p1 p2 hp1 hp2 hq hmod hne hprod
      simp [hp, hq, h8]
    · -- EE: a contagem é 4 ou 16
      obtain ⟨p1, p2, hnp, hp1, hp2, hprod1, hset1⟩ := fat1 hp
      obtain ⟨q1, q2, hnq, hq1, hq2, hprod2, hset2⟩ := fat2 hq
      haveI : Fact p1.Prime := ⟨hp1⟩
      haveI : Fact p2.Prime := ⟨hp2⟩
      haveI : Fact q1.Prime := ⟨hq1⟩
      haveI : Fact q2.Prime := ⟨hq2⟩
      have h := localSel2_EE_card_four_or_sixteen hnp hnq (by rw [hprod1]; exact hmod)
        (by rw [hprod1, hprod2])
      have hc : concreteLocalSel2Card n = (LocalSel2 {p1, p2} {q1, q2}).card := by
        unfold concreteLocalSel2Card
        rw [hset1, hset2]
      rcases h with h | h
      · simp [hp, hq, hc, h]
      · simp [hp, hq, hc, h]
  have hsum := Finset.sum_congr (rfl : S = S) hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite] at hsum
  linarith

end CriterioEE16

#print axioms CriterioEE16.identidade_sel2
#print axioms CriterioEE16.localSel2_EE_card
#print axioms CriterioEE16.localSel2_EE_sixteen_iff
#print axioms CriterioEE16.simbolo_nos_dois_fatores
#print axioms CriterioEE16.localSel2_EE_card_four_or_sixteen
#print axioms CriterioEE16.concreteLocalSel2Card_EE
