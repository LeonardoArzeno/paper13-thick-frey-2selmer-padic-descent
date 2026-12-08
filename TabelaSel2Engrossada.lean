/-
# A tabela de Sel₂ da família engrossada com três primos (04/12/2026)

Curva: E^(p,q): y² = x(x − p)(x + 2q), com p, q e r = p + 2q primos ímpares
(Estratégia 4 do Paper 9, E^(n,h) com n = p, h = q).

O QUE ESTE ARQUIVO PROVA

Um elemento do grupo ⟨−1, 2, p, q, r⟩ módulo quadrados é o vetor dos cinco expoentes (`Elem`).
Um par (d₁, d₂) está em `Sel p q r` quando passa nas cinco condições locais escritas abaixo
(`condInf`, `condP`, `condQ`, `condR`, `cond2`), que usam símbolos de Legendre e classes módulo 8.

  * `tabela_de_Sel2` : para TODOS os primos ímpares p, q com r = p + 2q primo,
        (Sel p q r).card = tabela (p % 8) (q % 8) (legendreSym q p).
  * `simb_eq`        : todos os símbolos de Legendre entre −1, 2, p, q, r saem de p mod 8, q mod 8
                       e do único símbolo s = (p/q) (reciprocidade quadrática).
  * `torcao_em_Sel`  : as imagens dos três pontos de 2-torção estão em `Sel p q r`.
  * `ponto_2adico`   : o terceiro gerador da condição em 2 vem de um ponto: com x₀ = 8m,
                       m ≡ −p(q + 4) (mod 8), vale x₀(x₀ − p)(x₀ + 2q) = 16·(8k + 1).
  * `paridade_troca`, `oito_classes`, `Sel_le_oito`, `classe_cinco` : leituras da tabela.
  * `fatia_dos_gemeos`   : no mesmo sistema com q = 1 (curva dos gêmeos, r = p + 2), a contagem é
                           8, 8, 4, 16 para p ≡ 1, 3, 5, 7 (mod 8).
  * `engrossado_e_fatia` : um trio com q ≡ 1 (mod 8) e (p/q) = −1 tem a mesma contagem que um par de
                           gêmeos na mesma classe de p; com (p/q) = +1 tem o dobro.
  * `estrategia4_engrossada` : SE há trios primos arbitrariamente grandes numa das oito classes
                           (hipótese `TriosPrimos`, que é literatura: método do círculo), ENTÃO há trios
                           arbitrariamente grandes com contagem ≤ 8.
  * `engrossado_fino`    : o mesmo com q ≤ p^{1/4} (hipótese `TriosFinos`, literatura: Matomäki–Radziwiłł–Tao),
                           com a contagem igual ao valor da tabela.

O QUE NÃO ESTÁ AQUI

Que as cinco condições são exatamente as imagens locais de E(ℚ_v)/2E(ℚ_v). Essa parte está em papel
(derivação no RELATORIO desta pasta) e foi conferida por cálculo: em 47.337 trios primos (p, q < 4000)
as condições deste arquivo dão as mesmas imagens locais que a busca direta de pontos locais, nos cinco
lugares, sem exceção (`confere_formulas.py`). Não há curva elíptica nem número p-ádico neste arquivo.

COMO COMPILAR
  na pasta do Mathlib local:
    lake env lean C:/Users/Leo/Desktop/rieman/engrossamento_tres_primos/TabelaSel2Engrossada.lean
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

namespace EngrossamentoTresPrimos

/-! ## 1. Elementos e condições locais -/

/-- Expoentes (módulo 2) de −1, 2, p, q, r num elemento de ⟨−1, 2, p, q, r⟩ módulo quadrados. -/
structure Elem where
  m1 : Bool
  d2 : Bool
  dp : Bool
  dq : Bool
  dr : Bool
deriving DecidableEq, Fintype

/-- `a` elevado a um expoente booleano. -/
def pot {M : Type} [One M] (a : M) : Bool → M
  | true => a
  | false => 1

@[simp] theorem pot_true {M : Type} [One M] (a : M) : pot a true = a := rfl
@[simp] theorem pot_false {M : Type} [One M] (a : M) : pot a false = 1 := rfl

/-- Parte do elemento fora de p: (−1)^{m1} · 2^{d2} · q^{dq} · r^{dr}. -/
def foraP (q r : ℕ) (x : Elem) : ℤ :=
  pot (-1 : ℤ) x.m1 * pot (2 : ℤ) x.d2 * pot (q : ℤ) x.dq * pot (r : ℤ) x.dr

/-- Parte do elemento fora de q. -/
def foraQ (p r : ℕ) (x : Elem) : ℤ :=
  pot (-1 : ℤ) x.m1 * pot (2 : ℤ) x.d2 * pot (p : ℤ) x.dp * pot (r : ℤ) x.dr

/-- Parte do elemento fora de r. -/
def foraR (p q : ℕ) (x : Elem) : ℤ :=
  pot (-1 : ℤ) x.m1 * pot (2 : ℤ) x.d2 * pot (p : ℤ) x.dp * pot (q : ℤ) x.dq

/-- Unidade 2-ádica do elemento módulo 8: (−1)^{m1} · p^{dp} · q^{dq} · r^{dr}. -/
def u8 (p q r : ℕ) (x : Elem) : ZMod 8 :=
  pot (-1 : ZMod 8) x.m1 * pot (p : ZMod 8) x.dp * pot (q : ZMod 8) x.dq * pot (r : ZMod 8) x.dr

/-- Lugar real: d₁ e d₂ têm o mesmo sinal. -/
def condInf (x y : Elem) : Prop := x.m1 = y.m1

/-- Lugar p (p divide a raiz dupla 0 ≡ p): mesma valorização em d₁ e d₂, e o símbolo do produto das
partes fora de p é (2q/p)^v. -/
def condP (p q r : ℕ) [Fact p.Prime] (x y : Elem) : Prop :=
  x.dp = y.dp ∧
    legendreSym p (foraP q r x * foraP q r y) = pot (legendreSym p (2 * (q : ℤ))) x.dp

/-- Lugar q: q não divide d₂, e (d₂/q) = (−p/q)^{v_q(d₁)}. -/
def condQ (p q r : ℕ) [Fact q.Prime] (x y : Elem) : Prop :=
  y.dq = false ∧ legendreSym q (foraQ p r y) = pot (legendreSym q (-(p : ℤ))) x.dq

/-- Lugar r: r não divide d₁, e (d₁/r) = (p/r)^{v_r(d₂)}. -/
def condR (p q r : ℕ) [Fact r.Prime] (x y : Elem) : Prop :=
  x.dr = false ∧ legendreSym r (foraR p q x) = pot (legendreSym r (p : ℤ)) y.dr

/-- Lugar 2: a classe de (d₁, d₂) está no grupo gerado por (−2pq, −p), (p, pr) e (5, 1). -/
def cond2 (p q r : ℕ) (x y : Elem) : Prop :=
  y.d2 = false ∧ ∃ β γ : Bool,
    u8 p q r y = pot (-(p : ZMod 8)) x.d2 * pot ((p : ZMod 8) * (r : ZMod 8)) β ∧
    u8 p q r x =
      pot (-((p : ZMod 8) * (q : ZMod 8))) x.d2 * pot (p : ZMod 8) β * pot (5 : ZMod 8) γ

open Classical in
/-- Os pares (d₁, d₂) que passam nas cinco condições locais. -/
noncomputable def Sel (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] :
    Finset (Elem × Elem) :=
  Finset.univ.filter fun xy =>
    condInf xy.1 xy.2 ∧ condP p q r xy.1 xy.2 ∧ condQ p q r xy.1 xy.2 ∧
      condR p q r xy.1 xy.2 ∧ cond2 p q r xy.1 xy.2

/-- A tabela medida em 47.337 trios: |Sel₂| por (p mod 8, q mod 8, s = (p/q)). -/
def tabela (pm qm : ℕ) (s : ℤ) : ℕ :=
  if pm = 1 then (if s = 1 then 16 else 8)
  else if pm = 5 then (if s = 1 then 8 else 4)
  else if pm = 3 then
    (if qm = 1 ∨ qm = 5 then (if s = 1 then 16 else 8) else (if s = 1 then 8 else 4))
  else (if qm = 1 ∨ qm = 5 then (if s = 1 then 32 else 16) else (if s = 1 then 4 else 8))

/-! ## 2. A mesma contagem escrita só com os valores dos símbolos -/

/-- Os doze símbolos de Legendre e as três classes módulo 8. -/
@[ext] structure Simb where
  Ap : ℤ
  Bp : ℤ
  Cpq : ℤ
  Cpr : ℤ
  Aq : ℤ
  Bq : ℤ
  Cqp : ℤ
  Cqr : ℤ
  Ar : ℤ
  Br : ℤ
  Crp : ℤ
  Crq : ℤ
  p8 : ZMod 8
  q8 : ZMod 8
  r8 : ZMod 8

/-- Símbolo em p da parte fora de p. -/
def Simb.sp (S : Simb) (x : Elem) : ℤ :=
  pot S.Ap x.m1 * pot S.Bp x.d2 * pot S.Cpq x.dq * pot S.Cpr x.dr

/-- Símbolo em q da parte fora de q. -/
def Simb.sq (S : Simb) (x : Elem) : ℤ :=
  pot S.Aq x.m1 * pot S.Bq x.d2 * pot S.Cqp x.dp * pot S.Cqr x.dr

/-- Símbolo em r da parte fora de r. -/
def Simb.sr (S : Simb) (x : Elem) : ℤ :=
  pot S.Ar x.m1 * pot S.Br x.d2 * pot S.Crp x.dp * pot S.Crq x.dq

/-- Unidade módulo 8. -/
def Simb.u (S : Simb) (x : Elem) : ZMod 8 :=
  pot (-1 : ZMod 8) x.m1 * pot S.p8 x.dp * pot S.q8 x.dq * pot S.r8 x.dr

/-- As cinco condições, escritas com os valores dos símbolos. -/
def Simb.ok (S : Simb) (x y : Elem) : Prop :=
  x.m1 = y.m1 ∧
  (x.dp = y.dp ∧ S.sp x * S.sp y = pot (S.Bp * S.Cpq) x.dp) ∧
  (y.dq = false ∧ S.sq y = pot (S.Aq * S.Cqp) x.dq) ∧
  (x.dr = false ∧ S.sr x = pot S.Crp y.dr) ∧
  (y.d2 = false ∧ ∃ β γ : Bool,
    S.u y = pot (-S.p8) x.d2 * pot (S.p8 * S.r8) β ∧
    S.u x = pot (-(S.p8 * S.q8)) x.d2 * pot S.p8 β * pot (5 : ZMod 8) γ)

instance (S : Simb) (x y : Elem) : Decidable (S.ok x y) := by
  unfold Simb.ok; infer_instance

/-- Os pares que passam, dados os valores dos símbolos. -/
def Simb.sel (S : Simb) : Finset (Elem × Elem) :=
  Finset.univ.filter fun xy => S.ok xy.1 xy.2

/-- Os símbolos verdadeiros de um trio de primos. -/
noncomputable def simbReal (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] : Simb where
  Ap := legendreSym p (-1)
  Bp := legendreSym p 2
  Cpq := legendreSym p q
  Cpr := legendreSym p r
  Aq := legendreSym q (-1)
  Bq := legendreSym q 2
  Cqp := legendreSym q p
  Cqr := legendreSym q r
  Ar := legendreSym r (-1)
  Br := legendreSym r 2
  Crp := legendreSym r p
  Crq := legendreSym r q
  p8 := p
  q8 := q
  r8 := r

section Ponte

variable {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

theorem sp_real (x : Elem) : legendreSym p (foraP q r x) = (simbReal p q r).sp x := by
  obtain ⟨m1, d2, dp, dq, dr⟩ := x
  cases m1 <;> cases d2 <;> cases dq <;> cases dr <;>
    simp only [foraP, Simb.sp, simbReal, pot_true, pot_false, legendreSym.mul, legendreSym.at_one,
      one_mul, mul_one]

theorem sq_real (x : Elem) : legendreSym q (foraQ p r x) = (simbReal p q r).sq x := by
  obtain ⟨m1, d2, dp, dq, dr⟩ := x
  cases m1 <;> cases d2 <;> cases dp <;> cases dr <;>
    simp only [foraQ, Simb.sq, simbReal, pot_true, pot_false, legendreSym.mul, legendreSym.at_one,
      one_mul, mul_one]

theorem sr_real (x : Elem) : legendreSym r (foraR p q x) = (simbReal p q r).sr x := by
  obtain ⟨m1, d2, dp, dq, dr⟩ := x
  cases m1 <;> cases d2 <;> cases dp <;> cases dq <;>
    simp only [foraR, Simb.sr, simbReal, pot_true, pot_false, legendreSym.mul, legendreSym.at_one,
      one_mul, mul_one]

theorem condP_iff (x y : Elem) :
    condP p q r x y ↔ (x.dp = y.dp ∧ (simbReal p q r).sp x * (simbReal p q r).sp y =
      pot ((simbReal p q r).Bp * (simbReal p q r).Cpq) x.dp) := by
  unfold condP
  rw [legendreSym.mul p (foraP q r x) (foraP q r y), sp_real x, sp_real y,
    legendreSym.mul p 2 (q : ℤ)]
  rfl

theorem condQ_iff (x y : Elem) :
    condQ p q r x y ↔ (y.dq = false ∧ (simbReal p q r).sq y =
      pot ((simbReal p q r).Aq * (simbReal p q r).Cqp) x.dq) := by
  have hneg : legendreSym q (-(p : ℤ)) = legendreSym q (-1) * legendreSym q (p : ℤ) := by
    rw [← legendreSym.mul, neg_one_mul]
  unfold condQ
  rw [sq_real y, hneg]
  rfl

theorem condR_iff (x y : Elem) :
    condR p q r x y ↔ (x.dr = false ∧ (simbReal p q r).sr x = pot (simbReal p q r).Crp y.dr) := by
  unfold condR
  rw [sr_real x]
  rfl

/-- `Sel` é a contagem pelos símbolos verdadeiros. -/
theorem sel_eq : Sel p q r = (simbReal p q r).sel := by
  ext ⟨x, y⟩
  simp only [Sel, Simb.sel, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [condP_iff, condQ_iff, condR_iff]
  rfl

end Ponte

/-! ## 3. Os símbolos saem de p mod 8, q mod 8 e s = (p/q) -/

/-- (−1/n) para n ímpar, pela classe módulo 4. -/
def chi4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

/-- (2/n) para n ímpar, pela classe módulo 8. -/
def chi8 (n : ℕ) : ℤ := if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

/-- O sinal da reciprocidade quadrática. -/
def eps (m n : ℕ) : ℤ := if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1

/-- r módulo 8, a partir de p e q módulo 8. -/
def rmod (pm qm : ℕ) : ℕ := (pm + 2 * qm) % 8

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

/-- Os símbolos, calculados só com p mod 8, q mod 8 e s = (p/q). -/
def simbTab (pm qm : ℕ) (s : ℤ) : Simb where
  Ap := chi4 pm
  Bp := chi8 pm
  Cpq := s * eps pm qm
  Cpr := chi8 pm * (s * eps pm qm)
  Aq := chi4 qm
  Bq := chi8 qm
  Cqp := s
  Cqr := s
  Ar := chi4 (rmod pm qm)
  Br := chi8 (rmod pm qm)
  Crp := chi4 (rmod pm qm) * chi8 (rmod pm qm) * (s * eps (rmod pm qm) qm)
  Crq := s * eps (rmod pm qm) qm
  p8 := (pm : ZMod 8)
  q8 := (qm : ZMod 8)
  r8 := (rmod pm qm : ZMod 8)

/-- **Redução dos símbolos.** Num trio de primos ímpares (p, q, r = p + 2q), todos os símbolos de
Legendre entre −1, 2, p, q, r saem de p mod 8, q mod 8 e de s = (p/q). -/
theorem simb_eq {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q) :
    simbReal p q r = simbTab (p % 8) (q % 8) (legendreSym q p) := by
  have hpge := (Fact.out : p.Prime).two_le
  have hqge := (Fact.out : q.Prime).two_le
  have hr2 : r ≠ 2 := by omega
  have hrm : r % 8 = rmod (p % 8) (q % 8) := by unfold rmod; omega
  -- r ≡ p (mod q)
  have hqr : legendreSym q r = legendreSym q p := by
    apply leg_congr
    subst hr
    push_cast
    simp
  -- r ≡ 2q (mod p)
  have hpr : legendreSym p r = legendreSym p 2 * legendreSym p q := by
    rw [← legendreSym.mul]
    apply leg_congr
    subst hr
    push_cast
    simp
  -- p ≡ −2q (mod r)
  have hrp : legendreSym r p = legendreSym r (-1) * legendreSym r 2 * legendreSym r q := by
    rw [← legendreSym.mul, ← legendreSym.mul]
    apply leg_congr
    have h0 : ((p + 2 * q : ℕ) : ZMod r) = 0 := by
      rw [← hr]; exact ZMod.natCast_self r
    push_cast at h0 ⊢
    linear_combination h0
  have hpq := recip (p := p) (q := q) hp2 hq2
  have hrq := recip (p := r) (q := q) hr2 hq2
  rw [hqr, hrm] at hrq
  apply Simb.ext
  · show legendreSym p (-1) = chi4 (p % 8)
    exact leg_menos_um hp2
  · show legendreSym p 2 = chi8 (p % 8)
    exact leg_dois hp2
  · show legendreSym p q = legendreSym q p * eps (p % 8) (q % 8)
    exact hpq
  · show legendreSym p r = chi8 (p % 8) * (legendreSym q p * eps (p % 8) (q % 8))
    rw [hpr, leg_dois hp2, hpq]
  · show legendreSym q (-1) = chi4 (q % 8)
    exact leg_menos_um hq2
  · show legendreSym q 2 = chi8 (q % 8)
    exact leg_dois hq2
  · rfl
  · show legendreSym q r = legendreSym q p
    exact hqr
  · show legendreSym r (-1) = chi4 (rmod (p % 8) (q % 8))
    rw [leg_menos_um hr2, hrm]
  · show legendreSym r 2 = chi8 (rmod (p % 8) (q % 8))
    rw [leg_dois hr2, hrm]
  · show legendreSym r p = chi4 (rmod (p % 8) (q % 8)) * chi8 (rmod (p % 8) (q % 8)) *
        (legendreSym q p * eps (rmod (p % 8) (q % 8)) (q % 8))
    rw [hrp, leg_menos_um hr2, leg_dois hr2, hrq, hrm]
  · show legendreSym r q = legendreSym q p * eps (rmod (p % 8) (q % 8)) (q % 8)
    exact hrq
  · show (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8)
    exact (ZMod.natCast_mod p 8).symm
  · show (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8)
    exact (ZMod.natCast_mod q 8).symm
  · show (r : ZMod 8) = ((rmod (p % 8) (q % 8) : ℕ) : ZMod 8)
    rw [← hrm]
    exact (ZMod.natCast_mod r 8).symm

/-! ## 4. A contagem nas 32 casas -/

/-- Nas 32 casas (p mod 8, q mod 8, s), a contagem dá a tabela. -/
theorem conta (pm qm : ℕ) (s : ℤ) (hp : pm = 1 ∨ pm = 3 ∨ pm = 5 ∨ pm = 7)
    (hq : qm = 1 ∨ qm = 3 ∨ qm = 5 ∨ qm = 7) (hs : s = 1 ∨ s = -1) :
    (simbTab pm qm s).sel.card = tabela pm qm s := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> decide +kernel

/-! ## 5. O teorema -/

theorem classe_impar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
  omega

section Teorema

variable {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

omit [Fact q.Prime] in
/-- Se p + 2q é primo, então p ≠ q (senão r = 3p). -/
theorem p_ne_q (hr : r = p + 2 * q) : p ≠ q := by
  intro h
  subst h
  have h3 : 3 ∣ r := ⟨p, by omega⟩
  have hr3 : 3 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : r.Prime)).mp h3
  have hp := (Fact.out : p.Prime).two_le
  omega

omit [Fact r.Prime] in
/-- s = (p/q) vale 1 ou −1. -/
theorem s_unidade (hpq : p ≠ q) : legendreSym q p = 1 ∨ legendreSym q p = -1 := by
  apply legendreSym.eq_one_or_neg_one
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h1 : q ∣ p := Int.natCast_dvd_natCast.mp h0
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h1).symm

/-- **A tabela.** Para todos os primos ímpares p, q com r = p + 2q primo, o número de pares (d₁, d₂)
que passam nas cinco condições locais é o valor da tabela em (p mod 8, q mod 8, (p/q)). -/
theorem tabela_de_Sel2 (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q) :
    (Sel p q r).card = tabela (p % 8) (q % 8) (legendreSym q p) := by
  rw [sel_eq, simb_eq hp2 hq2 hr]
  exact conta _ _ _ (classe_impar hp2) (classe_impar hq2) (s_unidade (p_ne_q hr))

end Teorema

/-! ### As imagens da 2-torção -/

/-- Imagem de (0, 0): (d₁, d₂) = (−2pq, −p). -/
def T1 : Elem × Elem := (⟨true, true, true, true, false⟩, ⟨true, false, true, false, false⟩)

/-- Imagem de (p, 0): (d₁, d₂) = (p, pr). -/
def T2 : Elem × Elem := (⟨false, false, true, false, false⟩, ⟨false, false, true, false, true⟩)

/-- Imagem de (−2q, 0): (d₁, d₂) = (−2q, −r). -/
def T3 : Elem × Elem := (⟨true, true, false, true, false⟩, ⟨true, false, false, false, true⟩)

theorem torcao_abs (pm qm : ℕ) (s : ℤ) (hp : pm = 1 ∨ pm = 3 ∨ pm = 5 ∨ pm = 7)
    (hq : qm = 1 ∨ qm = 3 ∨ qm = 5 ∨ qm = 7) (hs : s = 1 ∨ s = -1) :
    (simbTab pm qm s).ok T1.1 T1.2 ∧ (simbTab pm qm s).ok T2.1 T2.2 ∧
      (simbTab pm qm s).ok T3.1 T3.2 := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> decide +kernel

/-- As imagens dos três pontos de 2-torção passam nas cinco condições, em todo trio de primos. -/
theorem torcao_em_Sel {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q) :
    T1 ∈ Sel p q r ∧ T2 ∈ Sel p q r ∧ T3 ∈ Sel p q r := by
  rw [sel_eq, simb_eq hp2 hq2 hr]
  simp only [Simb.sel, Finset.mem_filter, Finset.mem_univ, true_and]
  exact torcao_abs _ _ _ (classe_impar hp2) (classe_impar hq2) (s_unidade (p_ne_q hr))

/-! ### O terceiro gerador em 2 vem de um ponto -/

theorem impar_quadrado (p : ℤ) (hp : p % 2 = 1) : (p : ZMod 8) * (p : ZMod 8) = 1 := by
  have hc : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hc with h | h | h | h
  · have e : (p : ZMod 8) = ((1 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff' p 1 8).mpr (by push_cast; omega)
    rw [e]; decide
  · have e : (p : ZMod 8) = ((3 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff' p 3 8).mpr (by push_cast; omega)
    rw [e]; decide
  · have e : (p : ZMod 8) = ((5 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff' p 5 8).mpr (by push_cast; omega)
    rw [e]; decide
  · have e : (p : ZMod 8) = ((7 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff' p 7 8).mpr (by push_cast; omega)
    rw [e]; decide

/-- Com x₀ = 8m e m ≡ −p(q + 4) (mod 8), p e q ímpares, o valor x₀(x₀ − p)(x₀ + 2q) é 16·(8k + 1):
valorização par e unidade ≡ 1 (mod 8), a forma dos quadrados de ℚ₂. A classe desse ponto,
(x₀, x₀ − p) = (2·(−p(q+4)), −p), somada à de (0, 0), dá o gerador (5, 1) de `cond2`. -/
theorem ponto_2adico (p q m : ℤ) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hm : m % 8 = (-(p * (q + 4))) % 8) :
    ∃ k : ℤ, (8 * m) * (8 * m - p) * (8 * m + 2 * q) = 16 * (8 * k + 1) := by
  have key : ∀ P Q M : ZMod 8, P * P = 1 → Q * Q = 1 → M = -(P * (Q + 4)) →
      M * (8 * M - P) * (4 * M + Q) = 1 := by decide
  have hM : (m : ZMod 8) = -((p : ZMod 8) * ((q : ZMod 8) + 4)) := by
    have h := (ZMod.intCast_eq_intCast_iff' m (-(p * (q + 4))) 8).mpr (by push_cast; exact hm)
    push_cast at h
    exact h
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = m * (8 * m - p) * (4 * m + q) := ⟨_, rfl⟩
  have h1 : ((E : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := by
    rw [hE]
    push_cast
    exact key _ _ _ (impar_quadrado p hp) (impar_quadrado q hq) hM
  have h2 := (ZMod.intCast_eq_intCast_iff' E 1 8).mp h1
  push_cast at h2
  have hEq : (8 * m) * (8 * m - p) * (8 * m + 2 * q) = 16 * E := by rw [hE]; ring
  refine ⟨E / 8, ?_⟩
  rw [hEq]
  omega

/-! ### Leituras da tabela -/

/-- A paridade troca com s: um dos dois valores é o dobro do outro. -/
theorem paridade_troca (pm qm : ℕ) :
    tabela pm qm 1 = 2 * tabela pm qm (-1) ∨ 2 * tabela pm qm 1 = tabela pm qm (-1) := by
  norm_num [tabela]
  split_ifs <;> norm_num

/-- Em oito classes o valor é no máximo 8, para os dois sinais de s. -/
theorem oito_classes {pm qm : ℕ} {s : ℤ}
    (h : pm = 5 ∨ ((pm = 3 ∨ pm = 7) ∧ (qm = 3 ∨ qm = 7))) : tabela pm qm s ≤ 8 := by
  rcases h with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp only [tabela] <;> split_ifs <;> omega

/-- Nas oito classes, todo trio de primos tem no máximo 8 pares. -/
theorem Sel_le_oito {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q)
    (h : p % 8 = 5 ∨ ((p % 8 = 3 ∨ p % 8 = 7) ∧ (q % 8 = 3 ∨ q % 8 = 7))) :
    (Sel p q r).card ≤ 8 := by
  rw [tabela_de_Sel2 hp2 hq2 hr]
  exact oito_classes h

/-- Na classe p ≡ 5 (mod 8) o valor é 8 ou 4, decidido por s. -/
theorem classe_cinco {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q) (h5 : p % 8 = 5) :
    (Sel p q r).card = if legendreSym q p = 1 then 8 else 4 := by
  rw [tabela_de_Sel2 hp2 hq2 hr, h5]
  simp [tabela]

/-! ## 6. A fatia dos gêmeos: o mesmo sistema com q = 1

Curva y² = x(x − p)(x + 2), r = p + 2. O gerador q some (dq = false nos dois elementos) e não há lugar q.
As condições em p, r e 2 são as de cima com o número 1 no lugar de q. -/

open Classical in
/-- Os pares da fatia q = 1. -/
noncomputable def SelGem (p r : ℕ) [Fact p.Prime] [Fact r.Prime] : Finset (Elem × Elem) :=
  Finset.univ.filter fun xy =>
    xy.1.dq = false ∧ xy.2.dq = false ∧ condInf xy.1 xy.2 ∧ condP p 1 r xy.1 xy.2 ∧
      condR p 1 r xy.1 xy.2 ∧ cond2 p 1 r xy.1 xy.2

/-- A tabela da fatia (Paper 9): 8, 8, 4, 16 para p ≡ 1, 3, 5, 7 (mod 8). -/
def tabelaGem (pm : ℕ) : ℕ := if pm = 5 then 4 else if pm = 7 then 16 else 8

/-- Símbolos verdadeiros da fatia; os de q valem 1. -/
noncomputable def simbGemReal (p r : ℕ) [Fact p.Prime] [Fact r.Prime] : Simb where
  Ap := legendreSym p (-1)
  Bp := legendreSym p 2
  Cpq := 1
  Cpr := legendreSym p r
  Aq := 1
  Bq := 1
  Cqp := 1
  Cqr := 1
  Ar := legendreSym r (-1)
  Br := legendreSym r 2
  Crp := legendreSym r p
  Crq := 1
  p8 := p
  q8 := ((1 : ℕ) : ZMod 8)
  r8 := r

/-- Símbolos da fatia, só com p mod 8. -/
def simbGem (pm : ℕ) : Simb where
  Ap := chi4 pm
  Bp := chi8 pm
  Cpq := 1
  Cpr := chi8 pm
  Aq := 1
  Bq := 1
  Cqp := 1
  Cqr := 1
  Ar := chi4 (rmod pm 1)
  Br := chi8 (rmod pm 1)
  Crp := chi4 (rmod pm 1) * chi8 (rmod pm 1)
  Crq := 1
  p8 := (pm : ZMod 8)
  q8 := ((1 : ℕ) : ZMod 8)
  r8 := (rmod pm 1 : ZMod 8)

theorem pot_um (b : Bool) : pot (1 : ℤ) b = 1 := by cases b <;> rfl

section Fatia

variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime]

theorem gsp_real (x : Elem) : legendreSym p (foraP 1 r x) = (simbGemReal p r).sp x := by
  obtain ⟨m1, d2, dp, dq, dr⟩ := x
  cases m1 <;> cases d2 <;> cases dq <;> cases dr <;>
    simp only [foraP, Simb.sp, simbGemReal, pot_true, pot_false, legendreSym.mul,
      legendreSym.at_one, Nat.cast_one, one_mul, mul_one]

theorem gsr_real (x : Elem) : legendreSym r (foraR p 1 x) = (simbGemReal p r).sr x := by
  obtain ⟨m1, d2, dp, dq, dr⟩ := x
  cases m1 <;> cases d2 <;> cases dp <;> cases dq <;>
    simp only [foraR, Simb.sr, simbGemReal, pot_true, pot_false, legendreSym.mul,
      legendreSym.at_one, Nat.cast_one, one_mul, mul_one]

theorem gsq_um (y : Elem) : (simbGemReal p r).sq y = 1 := by
  simp only [Simb.sq, simbGemReal, pot_um, mul_one]

theorem gcondP_iff (x y : Elem) :
    condP p 1 r x y ↔ (x.dp = y.dp ∧ (simbGemReal p r).sp x * (simbGemReal p r).sp y =
      pot ((simbGemReal p r).Bp * (simbGemReal p r).Cpq) x.dp) := by
  unfold condP
  rw [legendreSym.mul p (foraP 1 r x) (foraP 1 r y), gsp_real x, gsp_real y,
    legendreSym.mul p 2 ((1 : ℕ) : ℤ), Nat.cast_one, legendreSym.at_one]
  rfl

theorem gcondR_iff (x y : Elem) :
    condR p 1 r x y ↔ (x.dr = false ∧ (simbGemReal p r).sr x = pot (simbGemReal p r).Crp y.dr) := by
  unfold condR
  rw [gsr_real x]
  rfl

/-- A fatia é o sistema dos símbolos com q = 1, restrito a dq = false. -/
theorem selGem_eq :
    SelGem p r = (simbGemReal p r).sel.filter fun xy => xy.1.dq = false := by
  ext ⟨x, y⟩
  simp only [SelGem, Simb.sel, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [gcondP_iff, gcondR_iff]
  constructor
  · rintro ⟨hx, hy, h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, ⟨hy, ?_⟩, h3, h4⟩, hx⟩
    rw [gsq_um, hx]
    rfl
  · rintro ⟨⟨h1, h2, ⟨hy, -⟩, h3, h4⟩, hx⟩
    exact ⟨hx, hy, h1, h2, h3, h4⟩

/-- Na fatia, todos os símbolos saem de p mod 8. -/
theorem simbGem_eq (hp2 : p ≠ 2) (hr : r = p + 2) : simbGemReal p r = simbGem (p % 8) := by
  have hpge := (Fact.out : p.Prime).two_le
  have hr2 : r ≠ 2 := by omega
  have hrm : r % 8 = rmod (p % 8) 1 := by unfold rmod; omega
  -- r ≡ 2 (mod p)
  have hpr : legendreSym p r = legendreSym p 2 := by
    apply leg_congr
    subst hr
    push_cast
    simp
  -- p ≡ −2 (mod r)
  have hrp : legendreSym r p = legendreSym r (-1) * legendreSym r 2 := by
    rw [← legendreSym.mul]
    apply leg_congr
    have h0 : ((p + 2 : ℕ) : ZMod r) = 0 := by
      rw [← hr]; exact ZMod.natCast_self r
    push_cast at h0 ⊢
    linear_combination h0
  apply Simb.ext
  · show legendreSym p (-1) = chi4 (p % 8)
    exact leg_menos_um hp2
  · show legendreSym p 2 = chi8 (p % 8)
    exact leg_dois hp2
  · rfl
  · show legendreSym p r = chi8 (p % 8)
    rw [hpr, leg_dois hp2]
  · rfl
  · rfl
  · rfl
  · rfl
  · show legendreSym r (-1) = chi4 (rmod (p % 8) 1)
    rw [leg_menos_um hr2, hrm]
  · show legendreSym r 2 = chi8 (rmod (p % 8) 1)
    rw [leg_dois hr2, hrm]
  · show legendreSym r p = chi4 (rmod (p % 8) 1) * chi8 (rmod (p % 8) 1)
    rw [hrp, leg_menos_um hr2, leg_dois hr2, hrm]
  · rfl
  · show (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8)
    exact (ZMod.natCast_mod p 8).symm
  · rfl
  · show (r : ZMod 8) = ((rmod (p % 8) 1 : ℕ) : ZMod 8)
    rw [← hrm]
    exact (ZMod.natCast_mod r 8).symm

end Fatia

theorem contaGem (pm : ℕ) (hp : pm = 1 ∨ pm = 3 ∨ pm = 5 ∨ pm = 7) :
    ((simbGem pm).sel.filter fun xy => xy.1.dq = false).card = tabelaGem pm := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **A fatia dos gêmeos.** Para p e p + 2 primos, a contagem é 8, 8, 4, 16 conforme p mod 8. -/
theorem fatia_dos_gemeos {p r : ℕ} [Fact p.Prime] [Fact r.Prime] (hp2 : p ≠ 2) (hr : r = p + 2) :
    (SelGem p r).card = tabelaGem (p % 8) := by
  rw [selGem_eq, simbGem_eq hp2 hr]
  exact contaGem _ (classe_impar hp2)

/-- A fatia dentro da tabela: na coluna q ≡ 1 (mod 8), s = −1 dá o valor da fatia e s = +1 dá o dobro. -/
theorem fatia_na_tabela (pm : ℕ) (hp : pm = 1 ∨ pm = 3 ∨ pm = 5 ∨ pm = 7) :
    tabela pm 1 (-1) = tabelaGem pm ∧ tabela pm 1 1 = 2 * tabelaGem pm := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- Um trio engrossado com q ≡ 1 (mod 8) e (p/q) = −1 tem a mesma contagem que qualquer par de gêmeos
na mesma classe de p módulo 8; com (p/q) = +1 tem o dobro. -/
theorem engrossado_e_fatia {p q r p' r' : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Fact p'.Prime] [Fact r'.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : r = p + 2 * q)
    (hp2' : p' ≠ 2) (hr' : r' = p' + 2) (hq1 : q % 8 = 1) (hpp : p' % 8 = p % 8) :
    (legendreSym q p = -1 → (Sel p q r).card = (SelGem p' r').card) ∧
    (legendreSym q p = 1 → (Sel p q r).card = 2 * (SelGem p' r').card) := by
  rw [tabela_de_Sel2 hp2 hq2 hr, fatia_dos_gemeos hp2' hr', hq1, hpp]
  have h := fatia_na_tabela (p % 8) (classe_impar hp2)
  constructor
  · intro hs; rw [hs]; exact h.1
  · intro hs; rw [hs]; exact h.2

/-! ## 7. A Estratégia 4 no sistema engrossado

As duas hipóteses desta seção (`TriosPrimos`, `TriosFinos`) são enunciados de LITERATURA sobre a existência
de trios primos. Não são provadas aqui. O que o Lean prova é a montagem: dado o trio, a contagem. -/

/-- LITERATURA (método do círculo para três primos numa equação linear, com congruências; é o caso de
complexidade 1 de Green–Tao, "Linear equations in primes"): há trios primos (p, q, p + 2q) com p
arbitrariamente grande, p ≡ a e q ≡ b (mod 8). -/
def TriosPrimos (a b : ℕ) : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧ (p + 2 * q).Prime ∧ p % 8 = a ∧ q % 8 = b

/-- **A Estratégia 4 fechada em dois parâmetros.** Em cada uma das oito classes, a hipótese de literatura
dá trios primos com p arbitrariamente grande cuja contagem é no máximo 8. -/
theorem estrategia4_engrossada {a b : ℕ}
    (hab : (a = 5 ∧ (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7)) ∨ ((a = 3 ∨ a = 7) ∧ (b = 3 ∨ b = 7)))
    (h : TriosPrimos a b) (N : ℕ) :
    ∃ p q : ℕ, ∃ (_ : Fact p.Prime) (_ : Fact q.Prime) (_ : Fact (p + 2 * q).Prime),
      N < p ∧ p % 8 = a ∧ q % 8 = b ∧ (Sel p q (p + 2 * q)).card ≤ 8 := by
  obtain ⟨p, q, hNp, hp, hq, hr, hpa, hqb⟩ := h N
  have hp2 : p ≠ 2 := by
    rcases hab with ⟨ha, _⟩ | ⟨ha | ha, _⟩ <;> omega
  have hq2 : q ≠ 2 := by
    rcases hab with ⟨_, hb | hb | hb | hb⟩ | ⟨_, hb | hb⟩ <;> omega
  have hclasse : p % 8 = 5 ∨ ((p % 8 = 3 ∨ p % 8 = 7) ∧ (q % 8 = 3 ∨ q % 8 = 7)) := by
    rw [hpa, hqb]
    rcases hab with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, hb⟩
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  haveI := Fact.mk hr
  exact ⟨p, q, ⟨hp⟩, ⟨hq⟩, ⟨hr⟩, hNp, hpa, hqb, Sel_le_oito hp2 hq2 rfl hclasse⟩

/-- A tabela nunca passa de 32. -/
theorem tabela_le_32 (pm qm : ℕ) (s : ℤ) : tabela pm qm s ≤ 32 := by
  simp only [tabela]
  split_ifs <;> omega

/-- LITERATURA (Matomäki–Radziwiłł–Tao, arXiv 1707.01315, Teorema 1.3(i), com H = X^{1/4} > X^{8/33};
a passagem de "quase todo deslocamento h" para "algum h = 2q com q primo ímpar" é dedução minha, de uma
linha): há trios primos (p, q, p + 2q) com p arbitrariamente grande e q ≤ p^{1/4}. -/
def TriosFinos : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ q ^ 4 ≤ p ∧ p.Prime ∧ q.Prime ∧ q ≠ 2 ∧ (p + 2 * q).Prime

/-- **O engrossado fino.** Com q ≤ p^{1/4} a contagem continua sendo o valor da tabela (e ≤ 32). -/
theorem engrossado_fino (h : TriosFinos) (N : ℕ) :
    ∃ p q : ℕ, ∃ (_ : Fact p.Prime) (_ : Fact q.Prime) (_ : Fact (p + 2 * q).Prime),
      N < p ∧ q ^ 4 ≤ p ∧
        (Sel p q (p + 2 * q)).card = tabela (p % 8) (q % 8) (legendreSym q p) ∧
        (Sel p q (p + 2 * q)).card ≤ 32 := by
  obtain ⟨p, q, hNp, hq4, hp, hq, hq2, hr⟩ := h (max N 2)
  have hp2 : p ≠ 2 := by
    have := le_max_right N 2
    omega
  have hN : N < p := lt_of_le_of_lt (le_max_left N 2) hNp
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  haveI := Fact.mk hr
  have ht := tabela_de_Sel2 hp2 hq2 (rfl : p + 2 * q = p + 2 * q)
  exact ⟨p, q, ⟨hp⟩, ⟨hq⟩, ⟨hr⟩, hN, hq4, ht, by rw [ht]; exact tabela_le_32 _ _ _⟩

end EngrossamentoTresPrimos

#print axioms EngrossamentoTresPrimos.estrategia4_engrossada
#print axioms EngrossamentoTresPrimos.engrossado_fino

#print axioms EngrossamentoTresPrimos.tabela_de_Sel2
#print axioms EngrossamentoTresPrimos.torcao_em_Sel
#print axioms EngrossamentoTresPrimos.ponto_2adico
#print axioms EngrossamentoTresPrimos.fatia_dos_gemeos
#print axioms EngrossamentoTresPrimos.engrossado_e_fatia
