import Arche.Lessons.First.W1Sentences.Values

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim3

/-!
Certificate for the claim `m3` of `dev.logic.sentences.values.four-cards`, stated in the section
"Can every table be said?".

The formulas and their values are those of the certificate of `logic.sentences.normal-form`:
`Basic n A` says that `A` is built from the first `n` variables with `¬`, `∧`, `∨` only. The variables
are numbered from `0`, so that `p₁, …, pₙ` of the reading are `var 0, …, var (n - 1)`.
-/

open Arche.Lessons.First.W1Sentences.Values
open Arche.Lessons.First.W1Sentences.Values.PForm

/-- `A` is a formula in the first `n` variables with `¬`, `∧`, `∨` whose table is `F`. -/
def Says (n : ℕ) (A : PForm) (F : (Fin n → Bool) → Bool) : Prop :=
  Basic n A ∧ ∀ v : ℕ → Bool, A.value v = F fun i => v i

/-- The formula `B_e = L₁ ∧ ⋯ ∧ Lₙ` of the line `e`, for `n = k + 1` variables; `Lᵢ` is `pᵢ` if
`eᵢ = 1`, and `¬ pᵢ` if `eᵢ = 0`. -/
def lineFormula {k : ℕ} (e : Fin (k + 1) → Bool) : PForm := conj k (lit e)

/-- The first construction: `B_e` joined by `∨` over the lines of a list with a first line. -/
def byLines {k : ℕ} (e : Fin (k + 1) → Bool) (l : List (Fin (k + 1) → Bool)) : PForm :=
  disj (lineFormula e) (l.map lineFormula)

/-- What is left of the table `F` if the last variable has the value `b`. -/
def rest {n : ℕ} (F : (Fin (n + 1) → Bool) → Bool) (b : Bool) : (Fin n → Bool) → Bool :=
  fun e => F (Fin.snoc e b)

/-- `(pₙ ∧ A₁) ∨ (¬ pₙ ∧ A₀)`, where `i` is the number of the variable `pₙ`. -/
def ask (i : ℕ) (A₁ A₀ : PForm) : PForm := ((var i).and A₁).or ((var i).not.and A₀)

/-- The formulas for the four tables in one variable, by the values for `p₁ = 1` and `p₁ = 0`. -/
def one : Bool → Bool → PForm
  | true, false => var 0
  | false, true => (var 0).not
  | true, true => (var 0).or (var 0).not
  | false, false => (var 0).and (var 0).not

/-- The second construction: ask for the last variable, and go on with what is left. -/
def byHalves : (k : ℕ) → ((Fin (k + 1) → Bool) → Bool) → PForm
  | 0, F => one (F fun _ => true) (F fun _ => false)
  | k + 1, F => ask (k + 1) (byHalves k (rest F true)) (byHalves k (rest F false))

theorem Basic.mono {n m : ℕ} (h : n ≤ m) {A : PForm} (hA : Basic n A) : Basic m A := by
  induction hA with
  | var hi => exact .var (hi.trans_le h)
  | not _ ih => exact .not ih
  | and _ _ ih ih' => exact .and ih ih'
  | or _ _ ih ih' => exact .or ih ih'

theorem says_byLines {k : ℕ} (F : (Fin (k + 1) → Bool) → Bool) (e : Fin (k + 1) → Bool)
    (l : List (Fin (k + 1) → Bool)) (h : ∀ d, d ∈ e :: l ↔ F d = true) :
    Says (k + 1) (byLines e l) F := by
  refine ⟨basic_disj _ _ fun B hB => ?_, fun v => ?_⟩
  · rw [← List.map_cons, List.mem_map] at hB
    obtain ⟨d, -, rfl⟩ := hB
    exact (one_row d).1
  · rw [Bool.eq_iff_iff, byLines, value_disj, ← List.map_cons]
    constructor
    · rintro ⟨B, hB, hv⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hB
      have : (fun i : Fin (k + 1) => v i) = d := funext (((one_row d).2 v).1 hv)
      rw [this, ← h]
      exact hd
    · intro hv
      exact ⟨_, List.mem_map.2 ⟨_, (h _).2 hv, rfl⟩, ((one_row _).2 v).2 fun _ => rfl⟩

theorem says_ask {n : ℕ} (F : (Fin (n + 1) → Bool) → Bool) {A₁ A₀ : PForm}
    (h₁ : Says n A₁ (rest F true)) (h₀ : Says n A₀ (rest F false)) :
    Says (n + 1) (ask n A₁ A₀) F := by
  refine ⟨.or (.and (.var n.lt_succ_self) (Basic.mono n.le_succ h₁.1))
    (.and (.not (.var n.lt_succ_self)) (Basic.mono n.le_succ h₀.1)), fun v => ?_⟩
  have hv : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hv]
  simp only [ask, PForm.not, value, h₁.2 v, h₀.2 v, rest]
  cases v n <;> cases F (Fin.snoc (fun i : Fin n => v i) true) <;>
    cases F (Fin.snoc (fun i : Fin n => v i) false) <;> rfl

theorem says_one (F : (Fin 1 → Bool) → Bool) :
    Says 1 (one (F fun _ => true) (F fun _ => false)) F := by
  have h0 : Basic 1 (var 0) := .var one_pos
  refine ⟨?_, fun v => ?_⟩
  · cases F fun _ => true <;> cases F fun _ => false
    exacts [.and h0 (.not h0), .not h0, h0, .or h0 (.not h0)]
  · have hv : (fun i : Fin 1 => v i) = fun _ => v 0 := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [hv]
    cases h : v 0 <;> cases F fun _ => true <;> cases F fun _ => false <;>
      simp [one, PForm.not, value, h]

theorem says_byHalves : ∀ (k : ℕ) (F : (Fin (k + 1) → Bool) → Bool),
    Says (k + 1) (byHalves k F) F
  | 0, F => says_one F
  | k + 1, F => says_ask F (says_byHalves k _) (says_byHalves k _)

/-- The claim `m3`. -/
theorem certificate :
    -- the values of formulas
    (∀ (A B : PForm) (v : ℕ → Bool),
      (A.not.value v = !A.value v) ∧ ((A.and B).value v = (A.value v && B.value v)) ∧
      ((A.or B).value v = (A.value v || B.value v))) ∧
    -- every table in `n ≥ 1` variables is the table of a formula with `¬`, `∧`, `∨`
    (∀ n : ℕ, 1 ≤ n → ∀ F : (Fin n → Bool) → Bool, ∃ A, Says n A F) ∧
    -- first construction, with `n = k + 1`: `B_e` is true in the line `e` and in no other
    (∀ (k : ℕ) (e : Fin (k + 1) → Bool), Basic (k + 1) (lineFormula e) ∧
      ∀ v, (lineFormula e).value v = true ↔ ∀ i : Fin (k + 1), v i = e i) ∧
    -- the join of the `B_e` over the lines with `F e = 1`, in any order, has the table `F`
    (∀ (k : ℕ) (F : (Fin (k + 1) → Bool) → Bool) (e : Fin (k + 1) → Bool)
      (l : List (Fin (k + 1) → Bool)), (∀ d, d ∈ e :: l ↔ F d = true) →
      Says (k + 1) (byLines e l) F) ∧
    -- there is such a list of lines, unless `F` is 0 everywhere, and then `p₁ ∧ ¬ p₁` will do
    (∀ (k : ℕ) (F : (Fin (k + 1) → Bool) → Bool),
      (∃ e l, ∀ d, d ∈ e :: l ↔ F d = true) ∨
        (∀ e, F e = false) ∧ Says (k + 1) ((var 0).and (var 0).not) F) ∧
    -- second construction: one variable, with the tables of `p`, `¬ p`, `p ∨ ¬ p`, `p ∧ ¬ p`
    (∀ F : (Fin 1 → Bool) → Bool, Says 1 (one (F fun _ => true) (F fun _ => false)) F) ∧
    -- the step from `n` to `n + 1` variables, for any formulas `A₁`, `A₀` of the two halves
    (∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (A₁ A₀ : PForm),
      Says n A₁ (rest F true) → Says n A₀ (rest F false) →
      Says (n + 1) (((var n).and A₁).or ((var n).not.and A₀)) F) ∧
    -- so the recursion gives a formula for every table
    ∀ (k : ℕ) (F : (Fin (k + 1) → Bool) → Bool), Says (k + 1) (byHalves k F) F := by
  refine ⟨fun A B v => ?_, fun n hn F => ?_, fun k e => one_row e, fun k F => says_byLines F,
    fun k F => ?_, says_one, fun n F A₁ A₀ => says_ask F, says_byHalves⟩
  · simp only [PForm.not, value]
    cases A.value v <;> cases B.value v <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨_, says_byHalves k F⟩
  · have hmem : ∀ d, d ∈ (Finset.univ.filter fun e => F e = true).toList ↔ F d = true := by simp
    cases hl : (Finset.univ.filter fun e => F e = true).toList with
    | cons e l => exact .inl ⟨e, l, hl ▸ hmem⟩
    | nil =>
      rw [hl] at hmem
      have h0 : ∀ e, F e = false := fun e => by simpa using hmem e
      refine .inr ⟨h0, .and (.var k.succ_pos) (.not (.var k.succ_pos)), fun v => ?_⟩
      rw [h0]
      simp only [PForm.not, value]
      cases v 0 <;> rfl

end Arche.Developments.FourCards.Claim3
