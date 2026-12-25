import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Truth tables

Certificates for `logic.sentences.normal-form.proof`, `logic.sentences.false-converse.witness` and
`x.logic.sentences.one-sign.solution`. The syntax and the valuations are those of `logic.sentences.values`.
The variables are numbered from `0`, so that `p₁, …, pₙ` of the text are `var 0, …, var (n - 1)`.
-/

namespace Arche.Lessons.First.W1Sentences.Values

/-- Propositional formulas. -/
inductive PForm : Type
  | var : ℕ → PForm
  | bot : PForm
  | and : PForm → PForm → PForm
  | or : PForm → PForm → PForm
  | imp : PForm → PForm → PForm

namespace PForm

/-- `¬ A` stands for `A → ⊥`. -/
def not (A : PForm) : PForm := A.imp bot

/-- `A ↔ B` stands for `(A → B) ∧ (B → A)`. -/
def iff (A B : PForm) : PForm := (A.imp B).and (B.imp A)

/-- The value of a formula for a valuation, by the table of the text; `true` is `1`, `false` is `0`. -/
def value (v : ℕ → Bool) : PForm → Bool
  | var i => v i
  | bot => false
  | and A B => match A.value v, B.value v with
    | true, true => true
    | true, false => false
    | false, true => false
    | false, false => false
  | or A B => match A.value v, B.value v with
    | true, true => true
    | true, false => true
    | false, true => true
    | false, false => false
  | imp A B => match A.value v, B.value v with
    | true, true => true
    | true, false => false
    | false, true => true
    | false, false => true

/-- The same value for every valuation. -/
def Equiv (A B : PForm) : Prop := ∀ v, A.value v = B.value v

/-- All variables of the formula are among the first `n`. -/
def InVars (n : ℕ) : PForm → Prop
  | var i => i < n
  | bot => True
  | and A B | or A B | imp A B => A.InVars n ∧ B.InVars n

/-- Built from the first `n` variables with `¬`, `∧` and `∨` only. -/
inductive Basic (n : ℕ) : PForm → Prop
  | var {i : ℕ} : i < n → Basic n (var i)
  | not {A : PForm} : Basic n A → Basic n A.not
  | and {A B : PForm} : Basic n A → Basic n B → Basic n (A.and B)
  | or {A B : PForm} : Basic n A → Basic n B → Basic n (A.or B)

end PForm

open PForm

variable {v : ℕ → Bool} {A B : PForm}

theorem value_and : (A.and B).value v = true ↔ A.value v = true ∧ B.value v = true := by
  simp only [value]; cases A.value v <;> cases B.value v <;> simp

theorem value_or : (A.or B).value v = true ↔ A.value v = true ∨ B.value v = true := by
  simp only [value]; cases A.value v <;> cases B.value v <;> simp

theorem value_imp : (A.imp B).value v = true ↔ (A.value v = true → B.value v = true) := by
  simp only [value]; cases A.value v <;> cases B.value v <;> simp

theorem value_not : A.not.value v = true ↔ A.value v = false := by
  simp only [PForm.not, value]; cases A.value v <;> simp

theorem Basic.inVars {n : ℕ} (h : Basic n A) : A.InVars n := by
  induction h with
  | var h => exact h
  | not _ ih => exact ⟨ih, trivial⟩
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

/-! ### Every table is the table of a formula -/

/-- `L₁ ∧ L₂ ∧ ⋯ ∧ Lₙ` with `n = k + 1` parts. -/
def conj : (k : ℕ) → (Fin (k + 1) → PForm) → PForm
  | 0, L => L 0
  | k + 1, L => (conj k fun i => L i.castSucc).and (L (Fin.last _))

theorem value_conj : ∀ (k : ℕ) (L : Fin (k + 1) → PForm),
    (conj k L).value v = true ↔ ∀ i, (L i).value v = true
  | 0, L => by simp [conj, Fin.forall_fin_one]
  | k + 1, L => by rw [conj, value_and, value_conj k, Fin.forall_fin_succ' (n := k + 1)]

theorem basic_conj {n : ℕ} : ∀ (k : ℕ) (L : Fin (k + 1) → PForm), (∀ i, Basic n (L i)) →
    Basic n (conj k L)
  | 0, _, h => h 0
  | k + 1, _, h => .and (basic_conj k _ fun i => h i.castSucc) (h _)

/-- `A₁ ∨ A₂ ∨ ⋯` for a list with a first part. -/
def disj : PForm → List PForm → PForm
  | A, [] => A
  | A, B :: l => disj (A.or B) l

theorem value_disj : ∀ (A : PForm) (l : List PForm),
    (disj A l).value v = true ↔ ∃ B ∈ A :: l, B.value v = true
  | A, [] => by simp [disj]
  | A, B :: l => by
      rw [disj, value_disj (A.or B) l]
      simp only [List.mem_cons, exists_eq_or_imp, value_or, or_assoc]

theorem basic_disj {n : ℕ} : ∀ (A : PForm) (l : List PForm), (∀ B ∈ A :: l, Basic n B) →
    Basic n (disj A l)
  | A, [], h => h A (by simp)
  | A, B :: l, h => basic_disj (A.or B) l fun C hC => by
      rcases List.mem_cons.1 hC with rfl | hC
      · exact .or (h _ (by simp)) (h _ (by simp))
      · exact h _ (by simp [hC])

/-- `Lᵢ` is `pᵢ` if `eᵢ = 1`, and `¬ pᵢ` if `eᵢ = 0`. -/
def lit {n : ℕ} (e : Fin n → Bool) (i : Fin n) : PForm :=
  if e i = true then var i else (var i).not

theorem value_lit {n : ℕ} (e : Fin n → Bool) (i : Fin n) :
    (lit e i).value v = true ↔ v i = e i := by
  unfold lit
  cases h : e i
  · simp [value_not, value]
  · simp [value]

/-- Step 1: `B_e` has the value `1` exactly for the valuations of the row `e`. -/
theorem one_row {k : ℕ} (e : Fin (k + 1) → Bool) :
    Basic (k + 1) (conj k (lit e)) ∧
      ∀ v, (conj k (lit e)).value v = true ↔ ∀ i : Fin (k + 1), v i = e i := by
  refine ⟨basic_conj k _ fun i => ?_, fun v => ?_⟩
  · unfold lit
    split
    · exact .var i.2
    · exact .not (.var i.2)
  · rw [value_conj]
    exact forall_congr' fun i => value_lit e i

/-- Step 2: every table is the table of a formula with `¬`, `∧`, `∨`. -/
theorem all_rows {n : ℕ} (hn : 1 ≤ n) (F : (Fin n → Bool) → Bool) :
    ∃ A, Basic n A ∧ ∀ v : ℕ → Bool, A.value v = F fun i => v i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hF : ∃ e, F e = true
  · -- the list of the formulas `B_e` with `F e = 1`
    let rows := ((Finset.univ.filter fun e => F e = true).toList).map fun e => conj k (lit e)
    have hmem : ∀ B, B ∈ rows ↔ ∃ e, F e = true ∧ conj k (lit e) = B := by
      intro B; simp [rows]
    cases hr : rows with
    | nil =>
      obtain ⟨e, he⟩ := hF
      have := (hmem _).2 ⟨e, he, rfl⟩
      simp [hr] at this
    | cons A l =>
      rw [hr] at hmem
      refine ⟨disj A l, basic_disj A l fun B hB => ?_, fun v => ?_⟩
      · obtain ⟨e, -, rfl⟩ := (hmem B).1 hB
        exact (one_row e).1
      · rw [Bool.eq_iff_iff, value_disj]
        constructor
        · rintro ⟨B, hB, hv⟩
          obtain ⟨e, he, rfl⟩ := (hmem B).1 hB
          have : (fun i : Fin (k + 1) => v i) = e := funext (((one_row e).2 v).1 hv)
          rw [this, he]
        · intro h
          exact ⟨_, (hmem _).2 ⟨_, h, rfl⟩, ((one_row _).2 v).2 fun _ => rfl⟩
  · -- `F` is `0` everywhere
    refine ⟨(var 0).and (var 0).not, .and (.var (by omega)) (.not (.var (by omega))), fun v => ?_⟩
    have h0 : F (fun i => v i) = false := by
      by_contra h
      exact hF ⟨_, by simpa using h⟩
    rw [h0]
    simp only [PForm.not, value]
    cases v 0 <;> rfl

/-! ### The count -/

/-- A list of `n` values as a valuation, `0` at the other variables. -/
def extend {n : ℕ} (e : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then e ⟨i, h⟩ else false

/-- The value depends only on the values of the variables that occur. -/
theorem value_congr {n : ℕ} {v w : ℕ → Bool} (h : ∀ i < n, v i = w i) :
    ∀ A : PForm, A.InVars n → A.value v = A.value w
  | var i, hA => h i hA
  | bot, _ => rfl
  | .and A B, hA | .or A B, hA | .imp A B, hA => by
      simp only [value, value_congr h A hA.1, value_congr h B hA.2]

/-- Equivalence on the formulas with a property `P`. -/
def equivOn (P : PForm → Prop) : Setoid {A // P A} where
  r A B := A.1.Equiv B.1
  iseqv := ⟨fun _ _ => rfl, fun h v => (h v).symm, fun h h' v => (h v).trans (h' v)⟩

/-- Step 3, for every set of formulas in `p₁, …, pₙ` that contains those with `¬`, `∧`, `∨`. -/
theorem count {n : ℕ} (hn : 1 ≤ n) (P : PForm → Prop) (hP : ∀ A, P A → A.InVars n)
    (hB : ∀ A, Basic n A → P A) : Nat.card (Quotient (equivOn P)) = 2 ^ 2 ^ n := by
  -- a formula determines a map, and equivalent formulas determine the same one
  let table : Quotient (equivOn P) → (Fin n → Bool) → Bool :=
    Quotient.lift (fun A e => A.1.value (extend e)) fun _ _ h => funext fun e => h (extend e)
  have hinj : Function.Injective table := by
    intro a b
    induction a using Quotient.inductionOn with | _ A
    induction b using Quotient.inductionOn with | _ B
    intro h
    refine Quotient.sound fun v => ?_
    have hv : ∀ i < n, v i = extend (fun i : Fin n => v i) i := fun i hi => by simp [extend, hi]
    rw [value_congr hv _ (hP _ A.2), value_congr hv _ (hP _ B.2)]
    exact congrFun h fun i : Fin n => v i
  have hsurj : Function.Surjective table := by
    intro F
    obtain ⟨A, hA, hAF⟩ := all_rows hn F
    refine ⟨Quotient.mk _ ⟨A, hB A hA⟩, funext fun e => ?_⟩
    change A.value (extend e) = F e
    rw [hAF]
    exact congrArg F (funext fun i => by simp [extend])
  rw [Nat.card_congr (Equiv.ofBijective table ⟨hinj, hsurj⟩)]
  simp

/-- **logic.sentences.normal-form.proof.** Every table is the table of a formula with `¬`, `∧`, `∨`;
the example; there are `2 ^ n` lists and `2 ^ 2 ^ n` maps, and up to equivalence exactly `2 ^ 2 ^ n`
formulas in `p₁, …, pₙ`, whether all signs are allowed or only the three; for `n = 2` these are `16`. -/
theorem normal_form :
    (∀ n : ℕ, 1 ≤ n → ∀ F : (Fin n → Bool) → Bool,
      ∃ A, Basic n A ∧ ∀ v : ℕ → Bool, A.value v = F fun i => v i) ∧
    (∀ v : ℕ → Bool,
      (((var 0).and (var 1).not).or ((var 0).not.and (var 1))).value v = true ↔
        (v 0 = true ∧ v 1 = false) ∨ (v 0 = false ∧ v 1 = true)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Nat.card (Fin n → Bool) = 2 ^ n ∧ Nat.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n ∧
      Nat.card (Quotient (equivOn (InVars n))) = 2 ^ 2 ^ n ∧
      Nat.card (Quotient (equivOn (Basic n))) = 2 ^ 2 ^ n) ∧
    Nat.card (Quotient (equivOn (InVars 2))) = 16 := by
  refine ⟨fun n hn F => all_rows hn F, fun v => ?_, fun n hn => ⟨by simp, by simp, ?_, ?_⟩, ?_⟩
  · rw [value_or, value_and, value_and, value_not, value_not]; rfl
  · exact count hn _ (fun _ h => h) fun _ h => Basic.inVars h
  · exact count hn _ (fun _ h => Basic.inVars h) fun _ h => h
  · exact count (by norm_num) _ (fun _ h => h) fun _ h => Basic.inVars h

/-! ### An implication and its converse -/

/-- The valuation of the example for a number `n`: `p₁` is "`n` is divisible by `4`" and `p₂` is
"`n` is even". -/
def divisibility (n : ℕ) : ℕ → Bool
  | 0 => decide (4 ∣ n)
  | 1 => decide (2 ∣ n)
  | _ => false

/-- **logic.sentences.false-converse.witness.** The claim is false; the values in the example `n = 2`;
"if and only if" is true exactly if both parts have the same value; an implication is equivalent to
its contrapositive, and both have the value `0` exactly if `A` is true and `B` is false. -/
theorem false_converse :
    (¬ ∀ (A B : PForm) (v : ℕ → Bool), (A.imp B).value v = true → (B.imp A).value v = true) ∧
    ((var 0).value (divisibility 2) = false ∧ (var 1).value (divisibility 2) = true ∧
      ((var 0).imp (var 1)).value (divisibility 2) = true ∧
      ((var 1).imp (var 0)).value (divisibility 2) = false) ∧
    (∀ (A B : PForm) (v : ℕ → Bool), (A.iff B).value v = true ↔ A.value v = B.value v) ∧
    ∀ A B : PForm, (A.imp B).Equiv (B.not.imp A.not) ∧
      ∀ v, ((A.imp B).value v = false ↔ A.value v = true ∧ B.value v = false) ∧
        ((B.not.imp A.not).value v = false ↔ A.value v = true ∧ B.value v = false) := by
  have ex : (var 0).value (divisibility 2) = false ∧ (var 1).value (divisibility 2) = true ∧
      ((var 0).imp (var 1)).value (divisibility 2) = true ∧
      ((var 1).imp (var 0)).value (divisibility 2) = false := by decide
  refine ⟨fun h => ?_, ex, fun A B v => ?_, fun A B => ⟨fun v => ?_, fun v => ⟨?_, ?_⟩⟩⟩
  · have := h _ _ _ ex.2.2.1
    rw [ex.2.2.2] at this
    exact absurd this (by decide)
  all_goals
    simp only [PForm.iff, PForm.not, value]
    cases A.value v <;> cases B.value v <;> simp

/-! ### One sign is enough -/

/-- `A ∣ B`, "not both". -/
def bar (A B : PForm) : PForm := (A.and B).not

/-- `v(A ∣ B) = 0` exactly if `v(A) = v(B) = 1`. -/
theorem value_bar : (bar A B).value v = false ↔ A.value v = true ∧ B.value v = true := by
  simp only [bar, PForm.not, value]; cases A.value v <;> cases B.value v <;> simp

/-- Built from the first `n` variables with the sign `∣` only. -/
inductive BarOnly (n : ℕ) : PForm → Prop
  | var {i : ℕ} : i < n → BarOnly n (var i)
  | bar {A B : PForm} : BarOnly n A → BarOnly n B → BarOnly n (bar A B)

/-- Built from variables with `∧`, `∨` and `→` only, without `⊥`. -/
inductive Positive : PForm → Prop
  | var (i : ℕ) : Positive (var i)
  | and {A B : PForm} : Positive A → Positive B → Positive (A.and B)
  | or {A B : PForm} : Positive A → Positive B → Positive (A.or B)
  | imp {A B : PForm} : Positive A → Positive B → Positive (A.imp B)

/-- Step 1, `¬ A ≡ A ∣ A`. -/
theorem not_equiv (A : PForm) : A.not.Equiv (bar A A) := fun v => by
  have h : (bar A A).value v = false ↔ A.value v = true := by rw [value_bar, and_self]
  have h' := value_not (A := A) (v := v)
  cases h1 : A.value v <;> simp_all

/-- Step 1, `A ∧ B ≡ (A ∣ B) ∣ (A ∣ B)`: the denial of `A ∣ B`. -/
theorem and_equiv (A B : PForm) : (A.and B).Equiv (bar (bar A B) (bar A B)) := fun v => by
  rw [← not_equiv (bar A B) v, Bool.eq_iff_iff, value_not, value_bar, value_and]

/-- Step 1, `A ∨ B ≡ (A ∣ A) ∣ (B ∣ B)`: the value is `0` exactly if both denials have the value `1`. -/
theorem or_equiv (A B : PForm) : (A.or B).Equiv (bar (bar A A) (bar B B)) := fun v => by
  have h : (bar (bar A A) (bar B B)).value v = false ↔ A.value v = false ∧ B.value v = false := by
    rw [value_bar, ← not_equiv A v, ← not_equiv B v, value_not, value_not]
  have h' := value_or (A := A) (B := B) (v := v)
  cases h1 : A.value v <;> cases h2 : B.value v <;> simp_all

theorem bar_congr {A A' B B' : PForm} (h : A.Equiv A') (h' : B.Equiv B') :
    (bar A B).Equiv (bar A' B') := fun v => by
  simp only [bar, PForm.not, value, h v, h' v]

/-- Step 2, the replacement of the three signs from the inside to the outside. -/
theorem replace {n : ℕ} (h : Basic n A) : ∃ A', BarOnly n A' ∧ A.Equiv A' := by
  induction h with
  | var h => exact ⟨_, .var h, fun _ => rfl⟩
  | @not A _ ih =>
    obtain ⟨A', h1, h2⟩ := ih
    exact ⟨_, .bar h1 h1, fun v => (not_equiv A v).trans (bar_congr h2 h2 v)⟩
  | @and A B _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    exact ⟨_, .bar (.bar h1 h3) (.bar h1 h3), fun v => (and_equiv A B v).trans
      (bar_congr (bar_congr h2 h4) (bar_congr h2 h4) v)⟩
  | @or A B _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    exact ⟨_, .bar (.bar h1 h1) (.bar h3 h3), fun v => (or_equiv A B v).trans
      (bar_congr (bar_congr h2 h2) (bar_congr h4 h4) v)⟩

/-- Step 3: the value is `1` if all variables have the value `1`. -/
theorem positive_true (h : Positive A) : A.value (fun _ => true) = true := by
  induction h with
  | var i => rfl
  | and _ _ ih ih' => exact value_and.2 ⟨ih, ih'⟩
  | or _ _ ih _ => exact value_or.2 (.inl ih)
  | imp _ _ _ ih' => exact value_imp.2 fun _ => ih'

/-- **x.logic.sentences.one-sign.solution.** The meaning of the sign; the three formulas of (a) for all
variables `p`, `q`; every table in `n ≥ 1` variables with `∣` only; and (b), for every variable `p`. -/
theorem one_sign :
    (∀ (A B : PForm) (v : ℕ → Bool),
      (bar A B).value v = false ↔ A.value v = true ∧ B.value v = true) ∧
    (∀ i j : ℕ, (var i).not.Equiv (bar (var i) (var i)) ∧
      ((var i).and (var j)).Equiv (bar (bar (var i) (var j)) (bar (var i) (var j))) ∧
      ((var i).or (var j)).Equiv (bar (bar (var i) (var i)) (bar (var j) (var j)))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ F : (Fin n → Bool) → Bool,
      ∃ A, BarOnly n A ∧ ∀ v : ℕ → Bool, A.value v = F fun i => v i) ∧
    ∀ A, Positive A → ∀ i : ℕ, ¬ A.Equiv (var i).not := by
  refine ⟨fun _ _ _ => value_bar, fun i j => ⟨not_equiv _, and_equiv _ _, or_equiv _ _⟩,
    fun n hn F => ?_, fun A hA i h => ?_⟩
  · obtain ⟨A, hA, hF⟩ := normal_form.1 n hn F
    obtain ⟨A', hA', h⟩ := replace hA
    exact ⟨A', hA', fun v => (h v).symm.trans (hF v)⟩
  · have h1 := h fun _ => true
    rw [positive_true hA] at h1
    exact absurd h1 (by simp [PForm.not, value])

end Arche.Lessons.First.W1Sentences.Values
