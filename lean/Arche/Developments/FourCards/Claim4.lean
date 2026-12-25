import Arche.Lessons.First.W1Sentences.Values

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim4

/-!
Certificate for the claim `m4` of `dev.logic.sentences.values.four-cards`, stated in the section
"How few signs are enough?".

Formulas, values, `BarOnly` (built with "not both" only) and `Positive` (built with `∧`, `∨`, `→`
only) are those of the certificate of `x.logic.sentences.one-sign`. `bar A B` is `A ∣ B`.
-/

open Arche.Lessons.First.W1Sentences.Values
open Arche.Lessons.First.W1Sentences.Values.PForm

/-- Built from the first `n` variables with `¬` and `∧` only. -/
inductive NotAnd (n : ℕ) : PForm → Prop
  | var {i : ℕ} : i < n → NotAnd n (var i)
  | not {A : PForm} : NotAnd n A → NotAnd n A.not
  | and {A B : PForm} : NotAnd n A → NotAnd n B → NotAnd n (A.and B)

/-- `A ∨ B ≡ ¬ (¬ A ∧ ¬ B)`. -/
theorem or_equiv_notAnd (A B : PForm) : (A.or B).Equiv (A.not.and B.not).not := fun v => by
  simp only [PForm.not, value]
  cases A.value v <;> cases B.value v <;> rfl

/-- Each `∨` can be replaced, from the inside to the outside. -/
theorem replace_or {n : ℕ} {A : PForm} (h : Basic n A) : ∃ A', NotAnd n A' ∧ A.Equiv A' := by
  induction h with
  | var h => exact ⟨_, .var h, fun _ => rfl⟩
  | not _ ih =>
    obtain ⟨A', h1, h2⟩ := ih
    exact ⟨_, .not h1, fun v => by simp only [PForm.not, value, h2 v]⟩
  | and _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    exact ⟨_, .and h1 h3, fun v => by simp only [value, h2 v, h4 v]⟩
  | @or A B _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    exact ⟨_, .not (.and (.not h1) (.not h3)), fun v => by
      rw [or_equiv_notAnd A B v]
      simp only [PForm.not, value, h2 v, h4 v]⟩

/-- The claim `m4`. -/
theorem certificate :
    -- `p ∨ q ≡ ¬ (¬ p ∧ ¬ q)`, for any two formulas
    (∀ A B : PForm, (A.or B).Equiv (A.not.and B.not).not) ∧
    -- "not" and "and" are enough for every table in `n ≥ 1` variables
    (∀ n : ℕ, 1 ≤ n → ∀ F : (Fin n → Bool) → Bool,
      ∃ A, NotAnd n A ∧ ∀ v : ℕ → Bool, A.value v = F fun i => v i) ∧
    -- `A ∣ B` is false only if `A` and `B` are both true, and `A ∣ A` says `¬ A`
    (∀ (A B : PForm) (v : ℕ → Bool),
      (bar A B).value v = false ↔ A.value v = true ∧ B.value v = true) ∧
    (∀ A : PForm, (bar A A).Equiv A.not) ∧
    -- "not both" alone is enough for every table in `n ≥ 1` variables
    (∀ n : ℕ, 1 ≤ n → ∀ F : (Fin n → Bool) → Bool,
      ∃ A, BarOnly n A ∧ ∀ v : ℕ → Bool, A.value v = F fun i => v i) ∧
    -- a formula with `∧`, `∨`, `→` only, in any variables, is true if all its variables are true
    (∀ (A : PForm) (n : ℕ) (v : ℕ → Bool), Positive A → A.InVars n → (∀ i < n, v i = true) →
      A.value v = true) ∧
    -- so none in two variables has the table of `¬ p`, and none in any variables either
    (∀ A : PForm, Positive A → A.InVars 2 → ¬ A.Equiv (var 0).not) ∧
    ∀ A : PForm, Positive A → ∀ i : ℕ, ¬ A.Equiv (var i).not := by
  refine ⟨or_equiv_notAnd, fun n hn F => ?_, one_sign.1, fun A v => (not_equiv A v).symm,
    one_sign.2.2.1, fun A n v hA hn hv => ?_, fun A hA _ => one_sign.2.2.2 A hA 0,
    one_sign.2.2.2⟩
  · obtain ⟨A, hA, hF⟩ := normal_form.1 n hn F
    obtain ⟨A', hA', h⟩ := replace_or hA
    exact ⟨A', hA', fun v => (h v).symm.trans (hF v)⟩
  · rw [value_congr (w := fun _ => true) hv A hn]
    exact positive_true hA

end Arche.Developments.FourCards.Claim4
