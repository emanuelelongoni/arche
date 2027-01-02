import Arche.Lessons.FiniteChance.Martingale

/-!
# Games with finitely many rounds and their observations

`X 0, X 1, …` are the observations `X_1, X_2, …` of the prose, random variables on a finite
probability space with values in any set. `past X t` is the list of the first `t` of them. A cell of
`FiniteChance/Martingale.lean` is an event of the form `X_1 = x_1, …, X_t = x_t`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.SharedE
open Finset Arche.Lessons.FiniteChance
open Martingale (cell Fair split_sum)

variable {Ω : Type} {V : Type*}

/-- A list of values that were observed. -/
def History (V : Type*) := List V

/-- The values of the first `t` observations. -/
def past (X : ℕ → Ω → V) (t : ℕ) (x : Ω) : History V := (List.range t).map fun i => X i x

lemma past_iff {X : ℕ → Ω → V} {t : ℕ} {x y : Ω} :
    past X t x = past X t y ↔ ∀ i < t, X i x = X i y := by
  unfold past History; simp [List.map_inj_left]

lemma past_mono {X : ℕ → Ω → V} {s t : ℕ} (st : s ≤ t) {x y : Ω} (h : past X t x = past X t y) :
    past X s x = past X s y :=
  past_iff.2 fun i hi => past_iff.1 h i (hi.trans_le st)

/-- `f` is a function of the first `t` observations. -/
def Known (X : ℕ → Ω → V) (t : ℕ) {β : Type*} (f : Ω → β) : Prop :=
  ∀ x y, past X t x = past X t y → f x = f y

variable [Fintype Ω]

/-- `M 0, …, M n` is a martingale with respect to the first `n` observations: the definition of
`prob.finite.martingale`. -/
structure IsMartingale (P : Space.Law Ω) (X : ℕ → Ω → V) (M : ℕ → Ω → ℝ) (n : ℕ) : Prop where
  known : ∀ t ≤ n, Known X t (M t)
  fair : Fair P (past X) M n

open scoped Classical in
/-- If the sum of `f` over each cell is `0`, then so is the sum of `K f`, where `K` is constant on
each cell: multiply by its value and add over the cells. -/
lemma add_cells {X : ℕ → Ω → V} {t : ℕ} {K f : Ω → ℝ} (hK : Known X t K)
    (h : ∀ i, ∑ x ∈ cell (past X) t i, f x = 0) : ∑ x, K x * f x = 0 := by
  rw [← split_sum (past X) t]
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨y, -, rfl⟩ := mem_image.1 hi
  rw [sum_congr rfl (g := fun x => K y * f x) fun x hx => by rw [hK x y (mem_filter.1 hx).2],
    ← mul_sum, h, mul_zero]

end Arche.Lessons.Next.N12Fair.SharedE
