import Arche.Lessons.Amenable.Equidecomposable
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Group.Action.TypeTags

namespace Arche.Lessons.Amenable.EndPoint

open Set Function
open scoped Pointwise
open Arche.Lessons.Amenable.Equidecomposable

noncomputable section

/-- The group of the translations; `ofAdd c` sends `x` to `c + x`. -/
abbrev Translations := Multiplicative ℝ

example (c x : ℝ) : (Multiplicative.ofAdd c : Translations) • x = c + x := rfl

/-- The number in `[0,1)` that differs from `(n + 1) α` by an integer; `x 0` is the first one. -/
def x (α : ℝ) (n : ℕ) : ℝ := Int.fract ((n + 1 : ℝ) * α)

lemma x_mem (α : ℝ) (n : ℕ) : x α n ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma x_injective {α : ℝ} (irr : Irrational α) : Injective (x α) := by
  intro m n h
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h
  by_contra hne
  have hne : ((m : ℤ) - n : ℤ) ≠ 0 := by omega
  apply (irr.intCast_mul hne).ne_int z
  rw [← hz]
  push_cast
  ring

lemma x_zero {α : ℝ} (h : α ∈ Ioo (0 : ℝ) 1) : x α 0 = α := by
  simpa [x] using Int.fract_eq_self.mpr ⟨h.1.le, h.2⟩

/-- `x_{n+1} = x_n + α` or `x_{n+1} = x_n + α - 1`. -/
lemma x_succ {α : ℝ} (h : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    x α (n + 1) = α + x α n ∨ x α (n + 1) = α - 1 + x α n := by
  have e : ((n + 1 : ℕ) + 1 : ℝ) * α - (α + x α n) = ⌊(n + 1 : ℝ) * α⌋ := by
    rw [x, Int.fract]
    push_cast
    ring
  have b := x_mem α n
  rcases lt_or_ge (α + x α n) 1 with lt | ge
  · exact .inl (Int.fract_eq_iff.mpr ⟨by linarith [h.1, b.1], lt, _, e⟩)
  · refine .inr (Int.fract_eq_iff.mpr ⟨by linarith, by linarith [h.2, b.2],
      ⌊(n + 1 : ℝ) * α⌋ + 1, ?_⟩)
    push_cast at e ⊢
    linarith

open scoped Classical in
/-- Send `1` to the first point, each point of the sequence to the next, and keep all others. -/
def move (α y : ℝ) : ℝ :=
  if y = 1 then x α 0 else if h : ∃ n, x α n = y then x α (h.choose + 1) else y

lemma move_one (α : ℝ) : move α 1 = x α 0 := ite_eq_left rfl

lemma move_x {α : ℝ} (irr : Irrational α) (n : ℕ) : move α (x α n) = x α (n + 1) := by
  have h : ∃ m, x α m = x α n := ⟨n, rfl⟩
  rw [move, ite_eq_right (x_mem α n).2.ne, dite_eq_left h, x_injective irr h.choose_spec]

lemma move_other {α y : ℝ} (h1 : y ≠ 1) (h : ¬ ∃ n, x α n = y) : move α y = y := by
  rw [move, ite_eq_right h1, dite_eq_right h]

/-- Every point is `1`, a point of the sequence, or another point. -/
lemma kinds (α y : ℝ) : y = 1 ∨ (∃ n, x α n = y) ∨ (y ≠ 1 ∧ ¬ ∃ n, x α n = y) := by tauto

lemma move_bijOn {α : ℝ} (irr : Irrational α) : BijOn (move α) (Icc 0 1) (Ico 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases kinds α y with rfl | ⟨n, rfl⟩ | ⟨h1, h⟩
    · rw [move_one]; exact x_mem _ _
    · rw [move_x irr]; exact x_mem _ _
    · rw [move_other h1 h]; exact ⟨hy.1, lt_of_le_of_ne hy.2 h1⟩
  · intro y _ z _ e
    rcases kinds α y with rfl | ⟨n, rfl⟩ | ⟨h1, h⟩ <;>
      rcases kinds α z with rfl | ⟨m, rfl⟩ | ⟨k1, k⟩
    · rfl
    · rw [move_one, move_x irr] at e
      exact absurd (x_injective irr e) (by omega)
    · rw [move_one, move_other k1 k] at e
      exact (k ⟨_, e⟩).elim
    · rw [move_one, move_x irr] at e
      exact absurd (x_injective irr e) (by omega)
    · rw [move_x irr, move_x irr] at e
      rw [Nat.succ_injective (x_injective irr e)]
    · rw [move_x irr, move_other k1 k] at e
      exact (k ⟨_, e⟩).elim
    · rw [move_one, move_other h1 h] at e
      exact (h ⟨_, e.symm⟩).elim
    · rw [move_x irr, move_other h1 h] at e
      exact (h ⟨_, e.symm⟩).elim
    · rwa [move_other h1 h, move_other k1 k] at e
  · intro y hy
    by_cases h : ∃ n, x α n = y
    · obtain ⟨n, rfl⟩ := h
      cases n with
      | zero => exact ⟨1, by simp, move_one α⟩
      | succ n => exact ⟨x α n, Ico_subset_Icc_self (x_mem α n), move_x irr n⟩
    · exact ⟨y, Ico_subset_Icc_self hy, move_other hy.2.ne h⟩

/-- The three translations that are used. -/
def shifts (α : ℝ) : Fin 3 → Translations :=
  ![.ofAdd (α - 1), .ofAdd α, .ofAdd 0]

lemma move_shift {α : ℝ} (h : α ∈ Ioo (0 : ℝ) 1) (irr : Irrational α) (y : ℝ) :
    ∃ i, move α y = shifts α i • y := by
  rcases kinds α y with rfl | ⟨n, rfl⟩ | ⟨h1, h2⟩
  · refine ⟨0, ?_⟩
    change _ = α - 1 + 1
    rw [move_one, x_zero h]
    ring
  · rw [move_x irr]
    rcases x_succ h n with e | e
    · exact ⟨1, e⟩
    · exact ⟨0, e⟩
  · exact ⟨2, (move_other h1 h2).trans (zero_add y).symm⟩

/-- x.grp.amenable.end-point.solution: `[0,1]` and `[0,1)` are equidecomposable by translations with
three pieces, and both have the length one. -/
theorem endPoint :
    (∃ (P : Fin 3 → Set ℝ) (g : Fin 3 → Translations),
      Pairwise (Disjoint on P) ∧ ⋃ i, P i = Icc 0 1 ∧
      Pairwise (Disjoint on fun i => g i • P i) ∧ ⋃ i, g i • P i = Ico 0 1) ∧
    Equi Translations (Icc (0 : ℝ) 1) (Ico 0 1) ∧
    MeasureTheory.volume (Icc (0 : ℝ) 1) = 1 ∧ MeasureTheory.volume (Ico (0 : ℝ) 1) = 1 := by
  have irr : Irrational (√2 - 1) := by simpa using irrational_sqrt_two.sub_intCast 1
  have mem : √2 - 1 ∈ Ioo (0 : ℝ) 1 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have := Real.sqrt_nonneg 2
    constructor <;> nlinarith
  obtain ⟨P, hP⟩ := pieces (move_bijOn irr) (shifts _) fun y _ => move_shift mem irr y
  exact ⟨⟨P, _, hP⟩, ⟨3, P, _, hP⟩, by simp, by simp⟩

end

end Arche.Lessons.Amenable.EndPoint
