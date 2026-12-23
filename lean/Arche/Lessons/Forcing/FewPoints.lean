import Arche.Lessons.Forcing.NullUnion
import Mathlib.Analysis.Real.Cardinality

namespace Arche.Lessons.Forcing.FewPoints

open Set Cardinal MeasureTheory

/-- Step 1. Under `MA` a set of fewer than `2^ℵ₀` real numbers is a null set. -/
theorem few_points (ma : Martin.{0}) {A : Set ℝ} (hA : #A < 𝔠) : volume A = 0 := by
  by_cases c : A.Countable
  · exact c.measure_zero _
  have inf : ℵ₀ ≤ #A := (lt_of_not_ge fun h => c (le_aleph0_iff_set_countable.mp h)).le
  have := NullUnion.null_union.1 #A (ma _ inf hA) A (fun a => {a.1}) le_rfl fun a => by simp
  rwa [iUnion_of_singleton_coe] at this

/-- The lines `a x + b y = c` of the plane. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ l = {p | a * p.1 + b * p.2 = c}

/-- Step 2. Fewer than `2^ℵ₀` lines do not cover the plane. -/
theorem few_lines {ι : Type} (hι : #ι < 𝔠) (l : ι → Set (ℝ × ℝ)) (hl : ∀ i, IsLine (l i)) :
    ⋃ i, l i ≠ Set.univ := by
  choose a b c ne eq using hl
  -- one of the directions `(1, m)` is the direction of none of the lines
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ i, a i + b i * m ≠ 0 := by
    by_contra! k
    choose i hi using k
    have inj : Function.Injective i := fun m m' e => by
      have h := hi m
      have h' := hi m'
      rw [← e] at h'
      have b0 : b (i m) ≠ 0 := fun z => by
        rcases ne (i m) with n | n
        · exact n (by simpa [z] using h)
        · exact n z
      exact mul_left_cancel₀ b0 (by linarith)
    exact (mk_real ▸ mk_le_of_injective inj).not_gt hι
  -- each line meets `y = m x` in at most one point
  intro cover
  have point (x : ℝ) : ∃ i, (x, m * x) ∈ l i := mem_iUnion.mp (cover ▸ mem_univ _)
  choose i hi using point
  have inj : Function.Injective i := fun x y e => by
    have h := hi x
    have h' := hi y
    rw [← e] at h'
    rw [eq] at h h'
    simp only [mem_ofPred_eq] at h h'
    exact mul_left_cancel₀ (hm (i x)) (by linarith)
  exact (mk_real ▸ mk_le_of_injective inj).not_gt hι

/-- `x.logic.forcing.measure.solution`. Under `MA` and `ℵ₁ < 2^ℵ₀` a set that is not a null set
has `2^ℵ₀` elements, and the plane is not a union of `ℵ₁` lines. The second claim needs only
`ℵ₁ < 2^ℵ₀`, and it fails for `2^ℵ₀ = ℵ₁`. -/
theorem measure_and_lines :
    (Martin.{0} → ℵ₁ < (𝔠 : Cardinal.{0}) → ∀ A : Set ℝ, volume A ≠ 0 → #A = 𝔠) ∧
    (ℵ₁ < (𝔠 : Cardinal.{0}) → ∀ (ι : Type) (l : ι → Set (ℝ × ℝ)), #ι = ℵ₁ → (∀ i, IsLine (l i)) →
      ⋃ i, l i ≠ Set.univ) ∧
    ((𝔠 : Cardinal.{0}) = ℵ₁ → ∃ (ι : Type) (l : ι → Set (ℝ × ℝ)), #ι = ℵ₁ ∧ (∀ i, IsLine (l i)) ∧
      ⋃ i, l i = Set.univ) := by
  refine ⟨fun ma _ A hA => ?_, fun lt ι l hι => few_lines (hι.trans_lt lt) l, fun ch => ?_⟩
  · exact ((mk_set_le A).trans mk_real.le).antisymm (not_lt.mp fun h => hA (few_points ma h))
  · refine ⟨ℝ, fun y => {p | 0 * p.1 + 1 * p.2 = y}, mk_real.trans ch,
      fun y => ⟨0, 1, y, by simp, rfl⟩, ?_⟩
    ext p
    simp

end Arche.Lessons.Forcing.FewPoints
