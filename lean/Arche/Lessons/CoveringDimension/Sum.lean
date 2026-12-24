import Arche.Lessons.CoveringDimension.SumTheorem
import Arche.Lessons.CoveringDimension.Lebesgue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The countable sum theorem, with the dimension of the space of `n` coordinates

Certifies `top.dimension.sum.proof`. Steps 1 to 3 are in `SumTheorem.lean`, step 4 is here.
-/

namespace Arche.Lessons.CoveringDimension.Sum
open Set Basic

/-- Step 4, upper bound: the space is the union of the cubes `[-(N+1), N+1]^n`. -/
theorem coordinates_le (n : ℕ) : CovLE (Fin n → ℝ) (n + 1) := by
  refine SumTheorem.countable_sum
    (A := fun N : ℕ => Icc (fun _ => -((N : ℝ) + 1)) fun _ => (N : ℝ) + 1)
    (fun N => isClosed_Icc) (eq_univ_of_forall fun x => ?_) fun N =>
      (Lebesgue.box fun i => by have : (0 : ℝ) ≤ N := N.cast_nonneg
                                linarith).1
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  refine mem_iUnion.2 ⟨N, fun i => ?_, fun i => ?_⟩ <;>
    have h := abs_le.1 ((norm_le_pi_norm x i).trans hN)
  · change -((N : ℝ) + 1) ≤ x i; linarith [h.1]
  · change x i ≤ (N : ℝ) + 1; linarith [h.2]

/-- Step 4, lower bound: a cube is a closed subset. -/
theorem coordinates_not_le (n : ℕ) : ¬ CovLE (Fin n → ℝ) n := fun h =>
  (Lebesgue.box (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => 1) fun _ => by norm_num).2
    (Closed.closed_subset isClosed_Icc h)

/-- `top.dimension.sum.proof`. With `m = n + 1` for the integer `n ≥ -1`, `CovLE X m` is
`dim X ≤ n`: a metric space that is the union of countably many closed subsets of dimension at
most `n` has dimension at most `n`. The example is `dim ℝⁿ = n` for `n ≥ 0`, that is `dim ≤ n`
and not `dim ≤ n - 1`; it is stated for the coordinate space and for the Euclidean space. -/
theorem sum :
    (∀ (X : Type*) [MetricSpace X] (m : ℕ) (A : ℕ → Set X), (∀ j, IsClosed (A j)) →
      ⋃ j, A j = univ → (∀ j, CovLE (A j) m) → CovLE X m) ∧
    (∀ n : ℕ, (CovLE (Fin n → ℝ) (n + 1) ∧ ¬ CovLE (Fin n → ℝ) n) ∧
      (CovLE (EuclideanSpace ℝ (Fin n)) (n + 1) ∧ ¬ CovLE (EuclideanSpace ℝ (Fin n)) n)) := by
  refine ⟨fun X _ m A hA hc hd => SumTheorem.countable_sum hA hc hd, fun n => ?_⟩
  have h := And.intro (coordinates_le n) (coordinates_not_le n)
  refine ⟨h, ?_⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  rwa [covLE_congr e, covLE_congr e]

end Arche.Lessons.CoveringDimension.Sum
