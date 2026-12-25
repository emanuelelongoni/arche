import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Basis.Basic

set_option autoImplicit false

/-!
The wall opposite to a basis vector, and the distances from it. Used by the certificates of `m3` and
`m4` of `dev.ana.near.nested.nowhere-to-meet`.
-/

namespace Arche.Developments.NowhereToMeet

open Metric

variable {K V ι : Type*} [NormedField K] [NormedAddCommGroup V] [NormedSpace K V]

/-- The wall opposite to `b i`: the span of the `b j` with `j ≠ i`. -/
noncomputable def wall (b : Module.Basis ι K V) (i : ι) : Submodule K V :=
  Submodule.span K (Set.range (b ∘ (Subtype.val : {j // j ≠ i} → ι)))

/-- The distance `δ i` of `b i` from its wall. -/
noncomputable def delta (b : Module.Basis ι K V) (i : ι) : ℝ := infDist (b i) (wall b i)

/-- One half of `infDist_smul_add`: stretching by `t` and moving along `W` does not increase the
distance from `W` by more than the factor `‖t‖`. -/
theorem infDist_smul_add_le (W : Submodule K V) {t : K} (ht : t ≠ 0) (x : V) {r : V} (hr : r ∈ W) :
    infDist (t • x + r) W ≤ ‖t‖ * infDist x W := by
  rw [← div_le_iff₀' (norm_pos_iff.2 ht), le_infDist ⟨0, W.zero_mem⟩]
  intro w hw
  rw [div_le_iff₀' (norm_pos_iff.2 ht), ← dist_smul₀, ← dist_add_right _ _ r]
  exact infDist_le_dist_of_mem (W.add_mem (W.smul_mem t hw) hr)

/-- The point `t • x + r` with `r` in `W` is `‖t‖` times as far from `W` as `x`. -/
theorem infDist_smul_add (W : Submodule K V) (t : K) (x : V) {r : V} (hr : r ∈ W) :
    infDist (t • x + r) W = ‖t‖ * infDist x W := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, zero_add, norm_zero, zero_mul]
    exact infDist_zero_of_mem hr
  refine le_antisymm (infDist_smul_add_le W ht x hr) ?_
  have h := infDist_smul_add_le W (inv_ne_zero ht) (t • x + r) (W.neg_mem (W.smul_mem t⁻¹ hr))
  rw [smul_add, inv_smul_smul₀ ht, add_neg_cancel_right, norm_inv] at h
  rwa [inv_mul_eq_div, le_div_iff₀' (norm_pos_iff.2 ht)] at h

variable [Fintype ι]

/-- Every vector is its `i`th part and a vector in the wall opposite to `b i`. -/
theorem split (b : Module.Basis ι K V) (i : ι) (t : ι → K) :
    ∃ r ∈ wall b i, ∑ j, t j • b j = t i • b i + r := by
  classical
  refine ⟨∑ j ∈ Finset.univ.erase i, t j • b j, Submodule.sum_mem _ fun j hj => ?_,
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.ne_of_mem_erase hj⟩, rfl⟩)

/-- The height above the wall. -/
theorem height (b : Module.Basis ι K V) (i : ι) (t : ι → K) :
    infDist (∑ j, t j • b j) (wall b i) = ‖t i‖ * delta b i := by
  obtain ⟨r, hr, e⟩ := split b i t
  rw [e, infDist_smul_add _ _ _ hr, delta]

omit [Fintype ι] in
/-- The distance from a wall is at most the length, because the wall contains 0. -/
theorem height_le (b : Module.Basis ι K V) (i : ι) (v : V) : infDist v (wall b i) ≤ ‖v‖ := by
  simpa using infDist_le_dist_of_mem (x := v) (wall b i).zero_mem

end Arche.Developments.NowhereToMeet
