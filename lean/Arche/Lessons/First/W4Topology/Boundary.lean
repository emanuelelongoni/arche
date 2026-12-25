import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic

/-!
# The boundary of a boundary

Certificate for `x.top.nearness.boundary.solution`, along its five steps. The boundary is
`frontier A`, by definition `closure A \ interior A`. Mathlib's lemmas about `frontier` are not used.
-/

namespace Arche.Lessons.First.W4Topology.Boundary

open Set

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Step 1: the boundary is empty exactly if the set is open and closed. -/
theorem boundary_empty_iff (A : Set X) : frontier A = ∅ ↔ IsOpen A ∧ IsClosed A := by
  change closure A \ interior A = ∅ ↔ _
  rw [sdiff_eq_empty]
  constructor
  · intro h
    have h1 : interior A = A := Subset.antisymm interior_subset (subset_closure.trans h)
    have h2 : closure A = A := Subset.antisymm (h.trans interior_subset) subset_closure
    exact ⟨h1 ▸ isOpen_interior, h2 ▸ isClosed_closure⟩
  · rintro ⟨ho, hc⟩
    rw [ho.interior_eq, hc.closure_eq]

/-- Step 2: the boundary is the intersection of two closed sets. -/
theorem boundary_closed (A : Set X) : IsClosed (frontier A) := by
  have h : frontier A = closure A ∩ (interior A)ᶜ := rfl
  rw [h]
  exact isClosed_closure.inter isOpen_interior.isClosed_compl

/-- Step 2: for a closed set `F` the boundary is `F \ F°`. -/
theorem boundary_of_closed {F : Set X} (hF : IsClosed F) : frontier F = F \ interior F := by
  change closure F \ interior F = _
  rw [hF.closure_eq]

/-- Step 2: the boundary of the boundary lies in the boundary. -/
theorem boundary_boundary_subset (A : Set X) : frontier (frontier A) ⊆ frontier A := by
  rw [boundary_of_closed (boundary_closed A)]
  exact sdiff_subset

/-- Step 3: the rational numbers have the boundary `ℝ`, which has the boundary `∅`. -/
theorem boundary_rationals :
    frontier (range ((↑) : ℚ → ℝ)) = univ ∧ frontier (frontier (range ((↑) : ℚ → ℝ))) = ∅ := by
  have hclosure : closure (range ((↑) : ℚ → ℝ)) = univ := by
    refine eq_univ_of_forall fun x => Metric.mem_closure_iff.2 fun r hr => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x < x + r by linarith)
    refine ⟨q, mem_range_self q, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hinterior : interior (range ((↑) : ℚ → ℝ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    obtain ⟨y, hy, h1, h2⟩ := exists_irrational_btwn (show x < x + r by linarith)
    have hyb : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hy (interior_subset (hball hyb))
  have h : frontier (range ((↑) : ℚ → ℝ)) = univ := by
    change closure _ \ interior _ = _
    rw [hclosure, hinterior, sdiff_empty]
  refine ⟨h, ?_⟩
  rw [h]
  exact (boundary_empty_iff _).2 ⟨isOpen_univ, isClosed_univ⟩

/-- Step 4: the boundary `G` of a closed set `F` has no interior points, and `∂G = G`. -/
theorem boundary_of_closed_stable {F : Set X} (hF : IsClosed F) :
    interior (frontier F) = ∅ ∧ frontier (frontier F) = frontier F := by
  have hG := boundary_of_closed hF
  have hsub : interior (frontier F) ⊆ interior F := by
    apply interior_maximal _ isOpen_interior
    exact interior_subset.trans (hG ▸ sdiff_subset)
  have hempty : interior (frontier F) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hxG : x ∈ F \ interior F := hG ▸ interior_subset hx
    exact hxG.2 (hsub hx)
  refine ⟨hempty, ?_⟩
  rw [boundary_of_closed (boundary_closed F), hempty, sdiff_empty]

/-- Certifies `x.top.nearness.boundary.solution`, parts (a) to (c), with the set `ℚ` for (b). -/
theorem boundary :
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X),
      (frontier A = ∅ ↔ IsOpen A ∧ IsClosed A) ∧
      (IsClosed (frontier A) ∧ frontier (frontier A) ⊆ frontier A) ∧
      frontier (frontier (frontier A)) = frontier (frontier A)) ∧
    (frontier (range ((↑) : ℚ → ℝ)) = univ ∧
      frontier (frontier (range ((↑) : ℚ → ℝ))) = ∅ ∧
      frontier (frontier (range ((↑) : ℚ → ℝ))) ≠ frontier (range ((↑) : ℚ → ℝ))) := by
  refine ⟨fun X _ A => ⟨boundary_empty_iff A, ⟨boundary_closed A, boundary_boundary_subset A⟩,
    (boundary_of_closed_stable (boundary_closed A)).2⟩, boundary_rationals.1,
    boundary_rationals.2, ?_⟩
  rw [boundary_rationals.2, boundary_rationals.1]
  exact empty_ne_univ

end Arche.Lessons.First.W4Topology.Boundary
