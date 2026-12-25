import Arche.Developments.FromOutside.Claim3
import Arche.Lessons.First.W4Topology.Boundary
import Mathlib.Topology.Algebra.Order.Archimedean

set_option autoImplicit false

open Set

namespace Arche.Developments.FromOutside

open Arche.Lessons.First.W4Topology.Boundary (boundary)

/-!
Certificate for the claim `m6` of `dev.top.nearness.touching.from-outside`: the proof in writing and the
three problems. The boundary is `frontier A`, by definition the closure without the interior.
-/

/-- The proof in writing: an open set and the interior of its closure have the same closure. -/
theorem same_closure {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    U ⊆ interior (closure U) ∧ closure (interior (closure U)) = closure U := by
  have h : U ⊆ interior (closure U) := interior_maximal subset_closure hU
  exact ⟨h, Subset.antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono h)⟩

/-- The closure of a subgroup, proved as in the text, from the continuity of `x ↦ x + a` and
`x ↦ -x` only. -/
theorem closure_subgroup (H : AddSubgroup ℝ) :
    ∃ K : AddSubgroup ℝ, (K : Set ℝ) = closure (H : Set ℝ) := by
  have right (a : ℝ) : Continuous fun x : ℝ => x + a := by fun_prop
  have left (a : ℝ) : Continuous fun x : ℝ => a + x := by simpa only [add_comm] using right a
  have step {x h : ℝ} (hx : x ∈ closure (H : Set ℝ)) (hh : h ∈ H) : x + h ∈ closure (H : Set ℝ) :=
    map_mem_closure (f := fun x => x + h) (right h) hx fun y hy => H.add_mem hy hh
  refine ⟨{ carrier := closure H, zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    rw [← closure_closure]
    exact map_mem_closure (f := fun y => x + y) (left x) hy fun h hh => step hx hh
  · exact subset_closure H.zero_mem
  · intro x hx
    exact map_mem_closure continuous_neg hx fun y hy => H.neg_mem hy

/-- A finite set in any space: its closure consists of the points that touch one of its points. -/
theorem closure_finite {X : Type*} [TopologicalSpace X] {A : Set X} (hA : A.Finite) :
    closure A = {x | ∃ a ∈ A, x ∈ closure {a}} := by
  conv_lhs => rw [← biUnion_of_singleton A, hA.closure_biUnion]
  ext x
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]

theorem Claim6.certificate :
    -- (0) the proof in writing
    ((∀ (X : Type*) [TopologicalSpace X] (U : Set X), IsOpen U →
        U ⊆ interior (closure U) ∧ closure (interior (closure U)) = closure U) ∧
      IsOpen (Ioo (0 : ℝ) 1 ∪ Ioo 1 2) ∧ closure (Ioo (0 : ℝ) 1 ∪ Ioo 1 2) = Icc 0 2 ∧
      interior (closure (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)) = Ioo 0 2 ∧
      Ioo (0 : ℝ) 2 ≠ Ioo 0 1 ∪ Ioo 1 2) ∧
    -- (1) the boundary of a boundary
    ((∀ (X : Type*) [TopologicalSpace X] (A : Set X),
        (frontier A = ∅ ↔ IsOpen A ∧ IsClosed A) ∧ IsClosed (frontier A) ∧
        frontier (frontier (frontier A)) = frontier (frontier A)) ∧
      frontier (range ((↑) : ℚ → ℝ)) = univ ∧ frontier (frontier (range ((↑) : ℚ → ℝ))) = ∅) ∧
    -- (2) the closure of a subgroup
    (∀ H : AddSubgroup ℝ, (∃ K : AddSubgroup ℝ, (K : Set ℝ) = closure (H : Set ℝ)) ∧
      ((∀ r > 0, ∃ h ∈ H, 0 < h ∧ h < r) → closure (H : Set ℝ) = univ)) ∧
    -- (3) finite spaces
    ((∀ (X : Type*) [TopologicalSpace X] [Finite X],
        (∀ x : X, x ∈ closure {x}) ∧
        (∀ x y z : X, x ∈ closure {y} → y ∈ closure {z} → x ∈ closure {z}) ∧
        ∀ A : Set X, closure A = {x | ∃ a ∈ A, x ∈ closure {a}}) ∧
      (∀ x a : ℝ, x ∈ closure {a} ↔ x = a) ∧
      (0 : ℝ) ∈ closure (⋃ (n : ℕ) (_ : 1 ≤ n), {1 / (n : ℝ)})) := by
  have cl : closure (Ioo (0 : ℝ) 1 ∪ Ioo 1 2) = Icc 0 2 := by
    rw [closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  refine ⟨⟨fun X _ U hU => same_closure hU, isOpen_Ioo.union isOpen_Ioo, cl, ?_, fun h => ?_⟩,
    ⟨fun X _ A => ⟨(boundary.1 X A).1, (boundary.1 X A).2.1.1, (boundary.1 X A).2.2⟩,
      boundary.{0}.2.1, boundary.{0}.2.2.1⟩,
    fun H => ⟨closure_subgroup H, fun h => ?_⟩,
    ⟨fun X _ _ => ⟨fun x => subset_closure rfl, fun x y z hx hy =>
      closure_minimal (singleton_subset_iff.2 hy) isClosed_closure hx,
      fun A => closure_finite A.toFinite⟩, fun x a => ?_, zero_touches_fractions⟩⟩
  · rw [cl, interior_Icc]
  · have : (1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∪ Ioo 1 2 := h ▸ ⟨one_pos, one_lt_two⟩
    rcases this with k | k
    exacts [lt_irrefl _ k.2, lt_irrefl _ k.1]
  · exact (H.dense_of_not_isolated_zero h).closure_eq
  · rw [closure_singleton, mem_singleton_iff]

end Arche.Developments.FromOutside
