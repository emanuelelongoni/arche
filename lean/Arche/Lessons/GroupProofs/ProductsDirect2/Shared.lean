import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.Shared

variable {I : Type*}

/-- The direct sum (restricted direct product) of a family of groups: the subgroup of the full direct
product formed by the families `f` whose support `{i | f i ≠ 1}` is finite. -/
@[to_additive directSumAdd /-- The direct sum of a family of additive groups: the families whose
support `{i | f i ≠ 0}` is finite. -/]
def directSum (G : I → Type*) [∀ i, Group (G i)] : Subgroup (∀ i, G i) where
  carrier := {f | {i | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    refine (hf.union hg).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [Pi.mul_apply, h.1, h.2, one_mul])
  inv_mem' := by
    intro f hf
    exact hf.subset fun i hi h => hi (by rw [Pi.inv_apply, h, inv_one])

@[to_additive mem_directSumAdd]
theorem mem_directSum {G : I → Type*} [∀ i, Group (G i)] {f : ∀ i, G i} :
    f ∈ directSum G ↔ {i | f i ≠ 1}.Finite := Iff.rfl

end Arche.Lessons.GroupProofs.ProductsDirect2.Shared
