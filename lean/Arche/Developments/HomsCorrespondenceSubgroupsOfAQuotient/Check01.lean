import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Basic

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check01

open Subgroup

abbrev S := Equiv.Perm (Fin 3)
def T : Subgroup S where
  carrier := {g | g 2 = 2}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x (y 2) = 2
    rw [show y 2 = 2 from hy]
    exact hx
  inv_mem' := by
    intro x hx
    change x.symm 2 = 2
    exact x.symm_apply_eq.mpr (Eq.symm hx)

private theorem bad : ¬ T.Normal := by
  intro h
  have t := h.conj_mem (Equiv.swap 0 1) (by change Equiv.swap (0 : Fin 3) 1 2 = 2; decide)
    (Equiv.swap 0 2)
  exact (by decide : ¬ ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 *
    (Equiv.swap 0 2)⁻¹ : S) 2 = 2)) t

theorem certificate {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (A N : Subgroup G) [N.Normal] (L : Subgroup Q) [L.Normal] :
    (∃ B : Subgroup Q, (B : Set Q) = f '' (A : Set G)) ∧
    ¬ (((T.map (MonoidHom.id S)).subgroupOf (MonoidHom.id S).range).Normal) ∧
    ((N.map f).subgroupOf f.range).Normal ∧
    ((⊤ : Subgroup T).Normal ∧ ¬ ((⊤ : Subgroup T).map T.subtype).Normal) ∧
    (L.comap f).Normal := by
  refine ⟨⟨A.map f, rfl⟩, ?_, ?_, ⟨inferInstance, ?_⟩, inferInstance⟩
  · rw [Subgroup.map_id, normal_subgroupOf_iff (show T ≤ (MonoidHom.id S).range from
      fun x _ => ⟨x, rfl⟩)]
    exact fun h => bad ⟨fun x hx y => h x y hx ⟨y, rfl⟩⟩
  · rw [normal_subgroupOf_iff (N.map_le_range f)]
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, (inferInstance : N.Normal).conj_mem x hx y, by simp⟩
  · have e : (⊤ : Subgroup T).map T.subtype = T := by
      ext x
      exact ⟨fun ⟨y, _, h⟩ => h ▸ y.property, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
    rw [e]
    exact bad

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check01
