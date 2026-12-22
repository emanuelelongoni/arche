import Mathlib.GroupTheory.Index

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check08

open Subgroup

private theorem relative {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (H K : Subgroup G) (a : f.ker ≤ H) (b : H ≤ K) :
    H.relIndex K = (H.map f).relIndex (K.map f) ∧
    ((H.subgroupOf K).Normal ↔ ((H.map f).subgroupOf (K.map f)).Normal) := by
  rw [relIndex_map_map, sup_eq_left.mpr a, sup_eq_left.mpr (a.trans b),
    normal_subgroupOf_iff b, normal_subgroupOf_iff (map_mono b)]
  refine ⟨rfl, ?_, ?_⟩
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h x y hx hy, by simp⟩
  · intro h x y hx hy
    have t := h (f x) (f y) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [← comap_map_eq_self a]
    simpa only [mem_comap, map_mul, map_inv] using t

private theorem cosets {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (H K : Subgroup G) (a : f.ker ≤ H) :
    Nonempty ((K ⧸ H.subgroupOf K) ≃
      ((K.map f) ⧸ (H.map f).subgroupOf (K.map f))) := by
  let q : K → K.map f := fun k => ⟨f k, k, k.property, rfl⟩
  have chain {x y : K} : (x : K ⧸ H.subgroupOf K) = y ↔
      (q x : (K.map f) ⧸ (H.map f).subgroupOf (K.map f)) = q y := by
    rw [QuotientGroup.eq, QuotientGroup.eq]
    change (x : G)⁻¹ * y.val ∈ H ↔ (f x.val)⁻¹ * f y.val ∈ H.map f
    rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, comap_map_eq_self a]
  let F : K ⧸ H.subgroupOf K → (K.map f) ⧸ (H.map f).subgroupOf (K.map f) :=
    Quotient.lift (fun x => (q x : (K.map f) ⧸ (H.map f).subgroupOf (K.map f)))
      (fun _ _ h => chain.mp (Quotient.sound h))
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · exact fun x y => Quotient.inductionOn₂ x y (fun _ _ h => chain.mpr h)
  · intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      obtain ⟨_, k, hk, rfl⟩ := y
      exact ⟨QuotientGroup.mk (⟨k, hk⟩ : K), rfl⟩

theorem certificate {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (H K : Subgroup G) (a : f.ker ≤ H) (b : H ≤ K) :
    (∀ B : Subgroup Q, f.ker ≤ B.comap f) ∧
    (H.map f).comap f = H ∧
    ((∀ B : Subgroup Q, (B.comap f).map f = B) ↔ Function.Surjective f) ∧
    (f.range = ⊤ ↔ Function.Surjective f) ∧
    Nonempty ((K ⧸ H.subgroupOf K) ≃
      ((K.map f) ⧸ (H.map f).subgroupOf (K.map f))) ∧
    H.relIndex K = (H.map f).relIndex (K.map f) ∧
    ((H.subgroupOf K).Normal ↔ ((H.map f).subgroupOf (K.map f)).Normal) := by
  refine ⟨?_, comap_map_eq_self a, ⟨?_, fun h => map_comap_eq_self_of_surjective h⟩,
    MonoidHom.range_eq_top, cosets f H K a, relative f H K a b⟩
  · intro B x hx
    change f x ∈ B
    rw [show f x = 1 from hx]
    exact B.one_mem
  · intro h
    apply MonoidHom.range_eq_top.mp
    simpa only [comap_top, Subgroup.map_top] using h ⊤

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check08
