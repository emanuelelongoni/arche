import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Lessons.Products.WhichTransversalsAreSubgroups

set_option maxHeartbeats 2000000

-- For two cosets, a subgroup transversal is determined by its unique outside point.
variable {G : Type*} [Group G] (N : Subgroup G)

def transversal (H : Subgroup G) :=
  (∃! h : G, h ∈ H ∧ h ∈ N) ∧ (∃! h : G, h ∈ H ∧ h ∉ N)

def pair (x : G) (hx : x*x = 1) : Subgroup G where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp_all
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hx)

theorem certificate :
    ∃ e : {x : G // x ∉ N ∧ x*x = 1} ≃ {H : Subgroup G // transversal N H},
      ∀ x y, y ∈ (e x).val ↔ y = 1 ∨ y = x.val := by
  let f : {x : G // x ∉ N ∧ x*x = 1} → {H : Subgroup G // transversal N H} :=
    fun x => ⟨pair x.val x.property.2, by
      constructor
      · refine ⟨1, ⟨Or.inl rfl,N.one_mem⟩, ?_⟩
        rintro y ⟨(rfl | rfl),hy⟩
        · rfl
        · exact (x.property.1 hy).elim
      · refine ⟨x.val, ⟨Or.inr rfl,x.property.1⟩, ?_⟩
        rintro y ⟨(rfl | rfl),hy⟩
        · exact (hy N.one_mem).elim
        · rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · intro x y he
    apply Subtype.ext
    have hm : x.val ∈ (f y).val := he ▸ (show x.val ∈ (f x).val from Or.inr rfl)
    exact (f y).property.2.unique ⟨hm,x.property.1⟩ ⟨Or.inr rfl,y.property.1⟩
  · rintro ⟨H,hi,ho⟩
    obtain ⟨x,⟨hx,hout⟩,hu⟩ := ho
    have split : ∀ y ∈ H, y = 1 ∨ y = x := by
      intro y hy
      by_cases h : y ∈ N
      · exact Or.inl (hi.unique ⟨hy,h⟩ ⟨H.one_mem,N.one_mem⟩)
      · exact Or.inr (hu y ⟨hy,h⟩)
    have sq : x*x = 1 := by
      rcases split _ (H.mul_mem hx hx) with h | h
      · exact h
      · have : x = 1 := mul_left_cancel (h.trans (mul_one x).symm)
        exact (hout (this.symm ▸ N.one_mem)).elim
    refine ⟨⟨x,hout,sq⟩, Subtype.ext ?_⟩
    change pair x sq = H
    ext y
    exact ⟨fun h => Or.elim h (fun e => e.symm ▸ H.one_mem) (fun e => e.symm ▸ hx), split y⟩

#print axioms certificate
end Arche.Lessons.Products.WhichTransversalsAreSubgroups
