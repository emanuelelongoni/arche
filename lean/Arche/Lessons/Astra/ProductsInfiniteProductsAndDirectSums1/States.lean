import Mathlib
import Arche.Drills.Items.Switches


namespace Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums1.States

open Arche.Drills.Items.Switches
abbrev Q := P ⧸ W
def oddOn : P := fun i => if i.val % 2 = 1 then 1 else 0
def evenOn : P := fun i => if i.val % 2 = 1 then 0 else 1

lemma smallW : Countable W := by
  classical
  let f : W → Finset ℕ+ := fun x => (show {i | x.val i ≠ 0}.Finite from x.property).toFinset
  suffices Function.Injective f from this.countable
  intro x y he
  apply Subtype.ext
  funext i
  have e : x.val i ≠ 0 ↔ y.val i ≠ 0 := by
    simpa [f] using (show i ∈ f x ↔ i ∈ f y by rw [he])
  exact (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ e

lemma largeW : Infinite W := by
  let f : ℕ+ → W := fun i => ⟨Pi.single i (1 : ZMod 2),(Set.finite_singleton i).subset (fun j hj => by
    by_contra e
    exact hj (by simp [Pi.single_eq_of_ne (show j ≠ i from e)]))⟩
  apply Infinite.of_injective f
  intro i j h
  by_contra e
  have a := congrFun (congrArg Subtype.val h) i
  simp [f,Pi.single_eq_of_ne e] at a

lemma big : Uncountable Q := by
  have : Countable W := smallW
  rw [← not_countable_iff]
  intro cnt
  have : Countable P := (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := W)).injective.countable
  obtain ⟨f,h⟩ := exists_surjective_nat P
  obtain ⟨n,e⟩ := h (fun i => f (i.val-1) i + 1)
  have a := congrFun e ⟨n+1,by omega⟩
  simp at a

lemma different : (oddOn : Q) ≠ (evenOn : Q) := by
  intro e
  have h : {i | (-oddOn + evenOn) i ≠ 0}.Finite := QuotientAddGroup.eq.mp e
  have eq : {i | (-oddOn + evenOn) i ≠ 0} = Set.univ := by
    ext i
    simp [oddOn,evenOn]
    split <;> simp
  exact Set.infinite_univ (eq ▸ h)

theorem certificate :
    IsLeast {m : ℕ | 0 < m ∧ ∀ x : Q, m • x = 0} 2 ∧ Uncountable Q ∧
    (oddOn : Q) ≠ (evenOn : Q) ∧
    ∀ q : Q, Countable {x : P // (x : Q) = q} ∧ Infinite {x : P // (x : Q) = q} := by
  refine ⟨⟨⟨by decide,?_⟩,?_⟩,big,different,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
    have e : 2 • y = 0 := by
      funext i
      exact (by decide : ∀ a : ZMod 2, 2 • a = 0) (y i)
    exact (map_nsmul (QuotientAddGroup.mk' W) 2 y).symm.trans (by rw [e,map_zero])
  · rintro m ⟨p,h⟩
    by_contra! hlt
    obtain rfl : m = 1 := by omega
    simp only [one_smul] at h
    exact different ((h _).trans (h _).symm)
  · intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
    let e : {y : P // (y : Q) = (x : Q)} ≃ W := by
      refine ⟨fun y => ⟨-x + y.val,QuotientAddGroup.eq.mp y.property.symm⟩,
        fun w => ⟨x + w.val, (QuotientAddGroup.eq.mpr (by simp)).symm⟩,?_,?_⟩
      · intro y; exact Subtype.ext (add_neg_cancel_left _ _)
      · intro w; exact Subtype.ext (neg_add_cancel_left _ _)
    have : Infinite W := largeW
    exact ⟨e.countable_iff.mpr smallW, Infinite.of_injective _ e.symm.injective⟩

end Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums1.States
