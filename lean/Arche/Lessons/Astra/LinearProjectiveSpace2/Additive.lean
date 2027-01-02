import Arche.Lessons.Astra.LinearProjectiveSpace2.Shared

namespace Arche.Lessons.Astra.LinearProjectiveSpace2.Additive
open Plane Shared Equiv.Perm
open scoped Classical

/-- Extend across zero. For distinct points the third point records the sum. -/
theorem additive (σ : col) (x y : V) :
    ofSubtype σ.val (x+y) = ofSubtype σ.val x + ofSubtype σ.val y := by
  have z : ofSubtype σ.val (0 : V) = 0 := ofSubtype_apply_of_not_mem _ (by simp)
  by_cases hx : x = 0
  · rw [hx,zero_add,z,zero_add]
  by_cases hy : y = 0
  · rw [hy,add_zero,z,add_zero]
  by_cases h : x = y
  · rw [h,Plane.add_self,z,Plane.add_self]
  let a : P := ⟨x,hx⟩
  let b : P := ⟨y,hy⟩
  have hab : a ≠ b := fun e => h (congrArg Subtype.val e)
  let c : P := ⟨x+y,Plane.sum_ne hab⟩
  have ht := mem_col.mp σ.property {a,b,c} ⟨a,b,c,hab,rfl,rfl⟩
  rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton] at ht
  rw [ofSubtype_apply_of_mem σ.val (Plane.sum_ne hab),ofSubtype_apply_of_mem σ.val hx,
    ofSubtype_apply_of_mem σ.val hy]
  exact third (σ.val.injective.ne hab) ht

theorem onto : Function.Surjective action := by
  intro σ
  have z : ofSubtype σ.val (0 : V) = 0 := ofSubtype_apply_of_not_mem _ (by simp)
  let e : V ≃ₗ[K] V :=
    { toEquiv := ofSubtype σ.val
      map_add' := additive σ
      map_smul' := by
        intro k x
        change ofSubtype σ.val (k • x) = k • ofSubtype σ.val x
        rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) k with rfl | rfl
        · rw [zero_smul,zero_smul,z]
        · rw [one_smul,one_smul] }
  obtain ⟨g,hg⟩ := act.surjective e
  refine ⟨g, Subtype.ext (Equiv.ext fun p => Subtype.ext ?_)⟩
  change act g p.val = (σ.val p).val
  rw [hg]
  exact ofSubtype_apply_coe σ.val p

theorem certificate : Incidence ∧ Result := ⟨incidence,conclude onto⟩

end Arche.Lessons.Astra.LinearProjectiveSpace2.Additive
