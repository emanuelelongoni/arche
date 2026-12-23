import Mathlib

namespace Arche.Lessons.ExactSequences.FalseProjective

open Function
/-- mod.exact.false-projective.witness. The two coordinate ideals and the
nonzero annihilator of the first. -/
theorem certificate (k : Type*) [Field k] :
    ∃ P Q : Ideal (k × k), (∀ x, x ∈ P ↔ x.2 = 0) ∧ (∀ x, x ∈ Q ↔ x.1 = 0) ∧
      IsCompl P Q ∧ Module.Projective (k × k) P ∧ ¬ Module.Free (k × k) P := by
  let P := RingHom.ker (RingHom.snd k k)
  let Q := RingHom.ker (RingHom.fst k k)
  have left (x : k × k) : x ∈ P ↔ x.2 = 0 := Iff.rfl
  have right (x : k × k) : x ∈ Q ↔ x.1 = 0 := Iff.rfl
  have split : IsCompl P Q := by
    constructor
    · exact Submodule.disjoint_def.mpr fun x hx hy => Prod.ext ((right x).mp hy) ((left x).mp hx)
    · apply codisjoint_iff.mpr
      apply Submodule.eq_top_iff'.mpr
      intro x
      exact Submodule.mem_sup.mpr ⟨(x.1,0),rfl,(0,x.2),rfl,by simp⟩
  let r : (k × k) →ₗ[k × k] P :=
    (LinearMap.toSpanSingleton (k × k) (k × k) (1,0)).codRestrict P
      (fun x => (left _).mpr (mul_zero x.2))
  have proj := Module.Projective.of_split P.subtype r (by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext (mul_one x.val.1)
      ((mul_zero x.val.2).trans ((left _).mp x.property).symm)))
  refine ⟨P,Q,left,right,split,proj,?_⟩
  intro free
  let b := Module.Free.chooseBasis (k × k) P
  let x : P := ⟨(1,0),rfl⟩
  have nz : x ≠ 0 := fun h => one_ne_zero (α := k) (congrArg (fun z : P => z.val.1) h)
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff b.repr b.repr.injective).mpr nz)
  let a : k × k := (0,1)
  have kill : a • b i = 0 := Subtype.ext (Prod.ext (zero_mul _)
    ((one_mul _).trans ((left _).mp (b i).property)))
  have eq := congrArg (fun y => b.repr y i) kill
  simp [b.repr_self, a] at eq
end Arche.Lessons.ExactSequences.FalseProjective
