import Mathlib

namespace Arche.Lessons.ExactSequences.EnoughInjectives

open Function
universe u v
variable {R : Type u} [Ring R] {D : Type*} [AddCommGroup D]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {M : Type*} [AddCommGroup M] [Module R M]

local instance action : Module R (R →+ D) where
  smul r f := { toFun := fun s => f (s * r)
                map_zero' := by simp
                map_add' := by simp [add_mul] }
  one_smul f := AddMonoidHom.ext fun s => congrArg f (mul_one s)
  mul_smul r t f := AddMonoidHom.ext fun s => congrArg f (mul_assoc s r t).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul r t f := AddMonoidHom.ext fun s => by
    change f (s * (r + t)) = f (s*r) + f (s*t)
    rw [mul_add,map_add]
  zero_smul f := AddMonoidHom.ext fun s => by
    change f (s * 0) = 0
    simp

def transpose (j : M →+ D) : M →ₗ[R] (R →+ D) where
  toFun x := { toFun := fun r => j (r • x)
               map_zero' := by simp
               map_add' := by simp [add_smul] }
  map_add' x y := AddMonoidHom.ext fun r => by
    change j (r • (x+y)) = j (r • x) + j (r • y)
    rw [smul_add,map_add]
  map_smul' r x := AddMonoidHom.ext fun s => congrArg j (mul_smul s r x).symm

theorem extend [DivisibleBy D ℤ] (A : Submodule R B) (f : A →ₗ[R] (R →+ D)) :
    ∃ g : B →ₗ[R] (R →+ D), g.comp A.subtype = f := by
  let f₀ : A →+ D := {
    toFun := fun a => f a 1
    map_zero' := by simp
    map_add' := by simp }
  have recover (a : A) (s : R) : f₀ (s • a) = f a s := by
    change f (s • a) 1 = _
    rw [map_smul]
    exact congrArg (f a) (one_mul s)
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom
    A.subtype.toAddMonoidHom A.subtype_injective f₀
  exact ⟨transpose g, LinearMap.ext fun a => AddMonoidHom.ext fun s =>
    (DFunLike.congr_fun hg (s • a)).trans (recover a s)⟩

/-- mod.exact.enough-injectives.proof. Embed by evaluation in a divisible
group and transpose. The extension property holds for every ambient B. -/
theorem certificate (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module R E) (i : M →ₗ[R] E),
      Injective i ∧ ∀ (B : Type (max u v)) [AddCommGroup B] [Module R B]
        (A : Submodule R B) (f : A →ₗ[R] E), ∃ g : B →ₗ[R] E, g.comp A.subtype = f := by
  let T := CharacterModule M → AddCircle (1 : ℚ)
  let j : M →+ T := {
    toFun := fun x c => c x
    map_zero' := funext fun c => map_zero c
    map_add' := fun x y => funext fun c => map_add c x y }
  have inj : Injective j := (injective_iff_map_eq_zero j).mpr fun x h =>
    CharacterModule.eq_zero_of_character_apply (fun c => congrFun h c)
  refine ⟨R →+ T,inferInstance,action,transpose j,?_,fun _ _ _ => extend⟩
  intro x y h
  apply inj
  have hh : j ((1 : R) • x) = j ((1 : R) • y) := DFunLike.congr_fun h 1
  simpa using hh
end Arche.Lessons.ExactSequences.EnoughInjectives
