import Mathlib

namespace Arche.Lessons.ExactSequences.Hom

open Function
variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {M : Type*} [AddCommGroup M] [Module R M]

private theorem descend (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (e : Exact f g) (p : Surjective g) :
    Injective (fun u : C →ₗ[R] M => u.comp g) ∧
    Exact (fun u : C →ₗ[R] M => u.comp g) (fun v => v.comp f) := by
  constructor
  · intro u v huv
    apply LinearMap.ext
    intro c
    obtain ⟨b,rfl⟩ := p c
    exact DFunLike.congr_fun huv b
  · intro v
    constructor
    · intro hv
      have k : g.ker ≤ v.ker := by
        intro b hb
        obtain ⟨a,rfl⟩ := (e b).mp hb
        exact DFunLike.congr_fun hv a
      refine ⟨LinearMap.liftOfSurjective p ⟨v,k⟩, ?_⟩
      apply LinearMap.ext
      intro b
      exact LinearMap.equivOfSurjective_apply p k
    · rintro ⟨u,rfl⟩
      apply LinearMap.ext
      intro a
      simp [e.apply_apply_eq_zero]

/-- mod.exact.hom.proof. Both left exact sequences of additive groups. -/
theorem homExact (f : A →ₗ[R] B) (g : B →ₗ[R] C) (e : Exact f g) :
    (Injective f → Injective (fun u : M →ₗ[R] A => f.comp u) ∧
      Exact (fun u : M →ₗ[R] A => f.comp u) (fun v => g.comp v)) ∧
    (Surjective g → Injective (fun u : C →ₗ[R] M => u.comp g) ∧
      Exact (fun u : C →ₗ[R] M => u.comp g) (fun v => v.comp f)) := by
  refine ⟨fun i => ⟨?_, ?_⟩, descend f g e⟩
  · intro u v huv
    exact LinearMap.ext fun m => i (DFunLike.congr_fun huv m)
  · intro v
    constructor
    · intro hv
      have lifts (m : M) : ∃ a, f a = v m := (e _).mp (DFunLike.congr_fun hv m)
      choose u hu using lifts
      let t : M →ₗ[R] A := {
        toFun := u
        map_add' := by intros; apply i; simp [hu]
        map_smul' := by intros; apply i; simp [hu] }
      exact ⟨t, LinearMap.ext hu⟩
    · rintro ⟨u,rfl⟩
      exact LinearMap.ext fun m => e.apply_apply_eq_zero (u m)
end Arche.Lessons.ExactSequences.Hom
