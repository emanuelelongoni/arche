import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Exact
noncomputable section
variable {R A B C P : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup P] [Module R A] [Module R B] [Module R C] [Module R P]

theorem certificate [Module.Projective R P] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : Function.Exact f g) :
    Function.Exact (fun u : P →ₗ[R] A => f.comp u) (fun v : P →ₗ[R] B => g.comp v) := by
  intro v
  constructor
  · intro hv
    have mem (p : P) : v p ∈ f.range :=
      (h (v p)).mp (DFunLike.congr_fun hv p)
    obtain ⟨u,hu⟩ := Module.projective_lifting_property f.rangeRestrict
      (v.codRestrict f.range mem) f.surjective_rangeRestrict
    exact ⟨u, LinearMap.ext fun p => congrArg Subtype.val (DFunLike.congr_fun hu p)⟩
  · rintro ⟨u,rfl⟩
    exact LinearMap.ext fun p => (h _).mpr ⟨u p,rfl⟩
end
end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Exact
