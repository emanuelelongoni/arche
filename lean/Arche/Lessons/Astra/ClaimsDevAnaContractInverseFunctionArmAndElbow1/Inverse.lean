import Mathlib

open Filter Set Metric Topology
open scoped NNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem m4 [FiniteDimensional ℝ E] :
    (∀ (f g : E → E) (a : E), DifferentiableAt ℝ f a → DifferentiableAt ℝ g (f a) →
      (∀ᶠ x in 𝓝 a, g (f x) = x) → Function.Bijective (fderiv ℝ f a)) ∧
    (∀ g : ℝ → ℝ, (∀ x : ℝ, g (x^3) = x) → ¬ DifferentiableAt ℝ g 0) := by
  constructor
  · intro f g a hf hg he
    have h := (hg.hasFDerivAt.comp a hf.hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq (show g ∘ f =ᶠ[𝓝 a] id from he))
    have hi : Function.LeftInverse (fderiv ℝ g (f a)) (fderiv ℝ f a) :=
      fun x => DFunLike.congr_fun h x
    exact ⟨hi.injective, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ f a).toLinearMap)).mp hi.injective⟩
  · intro g h hg
    have hd : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
      simpa using! (hasDerivAt_id' (0:ℝ)).pow 3
    have hg' : HasDerivAt g (deriv g 0) ((0:ℝ)^3) := by simpa using hg.hasDerivAt
    have hh := hg'.comp (0:ℝ) hd
    have hid : HasDerivAt id ((deriv g 0) * 0) (0:ℝ) := by
      simpa [Function.comp_def, h, id_def] using! hh
    simpa using hid.unique (hasDerivAt_id (0:ℝ))


open scoped Matrix.Norms.Operator
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
#synth NormedAlgebra ℝ M
#check ContinuousLinearEquiv.ofBijective
#check ContinuousLinearEquiv.ofBijective_apply
#check ContinuousLinearEquiv.continuousLinearMapClass
#check HasStrictFDerivAt.toOpenPartialHomeomorph
#check HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
#check HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target
#check LipschitzWith.of_dist_le_mul
#check ContinuousLinearEquiv.toContinuousLinearMap_injective
#check ContinuousLinearMap.opNorm_pos

