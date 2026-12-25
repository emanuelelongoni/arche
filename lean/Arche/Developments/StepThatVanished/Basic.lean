import Arche.Lessons.First.W5Linearise.Product

set_option autoImplicit false

/-!
Shared by the certificates of `dev.ana.linearise.derivative.step-that-vanished`.

`IsDerivOn 𝕜 U f a A`, from the certificates of the atoms, is the definition of the page: `A` is a
bounded linear map, and for each `ε > 0` the error `r(h) = f(a + h) - f(a) - A h` satisfies
`‖r(h)‖ ≤ ε ‖h‖` for all short steps `h` with `a + h ∈ U`. `IsDerivFor N M U f a A` is the same for
given norms `N` and `M`: for the square matrices the page does not choose a norm.
-/

namespace Arche.Developments.StepThatVanished.Basic

open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- In finite dimension a set that is open for one norm is open for every norm. -/
theorem open_any_norm [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {N : E → ℝ} (hN : IsNorm 𝕜 N) {U : Set E} (hU : IsOpen U) : OpenFor N U :=
  openFor_of_equivalent (equivalent_of_finite (𝕜 := 𝕜) isNorm_norm hN) (openFor_norm.mpr hU)

/-- In finite dimension a derivative for one norm is a derivative for every norm. -/
theorem deriv_any_norm [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {N : E → ℝ} (hN : IsNorm 𝕜 N) {U : Set E} {f : E → E} {a : E} {L : E →L[𝕜] E}
    (h : IsDerivOn 𝕜 U f a L) : IsDerivFor N N U f a (L : E →ₗ[𝕜] E) :=
  have e := equivalent_of_finite (𝕜 := 𝕜) isNorm_norm hN
  isDerivFor_of_equivalent norm_nonneg e e (isDerivFor_norm.mpr ⟨L, rfl, h⟩)

/-- The product of a normed algebra is a bounded bilinear map. -/
theorem mul_isBounded [NormedRing E] [NormedAlgebra 𝕜 E] :
    Product.IsBounded (LinearMap.mul 𝕜 E) := ⟨1, fun x y => by simpa using norm_mul_le x y⟩

/-- The map `X ↦ X` is its own derivative. -/
theorem id_deriv [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set E} {a : E} :
    IsDerivOn 𝕜 U (fun X => X) a (ContinuousLinearMap.id 𝕜 E) :=
  linear (ContinuousLinearMap.id 𝕜 E)

/-- The product rule in a normed algebra. -/
theorem mul_deriv [NormedRing E] [NormedAlgebra 𝕜 E] {U : Set E} {f g : E → E} {a : E}
    {A B : E →L[𝕜] E} (hf : IsDerivOn 𝕜 U f a A) (hg : IsDerivOn 𝕜 U g a B) :
    ∃ D : E →L[𝕜] E, (∀ h, D h = A h * g a + f a * B h) ∧
      IsDerivOn 𝕜 U (fun x => f x * g x) a D :=
  Product.product mul_isBounded hf hg

end Arche.Developments.StepThatVanished.Basic
