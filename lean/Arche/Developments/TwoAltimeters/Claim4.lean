import Arche.Lessons.First.W5Linearise.Antiderivatives

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
section "One value is enough".

A map on `U` is a function on the subtype `U`. `P g` is the set of all maps `f : U → W` that have at
each `x` in `U` the derivative `g x`: the antiderivatives of `g`.
-/

namespace Arche.Developments.TwoAltimeters.Claim4

open Set
open Arche.Lessons.First.W5Linearise.Growth (Connected)
open Arche.Lessons.First.W5Linearise.Antiderivatives

/-- The claim `m4`. On an open interval the number `G x` stands for the linear map `h ↦ h G(x)`. -/
theorem certificate :
    (∀ {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V} (g : U → V →L[𝕜] W), IsOpen U →
      Connected U → U.Nonempty → (P g).Nonempty →
      -- `f + w` is an antiderivative
      (∀ f ∈ P g, ∀ w : W, (fun x => f x + w) ∈ P g) ∧
      -- two antiderivatives differ by exactly one vector
      (∀ f₁ ∈ P g, ∀ f₂ ∈ P g, ∃! w : W, f₂ = fun x => f₁ x + w) ∧
      -- one value picks out one antiderivative
      (∀ (a : U) (w₀ : W), ∃! f, f ∈ P g ∧ f a = w₀) ∧
      -- the differences are the same for all
      (∀ f₁ ∈ P g, ∀ f₂ ∈ P g, ∀ x y : U, f₁ y - f₁ x = f₂ y - f₂ x)) ∧
    -- an open interval, bounded or not, and a continuous function on it
    (∀ (J : Set ℝ), IsOpen J → J.OrdConnected → J.Nonempty → ∀ G : ℝ → ℝ, ContinuousOn G J →
      Connected J ∧
      (P (fun x : J => ContinuousLinearMap.toSpanSingleton ℝ (G x))).Nonempty ∧
      ∀ f ∈ P (fun x : J => ContinuousLinearMap.toSpanSingleton ℝ (G x)),
        ∀ x y : J, ∫ t in (x : ℝ)..y, G t = f y - f x) :=
  ⟨fun _ hU hc hne hP => ⟨fun _ hf w => shift_mem hU hf w,
      fun _ h₁ _ h₂ => exists_unique_shift hU hc hne h₁ h₂, part_b hU hc hne hP,
      fun _ h₁ _ h₂ x y => part_c' hU hc hne h₂ h₁ x y⟩,
    fun _ hJ ho ⟨_, hx⟩ _ hG =>
      ⟨Arche.Lessons.First.W5Linearise.Growth.connected_of_isPreconnected ho.isPreconnected,
        ⟨_, integral_mem hJ ho hG hx⟩, fun _ hf x y => (integral_eq ho hG hf x y).symm⟩⟩

end Arche.Developments.TwoAltimeters.Claim4
