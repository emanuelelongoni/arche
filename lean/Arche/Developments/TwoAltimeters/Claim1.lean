import Arche.Lessons.First.W5Linearise.Growth

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
section "A bound along the road".
-/

namespace Arche.Developments.TwoAltimeters.Claim1

open Set
open Arche.Lessons.First.W5Linearise

/-- The claim `m1`. The scalars `𝕜` are the real or the complex numbers. The real structure on `V` and
`W` is the one that comes from `𝕜`; it is needed to speak of a velocity in the real time `t`. The map
`f` is only used on `U`. -/
theorem certificate {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]
    {U : Set V} (_ : IsOpen U) {f : V → W} {D : V → V →L[𝕜] W}
    (hf : ∀ x ∈ U, HasFDerivAt f (D x) x) {a b : V}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : 𝕜) • (b - a) ∈ U) :
    -- the velocity of `u(t) = f(a + t(b - a))`
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (a + (s : 𝕜) • (b - a)))
      (D (a + (t : 𝕜) • (b - a)) (b - a)) t) ∧
    -- its length, and the bound for the way
    (∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a))‖ ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a)) (b - a)‖ ≤ M * ‖b - a‖) ∧
      ‖f b - f a‖ ≤ M * ‖b - a‖) ∧
    -- the same for the distance from one bounded linear map
    (∀ (M : ℝ) (A : V →L[𝕜] W), (∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a)) - A‖ ≤ M) →
      ‖f b - f a - A (b - a)‖ ≤ M * ‖b - a‖) :=
  ⟨fun t ht => Growth.speed (hf _ (hseg t ht)),
    fun _ hM => ⟨fun t ht => (D _).le_of_opNorm_le (hM t ht) _, Growth.part_a hf hseg hM⟩,
    fun _ A hM => Growth.part_b hf A hseg hM⟩

end Arche.Developments.TwoAltimeters.Claim1
