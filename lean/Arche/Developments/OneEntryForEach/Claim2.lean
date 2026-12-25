import Mathlib.Analysis.InnerProductSpace.Basic

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the section "Without gaps there is a nearest point".
-/

/-- The claim `m2`: two points of a subspace that are both almost nearest to `x` are near to each
other. The scalars are the real or the complex numbers, and the space may have gaps. The number `d`
is the greatest lower bound of the distances from `x` to the points of `M`. -/
theorem certificate {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    (M : Submodule K E) (x : E) (d : ℝ) (hd : IsGLB {r : ℝ | ∃ y ∈ M, r = ‖x - y‖} d) (e : ℝ)
    (y z : E) (hy : y ∈ M) (hz : z ∈ M) (hxy : ‖x - y‖ ^ 2 ≤ d ^ 2 + e)
    (hxz : ‖x - z‖ ^ 2 ≤ d ^ 2 + e) : ‖y - z‖ ^ 2 ≤ 4 * e := by
  have hd0 : 0 ≤ d := hd.2 (by rintro r ⟨w, _, rfl⟩; exact norm_nonneg _)
  have hmid : d ≤ ‖x - (2⁻¹ : K) • (y + z)‖ :=
    hd.1 ⟨_, M.smul_mem _ (M.add_mem hy hz), rfl⟩
  have hsum : (x - y) + (x - z) = (2 : K) • (x - (2⁻¹ : K) • (y + z)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul]
    abel
  have hdiff : (x - y) - (x - z) = -(y - z) := by abel
  have hp := parallelogram_law_with_norm K (x - y) (x - z)
  rw [hsum, hdiff, norm_neg, norm_smul, RCLike.norm_two] at hp
  have h2 : d ^ 2 ≤ ‖x - (2⁻¹ : K) • (y + z)‖ ^ 2 := pow_le_pow_left₀ hd0 hmid 2
  nlinarith

end Arche.Developments.OneEntryForEach.Claim2
