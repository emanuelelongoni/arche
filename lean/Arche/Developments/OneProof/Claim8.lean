import Arche.Developments.OneProof.Room
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "Every smooth map is nearly linear".
-/

open Metric Filter Topology Set

/-- The claim `m8`, for every `n`. `A` is the derivative at `a`, as an invertible linear map, and
`A.symm` is its inverse. -/
theorem certificate {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : fderiv ℝ f a = A) :
    ∃ r > 0, closedBall a r ⊆ U ∧
      -- the step has the factor 1/2 in the ball
      (∀ y, ∀ p ∈ closedBall a r, ∀ p' ∈ closedBall a r,
        ‖(p + A.symm (y - f p)) - (p' + A.symm (y - f p'))‖ ≤ ‖p - p'‖ / 2) ∧
      -- the derivative is invertible in the ball
      (∀ p ∈ closedBall a r, (fderiv ℝ f p).IsInvertible) ∧
      -- the step leaves alone what `f` sends to `y`
      (∀ y p, p + A.symm (y - f p) = p ↔ f p = y) ∧
      -- there is room, if `y` is close to `f a`
      (∀ y, ‖A.symm (y - f a)‖ ≤ r / 2 → ∃! p, p ∈ closedBall a r ∧ f p = y) ∧
      -- the inverse moves at most in proportion
      ∀ p ∈ closedBall a r, ∀ p' ∈ closedBall a r, ‖p' - p‖ ≤ 2 * ‖A.symm (f p' - f p)‖ := by
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := A.symm
  -- the derivative of the step
  let D := fun p => ContinuousLinearMap.id ℝ _ - S.comp (fderiv ℝ f p)
  have da : D a = 0 := by
    ext1 v
    simp [D, S, hA]
  have cf := (hf.contDiffAt (hU.mem_nhds ha)).continuousAt_fderiv one_ne_zero
  have cd : ContinuousAt D a := continuousAt_const.sub (continuousAt_const.clm_comp cf)
  have small := cd.norm.eventually (gt_mem_nhds (show ‖D a‖ < 1 / 2 by rw [da]; norm_num))
  obtain ⟨r, r0, sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hU.mem_nhds ha) small)
  have half : ∀ y, ∀ p ∈ closedBall a r, ∀ p' ∈ closedBall a r,
      ‖(p + A.symm (y - f p)) - (p' + A.symm (y - f p'))‖ ≤ ‖p - p'‖ / 2 := by
    intro y p hp p' hp'
    have := (convex_closedBall a r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun p => p - S (f p)) (f' := D) (C := 1 / 2) (fun u hu => by
        have d := ((hf.contDiffAt (hU.mem_nhds (sub hu).1)).differentiableAt
          one_ne_zero).hasFDerivAt
        exact ((hasFDerivAt_id u).fun_sub (S.hasFDerivAt.comp u d)).hasFDerivWithinAt)
      (fun u hu => (sub hu).2.le) hp' hp
    have e : (p + A.symm (y - f p)) - (p' + A.symm (y - f p')) =
        (p - S (f p)) - (p' - S (f p')) := by
      simp only [map_sub, S, ContinuousLinearEquiv.coe_coe]
      abel
    rw [e]
    linarith
  have fixed : ∀ y p, p + A.symm (y - f p) = p ↔ f p = y := fun y p => by
    rw [add_eq_left, map_eq_zero_iff _ A.symm.injective, sub_eq_zero, eq_comm]
  refine ⟨r, r0, fun p hp => (sub hp).1, half, fun p hp => ?_, fixed, fun y hy => ?_,
    fun p hp p' hp' => ?_⟩
  · -- `A⁻¹ Df(p)` is the identity minus something that is at most 1/2
    have inj : Function.Injective (fderiv ℝ f p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e : D p v = v := by simp [D, hv]
      have b := (D p).le_opNorm v
      rw [e] at b
      have c : ‖D p‖ < 1 / 2 := (sub hp).2
      have := norm_nonneg v
      exact norm_eq_zero.1 (by nlinarith)
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 inj)
      (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 inj)), rfl⟩
  · have := Room.room_on r0 (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun p => p + A.symm (y - f p)) (fun p hp p' hp' => by
        rw [dist_eq_norm, dist_eq_norm]
        linarith [half y p hp p' hp']) (by
        rw [dist_eq_norm, add_sub_cancel_left]
        linarith)
    simpa only [fixed] using this
  · have b := half 0 p' hp' p hp
    have e : p' - p = ((p' + A.symm (0 - f p')) - (p + A.symm (0 - f p))) +
        A.symm (f p' - f p) := by
      simp only [map_sub, map_zero]
      abel
    have t := norm_add_le ((p' + A.symm (0 - f p')) - (p + A.symm (0 - f p)))
      (A.symm (f p' - f p))
    rw [← e] at t
    linarith

end Arche.Developments.OneProof.Claim8
