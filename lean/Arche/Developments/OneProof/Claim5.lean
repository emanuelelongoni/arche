import Arche.Developments.OneProof.Room
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "Undoing a lens".
-/

open Metric

/-- The plane with the usual length. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The factor 3 of `p ↦ |p|² p` on the unit disc. -/
theorem factor {p p' : Plane} (h : ‖p‖ ≤ 1) (h' : ‖p'‖ ≤ 1) :
    ‖‖p‖ ^ 2 • p - ‖p'‖ ^ 2 • p'‖ ≤ 3 * ‖p - p'‖ := by
  have e : ‖p‖ ^ 2 • p - ‖p'‖ ^ 2 • p' = ‖p‖ ^ 2 • (p - p') + (‖p‖ ^ 2 - ‖p'‖ ^ 2) • p' := by
    module
  have n := norm_nonneg p
  have n' := norm_nonneg p'
  have d := norm_nonneg (p - p')
  have t : |‖p‖ - ‖p'‖| ≤ ‖p - p'‖ := abs_norm_sub_norm_le p p'
  have one : ‖‖p‖ ^ 2 • (p - p')‖ ≤ 1 * ‖p - p'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) d
  have two : ‖(‖p‖ ^ 2 - ‖p'‖ ^ 2) • p'‖ ≤ 2 * ‖p - p'‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖p‖ ^ 2 - ‖p'‖ ^ 2 = (‖p‖ + ‖p'‖) * (‖p‖ - ‖p'‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + ‖p'‖)]
    calc (‖p‖ + ‖p'‖) * |‖p‖ - ‖p'‖| * ‖p'‖ ≤ (‖p‖ + ‖p'‖) * |‖p‖ - ‖p'‖| * 1 := by gcongr
      _ ≤ 2 * ‖p - p'‖ := by
        rw [mul_one]
        exact mul_le_mul (by linarith) t (abs_nonneg _) (by norm_num)
  rw [e]
  linarith [norm_add_le (‖p‖ ^ 2 • (p - p')) ((‖p‖ ^ 2 - ‖p'‖ ^ 2) • p')]

/-- The claim `m5`. -/
theorem certificate :
    -- the factor of `|p|² p` on the disc
    (∀ p p' : Plane, ‖p‖ ≤ 1 → ‖p'‖ ≤ 1 →
      ‖‖p‖ ^ 2 • p - ‖p'‖ ^ 2 • p'‖ ≤ 3 * ‖p - p'‖) ∧
    -- the lens can be undone for `|y| ≤ 2/3`
    ∀ y : Plane, ‖y‖ ≤ 2 / 3 → ∃! p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y := by
  refine ⟨fun p p' => factor, fun y hy => ?_⟩
  have key := Room.room_on (a := (0 : Plane)) (r := 1) (q := 1 / 3) one_pos (by norm_num)
    (by norm_num) (fun p => y + (1 / 9 : ℝ) • ‖p‖ ^ 2 • p) (fun p hp p' hp' => by
      rw [mem_closedBall_zero_iff] at hp hp'
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
      norm_num
      linarith [factor hp hp']) (by
      simp only [smul_zero, add_zero, dist_zero_right]
      linarith)
  have e (p : Plane) : (p ∈ closedBall 0 1 ∧ y + (1 / 9 : ℝ) • ‖p‖ ^ 2 • p = p) ↔
      (‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y) := by
    rw [mem_closedBall_zero_iff, smul_smul, sub_eq_iff_eq_add,
      show (1 / 9 : ℝ) * ‖p‖ ^ 2 = ‖p‖ ^ 2 / 9 by ring]
    exact and_congr_right fun _ => eq_comm
  simpa only [e] using key

end Arche.Developments.OneProof.Claim5
