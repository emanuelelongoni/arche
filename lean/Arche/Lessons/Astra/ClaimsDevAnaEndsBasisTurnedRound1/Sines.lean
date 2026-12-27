import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Sines
open Real
noncomputable section
def wave (n : ℕ) (x : ℝ) := sin (n * π * x)

lemma d (n : ℕ) (x : ℝ) : HasDerivAt (wave n) (cos (n * π * x) * (n * π)) x := by
  unfold wave; simpa using ((hasDerivAt_id' x).const_mul (n * π)).sin

theorem certificate :
    (∀ n : ℕ, wave n 0 = 0 ∧ wave n 1 = 0 ∧ ∀ x : ℝ,
      -deriv (deriv (wave n)) x = (n:ℝ)^2 * π^2 * wave n x) ∧
    ¬ BddAbove (Set.range (fun n : ℕ => (n:ℝ)^2 * π^2)) := by
  constructor
  · intro n
    refine ⟨by simp [wave],by simp [wave],fun x => ?_⟩
    rw [show deriv (wave n) = _ from funext (fun x => (d n x).deriv)]
    have h := (((hasDerivAt_id' x).const_mul (n * π)).cos.mul_const (n * π)).deriv
    simp only [mul_one] at h
    rw [h,wave]
    ring
  · rintro ⟨b,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max b 1)
    have lo := (max_lt_iff.mp hn)
    have up : (n:ℝ)^2 * π^2 ≤ b := h ⟨n,rfl⟩
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ π^2 - 1 by nlinarith [pi_gt_three])]
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Sines
