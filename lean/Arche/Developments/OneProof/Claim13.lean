import Arche.Developments.OneProof.Room
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim13

/-!
Certificate for the claim `m13` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
exercise "What is near the identity can be undone".
-/

open Function

/-- The claim `m13`, for every `n`. -/
theorem certificate {n : ℕ} {q : ℝ} (q1 : q < 1)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ∀ p p', ‖φ p - φ p'‖ ≤ q * ‖p - p'‖) :
    -- `p - φ(p)` is a bijection
    Bijective (fun p => p - φ p) ∧
    -- it does not bring points together by more than the factor `1 - q`
    (∀ p p', (1 - q) * ‖p - p'‖ ≤ ‖(p - φ p) - (p' - φ p')‖) ∧
    -- its inverse has the factor `1/(1 - q)`
    ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      LeftInverse g (fun p => p - φ p) → RightInverse g (fun p => p - φ p) →
      ∀ y y', ‖g y - g y'‖ ≤ ‖y - y'‖ / (1 - q) := by
  have low (p p') : (1 - q) * ‖p - p'‖ ≤ ‖(p - φ p) - (p' - φ p')‖ := by
    have e : p - p' = ((p - φ p) - (p' - φ p')) + (φ p - φ p') := by abel
    have t := norm_add_le ((p - φ p) - (p' - φ p')) (φ p - φ p')
    rw [← e] at t
    linarith [h p p']
  refine ⟨(bijective_iff_existsUnique _).2 fun y => ?_, low, fun g _ right y y' => ?_⟩
  · obtain ⟨p, fix, uniq, -⟩ := Room.banach' q1 (fun p => y + φ p) fun p p' => by
      rw [dist_add_left, dist_eq_norm, dist_eq_norm]
      exact h p p'
    exact ⟨p, sub_eq_iff_eq_add.2 fix.symm, fun p' hp' => uniq p' (sub_eq_iff_eq_add.1 hp').symm⟩
  · rw [le_div_iff₀ (by linarith), mul_comm]
    have := low (g y) (g y')
    rwa [show g y - φ (g y) = y from right y, show g y' - φ (g y') = y' from right y'] at this

end Arche.Developments.OneProof.Claim13
