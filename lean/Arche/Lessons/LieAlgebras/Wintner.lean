import Mathlib

namespace Arche.Lessons.LieAlgebras.Wintner

variable {K X : Type*} [RCLike K] [NormedAddCommGroup X] [NormedSpace K X]
variable (P Q : X →L[K] X)

lemma powers (h : P * Q - Q * P = 1) (m : ℕ) :
    P^(m+1) * Q - Q * P^(m+1) = ((m+1 : ℕ) : K) • P^m := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    calc
      _ = P * (P^(m+1) * Q - Q * P^(m+1)) + (P * Q - Q * P) * P^(m+1) := by
        rw [pow_succ' P (m+1)]
        noncomm_ring
      _ = _ := by
        rw [ih, h, one_mul, mul_smul_comm, ← pow_succ', Nat.cast_succ (m+1), add_smul, one_smul]

/-- ring.lie.wintner.proof. Wielandt's norm estimate and descent. -/
theorem wintner [Nontrivial X] : P * Q - Q * P ≠ 1 := by
  intro h
  have bound (m : ℕ) : ((m : ℝ)+1) * ‖P^m‖ ≤ 2 * ‖P‖ * ‖Q‖ * ‖P^m‖ := by
    calc
      _ = ‖P^(m+1) * Q - Q * P^(m+1)‖ := by
        rw [powers P Q h, norm_smul, RCLike.norm_natCast, Nat.cast_succ]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ‖P^(m+1)‖ * ‖Q‖ + ‖Q‖ * ‖P^(m+1)‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ ≤ (‖P‖ * ‖P^m‖) * ‖Q‖ + ‖Q‖ * (‖P^m‖ * ‖P‖) := by
        apply add_le_add
        · rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)
        · rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖P‖ * ‖Q‖)
  have zero : P^m = 0 := by
    by_contra hn
    exact (bound m).not_gt (mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr hn))
  have descend (i : ℕ) : P^i = 0 → False := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have e := (powers P Q h i).symm
      rw [hi, zero_mul, mul_zero, sub_zero] at e
      exact ih ((smul_eq_zero.mp e).resolve_left (by exact_mod_cast Nat.succ_ne_zero i))
  exact descend m zero

end Arche.Lessons.LieAlgebras.Wintner
