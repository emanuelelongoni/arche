import Mathlib

namespace Arche.Lessons.Astra.ClaimsConstructible1.Nearest
open Filter Topology

lemma expand (a b n : ℕ) : ∃ p q : ℕ,
    ((a : ℝ) + √b)^n = p + q * √b ∧ ((a : ℝ) - √b)^n = p - q * √b := by
  induction n with
  | zero => exact ⟨1,0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p,q,h,k⟩ := ih
    refine ⟨p*a+q*b,p+q*a,?_,?_⟩
    · rw [pow_succ,h]
      push_cast
      linear_combination (q : ℝ) * Real.sq_sqrt (Nat.cast_nonneg b)
    · rw [pow_succ,k]
      push_cast
      linear_combination (q : ℝ) * Real.sq_sqrt (Nat.cast_nonneg b)

theorem certificate (a b : ℕ) (h : |(a : ℝ) - √b| < 1) :
    Tendsto (fun n : ℕ => |((a : ℝ) + √b)^n - round (((a : ℝ) + √b)^n)|) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => abs_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h)
  intro n
  obtain ⟨p,q,hp,hq⟩ := expand a b n
  refine (round_le _ (2 * (p : ℤ))).trans ?_
  rw [← abs_pow, hq, hp]
  push_cast
  rw [show (p : ℝ) + q * √b - 2*p = -(p - q * √b) by ring, abs_neg]

end Arche.Lessons.Astra.ClaimsConstructible1.Nearest
