import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Half
noncomputable section

def coeff (j : ℤ) : ℝ := (1/2 : ℝ)^j.natAbs

/-- Enumerate both tails, starting just outside the retained band. -/
def bound (n : ℕ) : ℝ :=
  2 * ∑' k : ℕ, (|coeff (↑(n+1+k : ℕ))| + |coeff (-↑(n+1+k : ℕ))|)

lemma formula (n : ℕ) : bound n = 4 * (1/2 : ℝ)^n := by
  have h := hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have term (k : ℕ) :
      |coeff (↑(n+1+k : ℕ))| + |coeff (-↑(n+1+k : ℕ))| = (1/2 : ℝ)^n * (1/2 : ℝ)^k := by
    simp only [coeff, Int.natAbs_neg, Int.natAbs_natCast, abs_of_nonneg (by positivity :
      0 ≤ (1/2 : ℝ)^(n+1+k))]
    rw [pow_add, pow_succ]
    ring
  unfold bound
  simp_rw [term]
  rw [(h.mul_left ((1/2:ℝ)^n)).tsum_eq]
  ring

theorem halved_each_time :
    (∃ n, 2*n+1 = 9 ∧ bound n = 0.25) ∧
    (∀ n, bound (n+1) = bound n / 2) ∧
    IsLeast {N : ℕ | ∃ n, N = 2*n+1 ∧ bound n ≤ 1/16} 13 := by
  refine ⟨⟨4,rfl,by norm_num [formula]⟩, fun n => ?_, ⟨⟨6,rfl,by norm_num [formula]⟩,?_⟩⟩
  · rw [formula,formula,pow_succ]
    ring
  · rintro N ⟨n,rfl,h⟩
    by_contra! hlt
    have : n ≤ 5 := by omega
    interval_cases n <;> norm_num [formula] at h

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Half
