import Arche.Lessons.PadicAnalysis.Shared

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Factorials
open Shared

variable {p : ℕ} [hp : Fact p.Prime]

/-- `n! → 0`, since `n!` is divisible by `p^k` for `n ≥ p^k`. -/
lemma factorial_tendsto : Tendsto (fun n : ℕ => (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p he
  refine ⟨p^k, fun n hn => ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hk
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) n.factorial k).mpr
    (by exact_mod_cast Nat.dvd_factorial (pow_pos hp.out.pos k) hn)
  exact_mod_cast this

/-- A bounded factor does not disturb the limit. -/
lemma mul_factorial_tendsto (z : ℕ → ℤ) (j : ℕ) :
    Tendsto (fun n : ℕ => (z n : ℚ_[p]) * (n+j).factorial) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
    ((tendsto_add_atTop_iff_nat j).mpr (factorial_tendsto (p := p))))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)

/-- If `x n = c (n+1) - c n` and `c n → 0`, then the sum is `-c 0`. -/
lemma telescope {x c : ℕ → ℚ_[p]} (h : ∀ n, x n = c (n+1) - c n) (hc : Tendsto c atTop (𝓝 0)) :
    Sums x (-c 0) := by
  have e (N : ℕ) : ∑ i ∈ range N, x i = c N - c 0 := by
    rw [sum_congr rfl fun i _ => h i, sum_range_sub]
  unfold Sums
  simp only [e]
  simpa using hc.sub_const (c 0)

/-- x.nt.padic-analysis.factorials.solution. The series `∑_{n≥1} n · n!` has the sum `-1` and the
series `∑_{n≥1} n² (n+1)!` has the sum `2` in `ℚ_p`, for every prime `p`. The index `n` of the text
is `n+1` here. -/
theorem factorials (p : ℕ) [Fact p.Prime] :
    Sums (fun n : ℕ => ((n+1 : ℕ) : ℚ_[p]) * (n+1).factorial) (-1) ∧
    Sums (fun n : ℕ => ((n+1 : ℕ) : ℚ_[p])^2 * ((n+1)+1).factorial) 2 := by
  constructor
  · -- `n · n! = (n+1)! - n!`
    have := telescope (p := p) (x := fun n : ℕ => ((n+1 : ℕ) : ℚ_[p]) * (n+1).factorial)
      (c := fun n => (n+1).factorial)
      (fun n => by rw [Nat.factorial_succ (n+1)]; push_cast; ring)
      ((tendsto_add_atTop_iff_nat 1).mpr factorial_tendsto)
    simpa using this
  · -- `c n = (n-2) (n+1)!`
    have := telescope (p := p) (x := fun n : ℕ => ((n+1 : ℕ) : ℚ_[p])^2 * ((n+1)+1).factorial)
      (c := fun n => (((n+1 : ℕ) : ℤ) - 2 : ℤ) * ((n+1)+1).factorial)
      (fun n => by rw [Nat.factorial_succ (n+1+1)]; push_cast; ring)
      (mul_factorial_tendsto (fun n => ((n+1 : ℕ) : ℤ) - 2) 2)
    have e : -((((0+1 : ℕ) : ℤ) - 2 : ℤ) * ((0+1)+1).factorial : ℚ_[p]) = 2 := by
      norm_num [Nat.factorial]
    rwa [e] at this

end Arche.Lessons.PadicAnalysis.Factorials
