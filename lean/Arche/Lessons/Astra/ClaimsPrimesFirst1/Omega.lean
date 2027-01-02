import Arche.Lessons.ElementaryPrimes.HardyRamanujan

noncomputable section
namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Omega

open Finset Filter Topology Real
open scoped ArithmeticFunction.omega
open Arche.Lessons.ElementaryPrimes.HardyRamanujan
open Arche.Lessons.AnalyticPrimes.Mertens (S primes reciprocal)

def A (N : ℕ) : ℝ := S N

def exceptional (N : ℕ) :=
  (Icc 1 N).filter fun m => A N / 4 ≤ |(ω m : ℝ) - A N|

lemma positive (N : ℕ) (h : 2 ≤ N) : 0 < A N := by
  have hm : 2 ∈ primes (N:ℝ) := mem_primes.mpr ⟨by simpa using h, Nat.prime_two⟩
  unfold A S
  exact sum_pos (fun p hp => by
    have := (mem_primes.mp hp).2.pos
    positivity) ⟨2,hm⟩

lemma variance (N : ℕ) :
    ∑ m ∈ Icc 1 N, ((ω m : ℝ) - A N)^2 ≤ 3 * A N * N := by
  have h₁ := first_moment (x := (N:ℝ)) (by positivity)
  have h₂ := second_moment (x := (N:ℝ)) (by positivity)
  rw [Nat.floor_natCast] at h₁ h₂
  have hp : 0 ≤ S N := sum_nonneg (fun i _ => by positivity)
  unfold A
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hp]

lemma concentration (N : ℕ) (hn : 2 ≤ N) :
    ((exceptional N).card : ℝ) / N ≤ 48 / A N := by
  have hp := positive N hn
  have h : ((exceptional N).card : ℝ) * (A N/4)^2 ≤ 3 * A N * N := by
    calc
      _ = ∑ _m ∈ exceptional N, (A N / 4)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ exceptional N, ((ω m : ℝ) - A N)^2 := by
        apply sum_le_sum
        intro m hm
        rw [← sq_abs ((ω m : ℝ) - A N)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hm).2 _
      _ ≤ _ := le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => sq_nonneg _)) (variance N)
  rw [div_le_div_iff₀ (by positivity) hp]
  apply le_of_mul_le_mul_right _ hp
  linarith

lemma grows : Tendsto A atTop atTop := by
  obtain ⟨M,hM⟩ := reciprocal
  apply tendsto_atTop.2
  intro y
  have ht : Tendsto (fun N : ℕ => log (log N)) atTop atTop := tendsto_L.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually_ge_atTop (y-M+8)] with N hn hy
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hl := one_lt_log hn'
  have hu : 8 / log N ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
  unfold A
  linarith [(abs_le.mp (hM N (by linarith))).1]

theorem certificate :
    (∀ N : ℕ, ∑ m ∈ Icc 1 N, ((ω m : ℝ) - A N)^2 ≤ 3 * A N * N) ∧
    (∀ N : ℕ, 2 ≤ N → ((exceptional N).card : ℝ) / N ≤ 48 / A N) ∧
    Tendsto (fun N : ℕ => ((exceptional N).card : ℝ) / N) atTop (𝓝 0) := by
  exact ⟨variance, concentration, squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    ((eventually_ge_atTop 2).mono concentration) (grows.const_div_atTop 48)⟩

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Omega
