import Arche.Lessons.ElementaryPrimes.FalseDivisors

noncomputable section
namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Divisors

open Finset Real Filter Topology
open Arche.Lessons.ArithmeticFunctions.HarmonicSum
open Arche.Lessons.ElementaryPrimes.HardyRamanujan
open Arche.Lessons.ElementaryPrimes.FalseDivisors

lemma count_pairs (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) =
    ∑ d ∈ Icc 1 N, (((Icc 1 N).filter (d ∣ ·)).card : ℝ) := by
  have he {n : ℕ} (hn : n ∈ Icc 1 N) : n.divisors = (Icc 1 N).filter (· ∣ n) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    ext d
    rw [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 h₁, (Nat.le_of_dvd h₁ h.1).trans h₂⟩, h.1⟩,
      fun h => ⟨h.2, by omega⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then (1:ℝ) else 0 := by
      exact sum_congr rfl fun n hn => by rw [he hn, ← sum_filter, sum_const, nsmul_one]
    _ = _ := by rw [sum_comm]; simp only [← sum_filter, sum_const, nsmul_one]

lemma average (N : ℕ) (hn : 1 ≤ N) :
    |(∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) / N - log N| ≤ 1 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by positivity
  have hb := simple hn'
  simp only [H, Nat.floor_natCast, h] at hb
  have hc (d : ℕ) (hd : d ∈ Icc 1 N) := count (x := (N:ℝ)) hp.le
    (show 0 < d from (mem_Icc.mp hd).1)
  simp only [Nat.floor_natCast] at hc
  have hl := sum_le_sum (s := Icc 1 N) (fun d hd => (hc d hd).1)
  have hu := sum_le_sum (s := Icc 1 N) (fun d hd => (hc d hd).2)
  rw [sum_sub_distrib, sum_const, nsmul_one, Nat.card_Icc, Nat.add_sub_cancel] at hl
  have he : ∑ d ∈ Icc 1 N, (N:ℝ)/d = N * ∑ d ∈ Icc 1 N, 1/(d:ℝ) := by
    rw [mul_sum]
    simp only [mul_one_div]
  rw [he] at hl hu
  rw [count_pairs, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb.1 hp.le,
    mul_le_mul_of_nonneg_left hb.2 hp.le]

def below (N n : ℕ) := (n.divisors.card : ℝ) < (log N) ^ (0.96:ℝ)

open Classical in
lemma above_limit : Tendsto (fun N : ℕ =>
    (((Icc 1 N).filter fun n => ¬ below N n).card : ℝ) / N) atTop (𝓝 0) := by
  have ht := (typical (ε := 1/5) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, Nat.floor_natCast] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 3] with N hn
  have hlog := one_lt_log (x := (N:ℝ)) (by exact_mod_cast hn)
  have hh : (1+1/5)*log 2 < 0.96 := by linarith [exponent_lt]
  gcongr with n hn'
  intro h e
  exact h (e.2.trans_lt (rpow_lt_rpow_of_exponent_lt hlog hh))

open Classical in
theorem certificate :
    (∀ N : ℕ, 1 ≤ N → |(∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) / N - log N| ≤ 1) ∧
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (below N)).card : ℝ) / N) atTop (𝓝 1) := by
  refine ⟨average, ?_⟩
  have ht := above_limit.const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hp : (N:ℝ) ≠ 0 := by positivity
  have hc := card_filter_add_card_filter_not (s := Icc 1 N) (below N)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, add_comm, hc, div_self hp]

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Divisors
