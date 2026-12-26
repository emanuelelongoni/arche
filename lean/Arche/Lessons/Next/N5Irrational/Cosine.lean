import Mathlib

/-! The cosine of one (`x.nt.irrational.cosine.solution`). -/

namespace Arche.Lessons.Next.N5Irrational.Cosine

open Finset Filter Topology Nat

noncomputable section

/-- What is missing in the series for `cos x` after the term with `x^(2m)`, multiplied by `(2m)!`:
`(2m)! ∑_{k > m} (-1)^k x^(2k) / (2k)!`, with `k = m + 1 + i`. -/
def R (x : ℝ) (m : ℕ) : ℝ :=
  (2 * m)! * ∑' i : ℕ, (-1) ^ (m + 1 + i) * x ^ (2 * (m + 1 + i)) / (2 * (m + 1 + i))!

/-- The absolute value of the missing term with the number `i`, multiplied by `(2m)!`. -/
def u (x : ℝ) (m i : ℕ) : ℝ := (2 * m)! * (x ^ (2 * (m + 1 + i)) / (2 * (m + 1 + i))!)

/-- The series, cut after the term with the number `m`. -/
lemma cut (x : ℝ) (m : ℕ) : (2 * m)! * Real.cos x =
    (2 * m)! * ∑ k ∈ range (m + 1), (-1) ^ k * x ^ (2 * k) / (2 * k)! + R x m := by
  have h := Real.hasSum_cos x
  have s := h.summable.sum_add_tsum_nat_add (m + 1)
  rw [h.tsum_eq] at s
  rw [R, ← mul_add, ← s]
  congr 3
  funext i
  rw [add_comm i]

lemma R_sum (x : ℝ) (m : ℕ) : HasSum (fun i => (-1) ^ i * u x m i) ((-1) ^ (m + 1) * R x m) := by
  have h := ((hasSum_nat_add_iff' (m + 1)).mpr (Real.hasSum_cos x)).summable.hasSum
  have h' := (h.mul_left ((2 * m)! : ℝ)).mul_left ((-1 : ℝ) ^ (m + 1))
  have e : (∑' i : ℕ, (-1) ^ (i + (m + 1)) * x ^ (2 * (i + (m + 1))) / (2 * (i + (m + 1)))! : ℝ) =
      ∑' i : ℕ, (-1) ^ (m + 1 + i) * x ^ (2 * (m + 1 + i)) / (2 * (m + 1 + i))! :=
    tsum_congr fun i => by rw [add_comm i]
  rw [e] at h'
  refine h'.congr_fun fun i => ?_
  have s : ((-1 : ℝ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [u, add_comm i, pow_add (-1 : ℝ)]
  linear_combination (-((-1) ^ i * (2 * m)! * (x ^ (2 * (m + 1 + i)) / (2 * (m + 1 + i))!))) * s

lemma u_pos {x : ℝ} (hx : 0 < x) (m i : ℕ) : 0 < u x m i := by unfold u; positivity

/-- Each term is the one before times `x² / ((2k+1)(2k+2))`. -/
lemma u_succ (x : ℝ) (m i : ℕ) : u x m (i + 1) =
    u x m i * (x ^ 2 / ((2 * (m + 1 + i) + 1) * (2 * (m + 1 + i) + 2))) := by
  have e : 2 * (m + 1 + (i + 1)) = 2 * (m + 1 + i) + 1 + 1 := by ring
  rw [u, u, e, factorial_succ, factorial_succ, pow_succ, pow_succ]
  push_cast
  field_simp
  ring

lemma u_zero (x : ℝ) (m : ℕ) : u x m 0 = x ^ (2 * m + 2) / ((2 * m + 1) * (2 * m + 2)) := by
  have e : 2 * (m + 1 + 0) = 2 * m + 1 + 1 := by ring
  rw [u, e, factorial_succ, factorial_succ]
  push_cast
  field_simp
  ring

/-- For `0 < x ≤ 3` the absolute values decrease strictly. -/
lemma u_anti {x : ℝ} (hx : 0 < x) (h3 : x ≤ 3) (m : ℕ) : StrictAnti (u x m) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rw [u_succ]
  refine mul_lt_of_lt_one_right (u_pos hx m i) ?_
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ m := by positivity
  have : (0 : ℝ) ≤ i := by positivity
  have : (0 : ℝ) ≤ (m : ℝ) * i := by positivity
  nlinarith [sq_nonneg (m : ℝ), sq_nonneg (i : ℝ)]

/-- Alternating terms that decrease: what is missing has the sign of the first missing term, is
smaller, and is at least the difference of the first two. -/
lemma tail {x : ℝ} (hx : 0 < x) (h3 : x ≤ 3) (m : ℕ) : 0 < (-1) ^ (m + 1) * R x m ∧
    |R x m| < u x m 0 ∧ u x m 0 - u x m 1 ≤ |R x m| := by
  have an := u_anti hx h3 m
  have lim := (R_sum x m).tendsto_sum_nat
  have lo := an.antitone.alternating_series_le_tendsto lim 1
  have hi := an.antitone.tendsto_le_alternating_series lim 1
  norm_num [sum_range_succ] at lo hi
  have h01 := an (show 0 < 1 by norm_num)
  have h12 := an (show 1 < 2 by norm_num)
  have pos : 0 < (-1) ^ (m + 1) * R x m := by linarith
  have ab : |R x m| = (-1) ^ (m + 1) * R x m := by
    rw [← abs_of_pos pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [ab]
  exact ⟨pos, by linarith, by linarith⟩

/-- Step 1. -/
lemma step1 {m : ℕ} : 0 < |R 1 m| ∧ |R 1 m| < 1 / ((2 * m + 1) * (2 * m + 2)) := by
  obtain ⟨h1, h2, -⟩ := tail one_pos (by norm_num) m
  rw [u_zero, one_pow] at h2
  exact ⟨abs_pos.mpr fun h => by simp [h] at h1, h2⟩

/-- Step 2: `(2m)!` times the first part of the series is an integer. -/
lemma initial (m : ℕ) : ∃ z : ℤ,
    ((2 * m)! * ∑ k ∈ range (m + 1), (-1) ^ k * (1 : ℝ) ^ (2 * k) / (2 * k)! : ℝ) = z := by
  refine ⟨∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * (((2 * m)! / (2 * k)! : ℕ) : ℤ), ?_⟩
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have d : (2 * k)! ∣ (2 * m)! := factorial_dvd_factorial (by have := mem_range.mp hk; omega)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div d (by positivity)]
  push_cast
  ring

/-- Step 2. -/
lemma step2 : Irrational (Real.cos 1) := by
  rintro ⟨r, hr⟩
  have hm : 1 ≤ r.den := r.den_pos
  obtain ⟨z, hz⟩ := initial r.den
  obtain ⟨c, hc⟩ : r.den ∣ (2 * r.den)! := Nat.dvd_factorial r.den_pos (by omega)
  have full : ((2 * r.den)! * Real.cos 1 : ℝ) = (c * r.num : ℤ) := by
    have e : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
    rw [hc, ← hr]; push_cast; rw [← e]; ring
  have eq := cut 1 r.den
  rw [full, hz] at eq
  have int : R 1 r.den = ((c * r.num - z : ℤ) : ℝ) := by
    rw [Int.cast_sub]; linarith
  obtain ⟨h1, h2⟩ := step1 (m := r.den)
  have h3 : (1 : ℝ) / ((2 * r.den + 1) * (2 * r.den + 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [(by positivity : (0 : ℝ) ≤ r.den)]
  have h4 := h2.trans_le h3
  rw [int, ← Int.cast_abs] at h1 h4
  have h1' : 0 < |c * r.num - z| := by exact_mod_cast h1
  have h4' : |c * r.num - z| < 1 := by exact_mod_cast h4
  omega

/-- Step 3: for `x = 3` the first missing term tends to infinity. -/
lemma first_term : Tendsto (fun m => u 3 m 0) atTop atTop := by
  have grow (m : ℕ) : (m + 1) * ((2 * m + 1) * (2 * m + 2)) ≤ 3 ^ (2 * m + 2) := by
    have e : 3 ^ (2 * m + 2) = 9 ^ (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
    rw [e]
    clear e
    rcases m with _ | m
    · norm_num
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right 9 ih)
      nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  refine tendsto_atTop_mono (fun m => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [u_zero, le_div_iff₀ (by positivity)]
  have g : ((m : ℝ) + 1) * ((2 * m + 1) * (2 * m + 2)) ≤ 3 ^ (2 * m + 2) := by exact_mod_cast grow m
  nlinarith [(by positivity : (0 : ℝ) ≤ (2 * m + 1) * (2 * m + 2))]

/-- Step 3: the quotient of what is missing and the first missing term is between `1 - 9/((2m+3)(2m+4))`
and `1`. -/
lemma ratio (m : ℕ) : 1 - 9 / ((2 * m + 3) * (2 * m + 4)) ≤ |R 3 m| / u 3 m 0 ∧
    |R 3 m| / u 3 m 0 < 1 := by
  have p := u_pos (x := 3) (by norm_num) m 0
  obtain ⟨-, h2, h3⟩ := tail (x := 3) (by norm_num) le_rfl m
  refine ⟨?_, (div_lt_one p).mpr h2⟩
  rw [le_div_iff₀ p]
  rw [show u 3 m 1 = u 3 m (0 + 1) from rfl, u_succ] at h3
  refine le_trans (le_of_eq ?_) h3
  push_cast
  rw [show (2 * ((m : ℝ) + 1 + 0) + 1) * (2 * (m + 1 + 0) + 2) = (2 * m + 3) * (2 * m + 4) by ring]
  ring

lemma ratio_lim : Tendsto (fun m => |R 3 m| / u 3 m 0) atTop (𝓝 1) := by
  have z : Tendsto (fun m : ℕ => (9 : ℝ) / ((2 * m + 3) * (2 * m + 4))) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by positivity) (fun m => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ) |>.comp (tendsto_add_atTop_nat 1))
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ m)]
  have l : Tendsto (fun m : ℕ => 1 - (9 : ℝ) / ((2 * m + 3) * (2 * m + 4))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun m => (ratio m).1)
    fun m => (ratio m).2.le

/-- `x.nt.irrational.cosine.solution`. Step 1, with the sign of the next term; `cos 1` is irrational;
for `cos 3` the first missing term, times `(2m)!`, is `3^(2m+2)/((2m+1)(2m+2))` and tends to infinity,
the next one is smaller by the factor `9/((2m+3)(2m+4))`, what is missing has a quotient with the
first missing term that tends to `1`, and so it tends to infinity itself. -/
theorem cosine :
    (∀ m, 1 ≤ m → (2 * m)! * Real.cos 1 =
        (2 * m)! * ∑ k ∈ range (m + 1), (-1) ^ k / ((2 * k)! : ℝ) + R 1 m ∧
      0 < (-1) ^ (m + 1) * R 1 m ∧ 0 < |R 1 m| ∧ |R 1 m| < 1 / ((2 * m + 1) * (2 * m + 2))) ∧
    Irrational (Real.cos 1) ∧
    ((∀ m, (2 * m)! * Real.cos 3 =
        (2 * m)! * ∑ k ∈ range (m + 1), (-1) ^ k * 3 ^ (2 * k) / ((2 * k)! : ℝ) + R 3 m) ∧
      (∀ m, u 3 m 0 = 3 ^ (2 * m + 2) / ((2 * m + 1) * (2 * m + 2)) ∧
        u 3 m 1 = u 3 m 0 * (9 / ((2 * m + 3) * (2 * m + 4)))) ∧
      Tendsto (fun m => u 3 m 0) atTop atTop ∧
      Tendsto (fun m => |R 3 m| / u 3 m 0) atTop (𝓝 1) ∧
      Tendsto (fun m => |R 3 m|) atTop atTop ∧ ∀ᶠ m in atTop, ¬ |R 3 m| < 1) := by
  have inf : Tendsto (fun m => |R 3 m|) atTop atTop := by
    refine (first_term.atTop_mul_pos one_pos ratio_lim).congr fun m => ?_
    have := (u_pos (x := 3) (by norm_num) m 0).ne'
    field_simp
  refine ⟨fun m _ => ⟨by simpa using cut 1 m, (tail one_pos (by norm_num) m).1, step1⟩, step2,
    cut 3, fun m => ⟨u_zero 3 m, ?_⟩, first_term, ratio_lim, inf, ?_⟩
  · rw [show u 3 m 1 = u 3 m (0 + 1) from rfl, u_succ]
    push_cast
    congr 2 <;> ring
  · filter_upwards [inf.eventually_ge_atTop 1] with m hm
    exact hm.not_gt

end
end Arche.Lessons.Next.N5Irrational.Cosine
