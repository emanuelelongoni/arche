import Mathlib
import Arche.Lessons.Next.N5Irrational.BeukersBound
import Arche.Lessons.Next.N5Irrational.LcmUpper

/-! The irrationality of `ζ(3)` without the prime number theorem. -/

namespace Arche.Lessons.Next.N5Irrational.ZetaThree
open Filter Topology
open Arche.Lessons.Approximation.ZetaThreeIntegrals

/-- The direction of the test that is used: a number with integer combinations `qα - p` that are
positive and as small as one likes is irrational. -/
lemma test {α : ℝ} (h : ∀ ε > 0, ∃ q p : ℤ, 0 < q * α - p ∧ q * α - p < ε) : Irrational α := by
  rintro ⟨r, rfl⟩
  have hb : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨q, p, h0, h1⟩ := h (1 / r.den) (by positivity)
  have hr : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  rw [lt_div_iff₀ hb] at h1
  have h2 := mul_pos h0 hb
  have e : (q * (r : ℝ) - p) * r.den = ((q * r.num - p * r.den : ℤ) : ℝ) := by
    push_cast; rw [← hr]; ring
  rw [e] at h1 h2
  have h1' : q * r.num - p * r.den < 1 := by exact_mod_cast h1
  have h2' : 0 < q * r.num - p * r.den := by exact_mod_cast h2
  omega

/-- Step 1. The denominators. -/
lemma cubes (upper : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ 3.1 ^ n) :
    ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ 3 ≤ 29.791 ^ n := by
  filter_upwards [upper] with n h
  calc (d n : ℝ) ^ 3 ≤ (3.1 ^ n) ^ 3 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Step 2. The combinations are small. The hypothesis is part (b) of nt.irrational.lcm-upper. -/
lemma irrational_of_upper (upper : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ 3.1 ^ n) :
    Irrational zeta3 := by
  refine test fun ε hε => ?_
  have small : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ 3 * I n ≤ 2 * zeta3 * (29.791 / 33.9) ^ n := by
    filter_upwards [cubes upper] with n h
    obtain ⟨bd, c1, c2⟩ := BeukersBound.beukers_bound
    obtain ⟨p0, p1⟩ := bd n
    have hz : 0 < zeta3 := by
      have := (BeukersBound.beukers_bound.1 0)
      have := this.1.trans_le this.2
      simpa [zeta3] using this
    have pw : (√2 - 1) ^ (4 * n) ≤ (1 / 33.9 : ℝ) ^ n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (c1.trans_lt c2).le n
    calc (d n : ℝ) ^ 3 * I n ≤ 29.791 ^ n * (2 * zeta3 * (1 / 33.9) ^ n) := by
          refine mul_le_mul h (p1.trans ?_) p0.le (by positivity)
          change 2 * zeta3 * _ ≤ _
          gcongr
      _ = _ := by rw [div_pow, div_pow, one_pow]; ring
  have zero : Tendsto (fun n : ℕ => 2 * zeta3 * (29.791 / 33.9 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (29.791 / 33.9 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * zeta3)
  obtain ⟨n, h1, h2⟩ := (small.and (zero.eventually_lt_const hε)).exists
  obtain ⟨m, hm⟩ := denominators n
  have hm' : (d n : ℝ) ^ 3 * b n = m := by exact_mod_cast hm
  have e : ((d n ^ 3 * a n : ℤ) : ℝ) * zeta3 - m = (d n : ℝ) ^ 3 * I n := by
    rw [← hm', value]; push_cast; ring
  have dpos : (0 : ℝ) < d n := by exact_mod_cast Nat.lcmUpto_pos n
  exact ⟨d n ^ 3 * a n, m, by rw [e]; exact mul_pos (by positivity) (BeukersBound.beukers_bound.1 n).1,
    by rw [e]; exact h1.trans_lt h2⟩

/-- nt.approx.zeta-three.proof-without-the-prime-number-theorem. -/
theorem irrational : Irrational (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3) :=
  irrational_of_upper (eventually_atTop.mpr LcmUpper.lcmUpper.2)

end Arche.Lessons.Next.N5Irrational.ZetaThree
