import Arche.Lessons.ClassicalNumbers.CotangentSum

/-!
# Squares of reciprocal sines around the circle

`S(N) = ∑ 1/sin² (kπ/N)` over `1 ≤ k ≤ N - 1` equals `(N² - 1)/3`: first for odd `N`, then by
doubling.
-/

namespace Arche.Lessons.ClassicalNumbers.Cosecants

open Finset

/-- The sum of the problem, over `1 ≤ k ≤ N - 1`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ k ∈ Ico 1 N, 1 / Real.sin (k * Real.pi / N) ^ 2

/-- The members for `k` and `N - k` are equal. -/
lemma mirror {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    1 / Real.sin ((N - k : ℕ) * Real.pi / N) ^ 2 = 1 / Real.sin (k * Real.pi / N) ^ 2 := by
  have : ((N - k : ℕ) : ℝ) * Real.pi / N = Real.pi - k * Real.pi / N := by
    rw [Nat.cast_sub hk]
    field_simp
  rw [this, Real.sin_pi_sub]

/-- Step 1: the formula for odd `N`. -/
theorem odd {N : ℕ} (hN : Odd N) : S N = ((N : ℝ) ^ 2 - 1) / 3 := by
  obtain ⟨m, rfl⟩ := hN
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [S]
  have twice : S (2 * m + 1) =
      2 * ∑ k ∈ Icc 1 m, 1 / Real.sin (k * Real.pi / (2 * m + 1 : ℕ)) ^ 2 := by
    rw [S, ← sum_Ico_consecutive (fun k : ℕ => 1 / Real.sin (k * Real.pi / (2 * m + 1 : ℕ)) ^ 2)
        (show 1 ≤ m + 1 by omega) (show m + 1 ≤ 2 * m + 1 by omega),
      Ico_add_one_right_eq_Icc, show ∀ t : ℝ, 2 * t = t + t from two_mul]
    congr 1
    refine sum_nbij' (fun k : ℕ => 2 * m + 1 - k) (fun k : ℕ => 2 * m + 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ico] at hk; rw [mem_Icc]; omega
    · intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
    · intro k hk; rw [mem_Ico] at hk; omega
    · intro k hk; rw [mem_Icc] at hk; omega
    · intro k hk
      rw [mem_Ico] at hk
      exact (mirror (by omega) (by omega)).symm
  have known := (CotangentSum.cotangentSum hm).2
  push_cast at twice ⊢
  rw [twice, known]
  ring

/-- Step 2: the identity for the half angles. -/
lemma halves {x : ℝ} (h₀ : 0 < x) (h₁ : x < Real.pi) :
    1 / Real.sin (x / 2) ^ 2 + 1 / Real.sin ((x + Real.pi) / 2) ^ 2 = 4 / Real.sin x ^ 2 := by
  have hs : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have double : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  calc _ = 1 / Real.sin (x / 2) ^ 2 + 1 / Real.cos (x / 2) ^ 2 := by
        rw [add_div, Real.sin_add_pi_div_two]
    _ = 1 / (Real.sin (x / 2) ^ 2 * Real.cos (x / 2) ^ 2) := by
        field_simp
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
    _ = 4 / Real.sin x ^ 2 := by
        rw [double]
        field_simp
        norm_num

/-- The numbers from `1` to `2N - 1` are those below `N`, the number `N`, and those below `N`
increased by `N`. -/
lemma split (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Ico 1 (2 * N), a k = ∑ k ∈ Ico 1 N, a k + (a N + ∑ k ∈ Ico 1 N, a (k + N)) := by
  rw [← sum_Ico_consecutive a hN (show N ≤ 2 * N by omega),
    sum_eq_sum_Ico_succ_bot (show N < 2 * N by omega), sum_Ico_add', two_mul, add_comm 1 N]

/-- Step 2: `S(2N) = 4 S(N) + 1`. -/
theorem doubling {N : ℕ} (hN : 1 ≤ N) : S (2 * N) = 4 * S N + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- the member for the angle `π/2`, and the two halves on both sides of it
  have parts : S (2 * N) = ∑ k ∈ Ico 1 N, 1 / Real.sin (k * Real.pi / (2 * N : ℕ)) ^ 2 +
      (1 + ∑ k ∈ Ico 1 N, 1 / Real.sin ((k + N : ℕ) * Real.pi / (2 * N : ℕ)) ^ 2) := by
    have right : (N : ℝ) * Real.pi / (2 * N : ℕ) = Real.pi / 2 := by
      push_cast
      field_simp
    rw [S, split _ hN, right, Real.sin_pi_div_two]
    norm_num only
  have sum : ∑ k ∈ Ico 1 N, 1 / Real.sin (k * Real.pi / (2 * N : ℕ)) ^ 2 +
      ∑ k ∈ Ico 1 N, 1 / Real.sin ((k + N : ℕ) * Real.pi / (2 * N : ℕ)) ^ 2 = 4 * S N := by
    rw [S, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hk₁ : (k : ℝ) < N := by exact_mod_cast hk.2
    have hp := Real.pi_pos
    have h := halves (x := k * Real.pi / N) (by positivity)
      (by rw [div_lt_iff₀ hN']; nlinarith)
    rw [mul_one_div, ← h]
    congr 4 <;> push_cast <;> field_simp
  rw [parts, ← sum]
  ring

/-- Step 3, and the certificate of x.nt.second-proofs.cosecants.solution: `S(N) = (N² - 1)/3`
for every `N ≥ 1`, by induction on the exponent `r` in `N = 2^r M` with odd `M`. -/
theorem cosecants {N : ℕ} (hN : 1 ≤ N) : S N = ((N : ℝ) ^ 2 - 1) / 3 := by
  obtain ⟨r, M, hM, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.one_le_iff_ne_zero.mp hN)
  clear hN
  induction r with
  | zero => simpa using odd hM
  | succ r ih =>
    rw [show 2 ^ (r + 1) * M = 2 * (2 ^ r * M) by ring,
      doubling (Nat.mul_pos (by positivity) hM.pos), ih]
    push_cast
    ring

/-- The check in x.nt.second-proofs.cosecants.solution: the members for `N = 2, 3, 4`, computed
from the known sines, add up to `1`, `8/3` and `5`. -/
theorem check : S 2 = 1 ∧ (S 3 = 4 / 3 + 4 / 3 ∧ S 3 = 8 / 3) ∧ (S 4 = 2 + 1 + 2 ∧ S 4 = 5) := by
  have two : S 2 = 1 := by
    simp [S]
  have three : S 3 = 4 / 3 + 4 / 3 := by
    have h₁ : 1 / Real.sin (Real.pi / 3) ^ 2 = 4 / 3 := CotangentSum.smallest.2
    have h₂ := mirror (N := 3) (k := 1) (by decide) (by decide)
    norm_num [S, sum_Ico_succ_top] at h₁ h₂ ⊢
    rw [h₂, h₁]
    norm_num
  have four : S 4 = 2 + 1 + 2 := by
    have h₁ : 1 / Real.sin (Real.pi / 4) ^ 2 = 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h₂ : Real.sin (2 * Real.pi / 4) = 1 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h₃ := mirror (N := 4) (k := 1) (by decide) (by decide)
    norm_num [S, sum_Ico_succ_top] at h₁ h₂ h₃ ⊢
    rw [h₃, h₂, h₁]
    norm_num
  exact ⟨two, ⟨three, by rw [three]; norm_num⟩, four, by rw [four]; norm_num⟩

end Arche.Lessons.ClassicalNumbers.Cosecants
