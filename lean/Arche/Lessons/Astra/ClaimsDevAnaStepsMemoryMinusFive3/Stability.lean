import Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive3.Tests
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive3.Stability
open Filter Topology

theorem stability (a : ℝ) (e : ℕ → ℝ) (h0 : e 0 = 0) (h1 : e 1 = 1)
    (step : ∀ n, e (n+2) = a * e (n+1) + (1-a) * e n) :
    ((∃ M, ∀ n, |e n| ≤ M) ↔ 0 ≤ a ∧ a < 2) ∧
    (a < 0 ∨ 2 < a → (∀ᶠ n in atTop, e n ≠ 0) ∧
      Tendsto (fun n => e (n+1) / e n) atTop (𝓝 (a-1))) := by
  have one (n : ℕ) : e (n+1) = (a-1) * e n + 1 := by
    induction n with
    | zero => simp [h0,h1]
    | succ n ih =>
      rw [step n]
      linear_combination ih
  have form (n : ℕ) : (2-a) * e n = 1 - (a-1)^n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [one, pow_succ]
      linear_combination (a-1) * ih
  have grow (out : a < 0 ∨ 2 < a) : Tendsto (fun n => |e n|) atTop atTop := by
    have big : 1 < |a-1| := by rw [lt_abs]; rcases out with h|h <;> first | left; linarith | right; linarith
    have pos : 0 < |2-a| := abs_pos.mpr (by rcases out with h|h <;> linarith)
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt big).eventually
      (eventually_ge_atTop (M * |2-a| + 1))] with n hn
    have est := abs_sub_abs_le_abs_sub ((a-1)^n) 1
    rw [abs_sub_comm, ← form n, abs_mul, abs_pow, abs_one] at est
    apply le_of_mul_le_mul_left _ pos
    linarith
  constructor
  · constructor
    · rintro ⟨M, hM⟩
      have outside : ¬ (a < 0 ∨ 2 < a) := by
        intro out
        obtain ⟨n,hn⟩ := ((grow out).eventually (eventually_gt_atTop M)).exists
        exact (hM n).not_gt hn
      have ne : a ≠ 2 := by
        rintro rfl
        have line (n : ℕ) : e n = (n : ℝ) := by
          induction n with
          | zero => simp [h0]
          | succ n ih => rw [one, ih]; push_cast; ring
        obtain ⟨n, hn⟩ := exists_nat_gt M
        have m := hM n
        rw [line, abs_of_nonneg (Nat.cast_nonneg _)] at m
        exact m.not_gt hn
      exact ⟨le_of_not_gt fun h => outside (.inl h),
        lt_of_le_of_ne (le_of_not_gt fun h => outside (.inr h)) ne⟩
    · rintro ⟨lo,hi⟩
      refine ⟨2/(2-a), fun n => ?_⟩
      have pos := sub_pos.mpr hi
      rw [le_div_iff₀ pos, mul_comm, ← abs_of_pos pos, ← abs_mul, form]
      have p : |a-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have q : |(a-1)^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) p
      exact le_trans (abs_sub _ _) (by rw [abs_one]; linarith)
  · intro out
    have ne : ∀ᶠ n in atTop, e n ≠ 0 := by
      filter_upwards [(grow out).eventually (eventually_gt_atTop 0)] with n hn using abs_pos.mp hn
    have small : Tendsto (fun n => (e n)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.norm_eq_abs, Pi.inv_def] using (grow out).inv_tendsto_atTop
    refine ⟨ne, ?_⟩
    have h := small.const_add (a-1)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [ne] with n hn
    rw [one, add_div, mul_div_cancel_right₀ _ hn, one_div]

theorem certificate : Tests.polynomialClaims ∧
    ∀ (a : ℝ) (e : ℕ → ℝ), e 0 = 0 → e 1 = 1 →
      (∀ n, e (n+2) = a * e (n+1) + (1-a) * e n) →
      ((∃ M, ∀ n, |e n| ≤ M) ↔ 0 ≤ a ∧ a < 2) ∧
      (a < 0 ∨ 2 < a → (∀ᶠ n in atTop, e n ≠ 0) ∧
        Tendsto (fun n => e (n+1) / e n) atTop (𝓝 (a-1))) :=
  ⟨Tests.verified, stability⟩

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive3.Stability
