import Mathlib
open Filter Finset Topology Real
namespace Arche.Lessons.Series.Basel
noncomputable section

private def angle (N k : ℕ) := (2*(k:ℝ)+1)*π/(2*N)
private def c (x : ℝ) := 1 / sin x ^ 2
private def a (k : ℕ) := 1 / (k:ℝ)^2

private lemma small {N k : ℕ} (hk : k < N) : 0 < angle N k ∧ angle N k < π := by
  have : 0 < N := by omega
  unfold angle
  constructor
  · positivity
  rw [div_lt_iff₀ (by positivity), mul_comm π]
  apply mul_lt_mul_of_pos_right _ pi_pos
  exact_mod_cast (show 2*k+1 < 2*N by omega)

private lemma splitAngle (x : ℝ) (hx : sin x ≠ 0) :
    4*c x = c (x/2) + c ((x+π)/2) := by
  have e : sin x = 2*sin (x/2)*cos (x/2) := by
    exact (congrArg sin (show x = 2*(x/2) by ring)).trans (sin_two_mul _)
  rw [e] at hx
  have h := (mul_ne_zero_iff.mp hx)
  have := (mul_ne_zero_iff.mp h.1).2
  have := h.2
  unfold c
  rw [e, add_div, sin_add_pi_div_two]
  field_simp
  nlinarith [sin_sq_add_cos_sq (x/2)]

private lemma full (n : ℕ) :
    ∑ k ∈ range (2^n), c (angle (2^n) k) = ((2:ℝ)^n)^2 := by
  induction n with
  | zero => simp [angle,c]
  | succ n ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, pow_succ (2:ℝ) n,
      show ((2:ℝ)^n*2)^2 = 4*(2^n)^2 by ring, ← ih, mul_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hl,hu⟩ := small (mem_range.mp hk)
    rw [splitAngle _ (sin_pos_of_pos_of_lt_pi hl hu).ne']
    congr 2 <;> unfold angle <;> push_cast <;> field_simp <;> ring

private lemma half (n : ℕ) :
    2 * ∑ k ∈ range (2^n), c (angle (2^n+2^n) k) = ((2:ℝ)^n*2)^2 := by
  have h := full (n+1)
  rw [pow_succ, mul_two, sum_range_add, pow_succ (2:ℝ) n] at h
  rw [two_mul, ← h]
  apply congrArg (fun z : ℝ => (∑ k ∈ range (2^n), c (angle (2^n+2^n) k)) + z)
  rw [← sum_range_reflect (fun k => c (angle (2^n+2^n) k)) (2^n)]
  apply sum_congr rfl
  intro k hk
  have t := mem_range.mp hk
  have e : angle (2^n+2^n) (2^n-1-k) = π - angle (2^n+2^n) (2^n+k) := by
    unfold angle
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  unfold c
  rw [e, sin_pi_sub]

private lemma sandwich {x : ℝ} (h : 0 < x) (u : x < π/2) :
    c x - 1 ≤ 1/x^2 ∧ 1/x^2 ≤ c x := by
  have hs := sin_pos_of_pos_of_lt_pi h (by linarith)
  have hc := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith, u⟩)
  unfold c
  constructor
  · calc
      _ = 1/tan x^2 := by
        rw [tan_eq_sin_div_cos]
        field_simp
        nlinarith [sin_sq_add_cos_sq x]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr; exact (lt_tan h u).le)
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact (sin_lt h).le)

private lemma estimate (n : ℕ) :
    1 - 1/(2*(2:ℝ)^n) ≤ 8/π^2 * ∑ k ∈ range (2^n), a (2*k+1) ∧
    8/π^2 * ∑ k ∈ range (2^n), a (2*k+1) ≤ 1 := by
  let N := 2^n
  let b := angle (N+N)
  have t (k : ℕ) (hk : k ∈ range N) := by
    have h := small (mem_range.mp hk)
    have e : b k = angle N k / 2 := by unfold b angle; push_cast; ring
    exact sandwich (x := b k) (by rw [e]; exact half_pos h.1) (by rw [e]; linarith [h.2])
  have lo := sum_le_sum fun k hk => (t k hk).1
  have hi := sum_le_sum fun k hk => (t k hk).2
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at lo
  have eq : ∑ k ∈ range N, 1/(b k)^2 =
      (2*(N:ℝ)^2) * (8/π^2 * ∑ k ∈ range N, a (2*k+1)) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    unfold b angle a
    have : 0 < N := by unfold N; positivity
    push_cast
    field_simp
    ring
  rw [eq] at lo hi
  have hm : 2 * ∑ k ∈ range N, c (b k) = ((N:ℝ)*2)^2 := by simpa [N,b] using half n
  have hn : (N:ℝ) = 2^n := by simp [N]
  rw [← hn]
  have hp : (0:ℝ) < N := by rw [hn]; positivity
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(N:ℝ)^2 by positivity)
    rw [mul_sub, mul_one, show 2*(N:ℝ)^2*(1/(2*N)) = N by field_simp]
    linarith
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(N:ℝ)^2 by positivity)
    linarith

set_option maxHeartbeats 250000 in
/-- ana.series.basel.proof -/
theorem basel : HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^2) (π^2/6) := by
  have hs : Summable a := Real.summable_one_div_nat_pow.mpr (by decide)
  have ho := hs.comp_injective (i := fun k : ℕ => 2*k+1) (by intro i j h; dsimp at h; omega)
  have he := hs.comp_injective (i := fun k : ℕ => 2*k) (by intro i j h; dsimp at h; omega)
  have hlim := ho.hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hz : Tendsto (fun n : ℕ => 1 - 1/(2*(2:ℝ)^n)) atTop (𝓝 (1-0)) := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have odd : 8/π^2 * (∑' k, a (2*k+1)) = 1 := by
    apply tendsto_nhds_unique (hlim.const_mul (8/π^2))
    rw [sub_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds
      (fun n => (estimate n).1) (fun n => (estimate n).2)
  field_simp at odd
  have even : (∑' k, a (2*k)) = 1/4 * ∑' k, a k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold a
    push_cast
    ring
  have h := tsum_even_add_odd (f := a) he ho
  rw [even] at h
  have total : ∑' k, a k = π^2/6 := by linarith
  simpa [a] using (show HasSum (fun n => a (n+1)) (π^2/6) by
    rw [hasSum_nat_add_iff (f := a) 1]
    rw [sum_range_one, show a 0 = 0 by simp [a], add_zero, ← total]
    exact hs.hasSum)

end
end Arche.Lessons.Series.Basel
