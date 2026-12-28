import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsStatistics1.Telephone
noncomputable section

open Filter Finset
open scoped Topology
def Vanish (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → Tendsto (fun n => ∑ i ∈ range n, c i * x^i) atTop (𝓝 0)

lemma shift {c : ℕ → ℝ} (hc : Vanish c) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => (∑ i ∈ range n, c (i+1) * x^i) * x) atTop (𝓝 (-c 0)) := by
  have h := ((hc x hx).comp (tendsto_add_atTop_nat 1)).sub_const (c 0)
  simpa [Function.comp_def, sum_range_succ', sum_mul, pow_succ, mul_assoc] using h

lemma first {c : ℕ → ℝ} (hc : Vanish c) : c 0 = 0 := by
  have ht := ((hc 1 one_pos).comp (tendsto_add_atTop_nat 1)).sub (hc 1 one_pos)
  have hz : Tendsto c atTop (𝓝 0) := by
    simpa [Function.comp_def, sum_range_succ] using ht
  obtain ⟨C,hC⟩ := hz.abs.isBoundedUnder_le.bddAbove_range
  have bound (i : ℕ) : |c i| ≤ C := hC ⟨i,rfl⟩
  have cp := (abs_nonneg _).trans (bound 0)
  have tail (x : ℝ) (hx : 0 < x) (h : x ≤ 1/2) (n j : ℕ) :
      |∑ i ∈ range n, c (i+j) * x^i| ≤ 2*C := by
    induction n generalizing j with
    | zero => simp; positivity
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one, zero_add,
        show ∀ i : ℕ, i + 1 + j = i + (j + 1) by intro i; omega]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos hx]
      have h' := mul_le_mul (ih (j+1)) h hx.le (by positivity)
      linarith [bound j]
  have z : |-c 0| ≤ 0 := by
    have lim : Tendsto (fun x : ℝ => 2*C*x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (2*C)))
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx h
    change 0 < x at hx
    change x < 1 / 2 at h
    apply le_of_tendsto (shift hc x hx).abs
    filter_upwards with n
    rw [abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (tail x hx (le_of_lt h) n 1) (le_of_lt hx)
  simpa using z

lemma unique {c : ℕ → ℝ} (hc : Vanish c) (k : ℕ) : c k = 0 := by
  induction k generalizing c with
  | zero => exact first hc
  | succ k ih =>
    apply ih (c := fun i => c (i+1))
    intro x hx
    simpa [first hc, hx.ne'] using (shift hc x hx).div_const x


theorem telephone (g : ℕ → ℝ)
    (hg : ∀ a : ℝ, 0 < a → Tendsto (fun n =>
      ∑ k ∈ range n, g k * Real.exp (-a) * a^k / k.factorial) atTop (𝓝 (Real.exp (-2*a)))) :
    ∀ k, g k = (-1)^k := by
  let c (k : ℕ) := (g k - (-1)^k) / k.factorial
  have hc : Vanish c := by
    intro x hx
    have he := (NormedSpace.expSeries_div_hasSum_exp (-x)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at he
    have ht := ((hg x hx).mul_const (Real.exp x)).sub he
    rw [← Real.exp_add, show -2*x + x = -x by ring, sub_self] at ht
    apply ht.congr'
    filter_upwards with n
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    dsimp [c]
    rw [Real.exp_neg, neg_eq_neg_one_mul x, mul_pow]
    field_simp
  intro k
  have h := unique hc k
  unfold c at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by positivity))

/-- The alternating rule really does attain the required mean. -/
theorem alternating (a : ℝ) :
    HasSum (fun k : ℕ => (-1:ℝ)^k * Real.exp (-a) * a^k / k.factorial)
      (Real.exp (-2*a)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-a)).mul_right (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -a + -a = -2*a by ring] at h
  apply h.congr_fun
  intro k
  rw [neg_eq_neg_one_mul a, mul_pow]
  ring


end
end Arche.Lessons.Astra.ClaimsStatistics1.Telephone
