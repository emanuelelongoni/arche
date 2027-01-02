import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Problems

open Filter Set Polynomial
open scoped Topology

/-- Each power is continuous at the omitted endpoint and has value one there. -/
private theorem not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x^n) (fun _ => 0) atTop (Ico 0 1) := by
  intro h
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num)).exists
  have bound : Ico (0 : ℝ) 1 ⊆ {x : ℝ | x^n ≤ 1/2} := by
    intro x hx
    have e := hn x hx
    rw [Real.dist_eq, zero_sub, abs_neg] at e
    exact (le_abs_self _).trans e.le
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  have hl : (1 : ℝ)^n ≤ 1/2 :=
    closure_minimal bound (isClosed_le (continuous_id.pow n) continuous_const) h1
  norm_num at hl

/-- The differences from a fixed late polynomial are bounded on the entire
line, hence constant. Evaluation at zero recovers their limiting constant. -/
private theorem polynomials (p : ℕ → ℝ[X]) (f : ℝ → ℝ)
    (h : TendstoUniformly (fun n => (p n).eval) f atTop) :
    ∃ (N : ℕ) (a : ℕ → ℝ) (c : ℝ), (∀ n ≥ N, p n = p N + C (a n)) ∧
      Tendsto a atTop (𝓝 c) ∧ ∀ x, f x = (p N).eval x + c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp h 1 one_pos)
  let a := fun n => (p n).eval 0 - (p N).eval 0
  have late (n : ℕ) (hn : N ≤ n) : p n = p N + C (a n) := by
    have deg : (p n - p N).degree ≤ 0 := by
      by_contra! hdeg
      obtain ⟨x,hx⟩ := (((p n - p N).abs_tendsto_atTop hdeg).eventually_gt_atTop 2).exists
      rw [eval_sub, ← Real.dist_eq] at hx
      have htri := dist_triangle ((p n).eval x) (f x) ((p N).eval x)
      rw [dist_comm ((p n).eval x) (f x)] at htri
      linarith [hN n hn x, hN N le_rfl x]
    have eq := eq_C_of_degree_le_zero deg
    rw [coeff_zero_eq_eval_zero, eval_sub] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  have ta : Tendsto a atTop (𝓝 (f 0 - (p N).eval 0)) :=
    (h.tendsto_at 0).sub_const _
  refine ⟨N,a,_,late,ta,fun x => ?_⟩
  apply tendsto_nhds_unique (h.tendsto_at x)
  apply (ta.const_add ((p N).eval x)).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [late n hn, eval_add, eval_C]

/-- On any bounded set, majorize the terms by a numerical exponential series. -/
private theorem exp_series (s : Set ℝ) (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) =>
      ∑ k ∈ Finset.range (n+1), x^k / (k.factorial : ℝ)) Real.exp atTop s := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hs
  have major (k : ℕ) (x : ℝ) (hx : x ∈ s) :
      ‖x^k / (k.factorial : ℝ)‖ ≤ R^k / (k.factorial : ℝ) := by
    rw [norm_div, norm_pow, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) (hR x hx) k) (by positivity)
  have h := tendstoUniformlyOn_tsum_nat (f := fun k (x : ℝ) => x^k / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial R) major
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact fun v hv => (tendsto_add_atTop_nat 1).eventually (h v hv)

/-- All three problems on uniform convergence. -/
theorem certificate :
    (∀ F : ℕ → Icc (0 : ℝ) 1 → ℝ, (∀ n, Continuous (F n)) →
      (∀ n x, F (n+1) x ≤ F n x) → (∀ x, Tendsto (F · x) atTop (𝓝 0)) →
      TendstoUniformly F (fun _ => 0) atTop) ∧
    (∀ n : ℕ, ContinuousOn (fun x : ℝ => x^n) (Ico 0 1)) ∧
    (∀ x ∈ Ico (0 : ℝ) 1, Antitone (fun n : ℕ => x^n) ∧
      Tendsto (fun n : ℕ => x^n) atTop (𝓝 0)) ∧
    (¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x^n) (fun _ => 0) atTop (Ico 0 1)) ∧
    (∀ (p : ℕ → ℝ[X]) (f : ℝ → ℝ), TendstoUniformly (fun n => (p n).eval) f atTop →
      ∃ (N : ℕ) (a : ℕ → ℝ) (c : ℝ), (∀ n ≥ N, p n = p N + C (a n)) ∧
        Tendsto a atTop (𝓝 c) ∧ ∀ x, f x = (p N).eval x + c) ∧
    (∀ s : Set ℝ, Bornology.IsBounded s →
      TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) =>
        ∑ k ∈ Finset.range (n+1), x^k / (k.factorial : ℝ)) Real.exp atTop s) := by
  refine ⟨?_,fun n => (continuous_id.pow n).continuousOn,?_,not_uniform,polynomials,exp_series⟩
  · intro F hc ha ht
    have anti : Antitone F := antitone_nat_of_succ_le ha
    have nonneg (n : ℕ) (x) : 0 ≤ F n x :=
      le_of_tendsto (ht x) ((eventually_ge_atTop n).mono fun _ h => anti h x)
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    by_contra bad
    have high (n : ℕ) : ∃ x, ε ≤ F n x := by
      by_contra! h
      apply bad
      filter_upwards [eventually_ge_atTop n] with k hk x
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (nonneg k x)]
      exact (anti hk x).trans_lt (h x)
    choose x hx using high
    obtain ⟨y,_,σ,hσ,lim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (x n))
    have at_y (m : ℕ) : ε ≤ F m y := by
      apply ge_of_tendsto ((hc m).continuousAt.tendsto.comp lim)
      filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
      exact (hx (σ n)).trans (anti hn (x (σ n)))
    exact hε.not_ge (ge_of_tendsto' (ht y) at_y)
  · intro x hx
    exact ⟨fun _ _ h => pow_le_pow_of_le_one hx.1 hx.2.le h,
      tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2⟩

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Problems
