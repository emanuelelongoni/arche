import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Series.Averages

/-- ana.series.cesaro.proof. The first entry has index zero. -/
theorem cesaro {K : Type*} [RCLike K] (a : ℕ → K) (l : K)
    (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / n) atTop (𝓝 l) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  let e := d/2
  have he : 0 < e := half_pos hd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h e he
  let C := ∑ i ∈ range N, ‖a i-l‖
  have lim : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop N, lim.eventually (gt_mem_nhds he)] with n hn small
  have np : 0 < n := by omega
  have nr : (0 : ℝ) < n := by positivity
  have nk : (n : K) ≠ 0 := by exact_mod_cast np.ne'
  have tail : ∑ i ∈ Ico N n, ‖a i-l‖ ≤ n*e := by
    calc
      _ ≤ ∑ _i ∈ Ico N n, e := sum_le_sum fun i hi => by
        simpa [dist_eq_norm] using (hN i (mem_Ico.mp hi).1).le
      _ = ((n-N : ℕ) : ℝ)*e := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n N) he.le
  have split : ‖∑ i ∈ range n, (a i-l)‖ ≤ C+n*e := by
    apply (norm_sum_le _ _).trans
    rw [← sum_range_add_sum_Ico _ hn.le]
    exact add_le_add le_rfl tail
  have eq : (∑ i ∈ range n, a i)/n-l = (∑ i ∈ range n, (a i-l))/n := by
    simp [sum_sub_distrib, nsmul_eq_mul, sub_div, nk]
  rw [dist_eq_norm, eq, norm_div, RCLike.norm_natCast]
  change C / (n : ℝ) < e at small
  apply (div_le_div_of_nonneg_right split nr.le).trans_lt
  rw [add_div, mul_div_cancel_left₀ _ nr.ne']
  unfold e at *
  linarith

/-- ana.series.false-cesaro.witness. -/
theorem alternating :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, (-1 : ℝ)^(i+1))/n) atTop (𝓝 0) ∧
    ¬ ∃ l, Tendsto (fun n : ℕ => (-1 : ℝ)^n) atTop (𝓝 l) := by
  have formula (n : ℕ) : (∑ i ∈ range n, (-1 : ℝ)^(i+1)) = ((-1 : ℝ)^n-1)/2 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  have ev (n : ℕ) : (-1 : ℝ)^(2*n) = 1 := by rw [pow_mul]; norm_num
  have od (n : ℕ) : (-1 : ℝ)^(2*n+1) = -1 := by rw [pow_succ, ev]; norm_num
  constructor
  · have lim : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply squeeze_zero_norm (a := fun n : ℕ => (1:ℝ)/n) _ lim
    intro n
    rw [formula, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, ev]; norm_num
    · rw [hk, od]; norm_num
  · rintro ⟨l, h⟩
    have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    have t' : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ _) t
    have x : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 l) := by
      simpa only [Function.comp_def, ev] using h.comp t
    have y : Tendsto (fun _ : ℕ => (-1:ℝ)) atTop (𝓝 l) := by
      simpa only [Function.comp_def, od] using h.comp t'
    have h1 : l = 1 := tendsto_nhds_unique x tendsto_const_nhds
    have h2 : l = -1 := tendsto_nhds_unique y tendsto_const_nhds
    linarith

/-- ana.series.stolz.proof. Both sequences start at index zero. -/
theorem stolz (a b : ℕ → ℝ) (L : ℝ) (hb : StrictMono b)
    (hu : ¬ BddAbove (Set.range b))
    (h : Tendsto (fun n => (a (n+1)-a n)/(b (n+1)-b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n/b n) atTop (𝓝 L) := by
  have inf := tendsto_atTop_atTop_of_monotone' hb.monotone hu
  apply Metric.tendsto_nhds.mpr
  intro d hd
  let e := d/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h e he
  have step1 (n) (hn : N ≤ n) :
      |(a n-a N)-L*(b n-b N)| ≤ e*(b n-b N) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have p := sub_pos.mpr (hb (Nat.lt_succ_self k))
      have v := hN k hk
      rw [Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, div_lt_iff₀ p] at v
      rw [abs_le] at ih ⊢
      rw [abs_lt] at v
      constructor <;> linarith
  have vanish (c : ℝ) : Tendsto (fun n => c/b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop inf
  filter_upwards [eventually_ge_atTop N, inf.eventually (eventually_gt_atTop 0),
    (vanish |a N-L*b N|).eventually (gt_mem_nhds he),
    (vanish (b N)).eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))]
    with n hn p small low
  change 0 < b n at p
  change |a N-L*b N| / b n < e at small
  change -1 < b N/b n at low
  rw [lt_div_iff₀ p] at low
  rw [div_lt_iff₀ p] at small
  rw [Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, div_lt_iff₀ p, abs_lt]
  have u := abs_le.mp (step1 n hn)
  have v := abs_lt.mp small
  have de : d = 3*e := by unfold e; ring
  rw [de]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left low he]

end Arche.Lessons.Series.Averages
