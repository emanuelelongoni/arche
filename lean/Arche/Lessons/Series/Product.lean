import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Series.Product

variable {K : Type*} [RCLike K]

noncomputable def coeff (a b : ℕ → K) (n : ℕ) :=
  ∑ k ∈ range (n+1), a k * b (n-k)

private lemma triangle (a b : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (n+1), coeff a b i =
    ∑ k ∈ range (n+1), a k * ∑ j ∈ range (n-k+1), b j := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [sum_range_succ, ih, coeff, sum_range_succ _ (n+1), ← add_assoc,
      ← sum_add_distrib, sum_range_succ _ (n+1)]
    congr 1
    · apply sum_congr rfl
      intro k hk
      have le := mem_range.mp hk
      rw [show n+1-k = n-k+1 by omega, sum_range_succ b (n-k+1), mul_add]
    · simp

/-- ana.series.cauchy-product.proof. Only the first series needs absolute convergence. -/
theorem product (a b : ℕ → K) (A B : K) (α : ℝ)
    (ha : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A))
    (hab : Tendsto (fun n => ∑ i ∈ range n, ‖a i‖) atTop (𝓝 α))
    (hb : Tendsto (fun n => ∑ i ∈ range n, b i) atTop (𝓝 B)) :
    Tendsto (fun n => ∑ i ∈ range n, coeff a b i) atTop (𝓝 (A*B)) := by
  let β := fun n => (∑ i ∈ range (n+1), b i) - B
  have hz : Tendsto β atTop (𝓝 0) := by
    simpa [β, Function.comp_def] using (hb.comp (tendsto_add_atTop_nat 1)).sub_const B
  have step1 (n) : ∑ i ∈ range (n+1), coeff a b i =
      (∑ i ∈ range (n+1), a i)*B + coeff a β n := by
    rw [triangle, sum_mul, coeff, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold β
    ring
  obtain ⟨L, hL⟩ := hz.norm.bddAbove_range
  have bound (i) : ‖β i‖ ≤ L := hL ⟨i, rfl⟩
  have lp := (norm_nonneg _).trans (bound 0)
  let P := fun n => ∑ i ∈ range n, ‖a i‖
  have upper (n) : P n ≤ α := ge_of_tendsto hab (eventually_atTop.2 ⟨n, fun m hm =>
    sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => norm_nonneg _)⟩)
  have ap : 0 ≤ α := by simpa [P] using upper 0
  have step2 : Tendsto (coeff a β) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro d hd
    let e := d/2/(α+1)
    have ep : 0 < e := by unfold e; positivity
    obtain ⟨N, hn⟩ := Metric.tendsto_atTop.mp hz e ep
    have tail : Tendsto (fun n => (P (n+1)-P (n-N))*L) atTop (𝓝 0) := by
      simpa [P, Function.comp_def] using ((hab.comp (tendsto_add_atTop_nat 1)).sub
        (hab.comp (tendsto_sub_atTop_nat N))).mul_const L
    filter_upwards [eventually_ge_atTop N, tail.eventually (gt_mem_nhds (half_pos hd))]
      with n hN small
    have le : n-N ≤ n+1 := by omega
    let f := fun k => ‖a k * β (n-k)‖
    have first : ∑ k ∈ range (n-N), f k ≤ α*e := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (upper (n-N)) ep.le)
      unfold P
      rw [sum_mul]
      apply sum_le_sum
      intro k hk
      have lt := mem_range.mp hk
      rw [show f k = _ from norm_mul (a k) (β (n-k))]
      exact mul_le_mul_of_nonneg_left (by simpa using
        (hn (n-k) (by omega)).le) (norm_nonneg _)
    have last : ∑ k ∈ Ico (n-N) (n+1), f k < d/2 := by
      change (P (n+1)-P (n-N))*L < d/2 at small
      apply lt_of_le_of_lt _ small
      unfold P
      rw [← sum_Ico_eq_sub _ le, sum_mul]
      exact sum_le_sum fun k _ => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _))
    rw [dist_zero_right, coeff]
    apply (norm_sum_le _ _).trans_lt
    rw [← sum_range_add_sum_Ico _ le]
    have eq : e*(α+1) = d/2 := div_mul_cancel₀ _ (by positivity)
    exact (add_le_add first last.le).trans_lt (by nlinarith)
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [step1]
  simpa [Function.comp_def] using
    ((ha.comp (tendsto_add_atTop_nat 1)).mul_const B).add step2

noncomputable def weight (n : ℕ) := 1 / Real.sqrt (n+1)
noncomputable def term (n : ℕ) := (-1 : ℝ)^n * weight n

/-- ana.series.false-product.witness. Both factors are the same alternating series. -/
theorem divergent :
    (∃ s, Tendsto (fun n => ∑ i ∈ range n, term i) atTop (𝓝 s)) ∧
    (∀ n, 1 ≤ |coeff term term n|) ∧
    ¬ ∃ s, Tendsto (fun n => ∑ i ∈ range n, coeff term term i) atTop (𝓝 s) := by
  have anti : Antitone weight := fun i j h =>
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim : Tendsto weight atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp inf)
  refine ⟨anti.tendsto_alternating_series_of_tendsto_zero lim, ?_⟩
  have lower (n : ℕ) : 1 ≤ |coeff term term n| := by
    have eq : coeff term term n = (-1 : ℝ)^n *
        ∑ k ∈ range (n+1), weight k * weight (n-k) := by
      rw [coeff, mul_sum]
      apply sum_congr rfl
      intro k hk
      have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      unfold term
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le le]
    rw [eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    apply le_trans _ (le_abs_self _)
    calc
      _ ≤ ∑ _k ∈ range (n+1), (2:ℝ)/(n+2) := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have le := Nat.le_of_lt_succ (mem_range.mp hk)
        unfold weight
        rw [one_div, one_div, ← mul_inv, ← one_div, Nat.cast_sub le]
        have p : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast le)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt ((n:ℝ)-k+1)),
          Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity),
          Real.sq_sqrt (show 0 ≤ (n:ℝ)-k+1 by positivity)]
  refine ⟨lower, ?_⟩
  rintro ⟨s, hs⟩
  have z : Tendsto (coeff term term) atTop (𝓝 0) := by
    simpa [Function.comp_def, sum_range_succ] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  obtain ⟨n, hn⟩ := (z.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))).exists
  exact (lower n).not_gt hn

end Arche.Lessons.Series.Product
