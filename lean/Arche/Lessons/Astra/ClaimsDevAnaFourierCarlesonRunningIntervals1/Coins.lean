import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Coins
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Index n denotes the first n+1 coins, numbered from zero. -/
def S (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ range (n+1), X i ω

private theorem centered {X : ℕ → Ω → ℝ} (a : ℕ → ℝ)
    (hm : ∀ i, StronglyMeasurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (ha : ∀ i, ∀ᵐ ω ∂μ, X i ω ^ 2 = a i ^ 2) :
    (∀ (n : ℕ) (t : ℝ), 0 < t →
      μ.real {ω | ∃ k ≤ n, t < |S X k ω|} ≤ (∑ i ∈ range (n+1), a i ^ 2) / t ^ 2) ∧
    (Summable (fun i => a i ^ 2) → ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => S X n ω) atTop (𝓝 c)) := by
  have hx (i) : MemLp (X i) 2 μ :=
    (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).2
      ((integrable_const (a i ^ 2)).congr (Filter.EventuallyEq.symm (ha i)))
  have hs (n) : MemLp (S X n) 2 μ :=
    memLp_finsetSum (range (n+1)) (f := X) fun i _ => hx i
  have hint (n) := (hs n).integrable (by norm_num)
  have hsq (n) := (memLp_two_iff_integrable_sq (hs n).aestronglyMeasurable).1 (hs n)
  let F := Filtration.natural X hm
  have hmart : Martingale (S X) F μ := by
    apply martingale_of_condExp_sub_eq_zero_nat _ hint
    · intro n
      rw [show S X (n+1) - S X n = X (n+1) by ext; simp [S, sum_range_succ]]
      simpa only [hz, Pi.zero_def] using hi.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)
    · intro n
      apply Finset.stronglyMeasurable_fun_sum (f := X)
      intro i hi'
      exact (Filtration.stronglyAdapted_natural hm i).mono
        (F.mono (Nat.le_of_lt_succ (mem_range.mp hi')))
  have moment (n) : (∫ ω, S X n ω ^ 2 ∂μ) = ∑ i ∈ range (n+1), a i ^ 2 := by
    have zero : ∫ ω, S X n ω ∂μ = 0 := by
      unfold S
      rw [integral_finsetSum _ (f := X) (fun i _ => (hx i).integrable (by norm_num))]
      simp [hz]
    rw [← variance_of_integral_eq_zero (hint n).aemeasurable zero,
      show S X n = ∑ i ∈ range (n+1), X i by ext; simp [S],
      IndepFun.variance_sum (fun i _ => hx i) (fun _ _ _ _ h => hi.indepFun h)]
    apply sum_congr rfl
    intro i _
    rw [variance_of_integral_eq_zero (hm i).measurable.aemeasurable (hz i)]
    calc
      _ = ∫ _ : Ω, a i ^ 2 ∂μ := integral_congr_ae (ha i)
      _ = _ := by simp
  constructor
  · intro n t ht
    let Y := fun n ω => S X n ω ^ 2
    have hsub : Submartingale Y F μ := by
      refine ⟨fun n => ((hmart.stronglyAdapted n).measurable.pow_const 2).stronglyMeasurable, ?_, hsq⟩
      intro i j hij
      have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := Even.convexOn_pow even_two
      have hj := hc.map_condExp_le_univ (F.le i) (continuous_id.pow 2).lowerSemicontinuous
        (hint j) (hsq j)
      filter_upwards [hj, hmart.condExp_ae_eq hij] with ω hω he
      simp only [Function.comp_apply, he] at hω
      exact hω
    let ε : ℝ≥0 := ⟨t^2, sq_nonneg t⟩
    have hmax := maximal_ineq (ε := ε) hsub (fun n ω => sq_nonneg _) n
    have hbound := hmax.trans (ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral (hsq n) (ae_of_all _ fun _ => sq_nonneg _)))
    rw [moment] at hbound
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    rw [mul_comm]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at hh
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg t)) hh
    rintro ω ⟨k, hk, hω⟩
    have ht' : t ^ 2 ≤ S X k ω ^ 2 := by
      rw [← sq_abs (S X k ω)]
      exact pow_le_pow_left₀ ht.le hω.le _
    exact ht'.trans (Finset.le_sup' (fun i => Y i ω) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  · intro hsum
    apply hmart.submartingale.exists_ae_tendsto_of_bdd
    refine lt_of_le_of_lt (b := ENNReal.ofReal (1 + ∑' i, a i ^ 2)) (iSup_le ?_)
      ENNReal.ofReal_lt_top
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm (hint n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hint n)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ ω, 1 + S X n ω ^ 2 ∂μ := by
        apply integral_mono (hint n).norm ((integrable_const _).add (hsq n))
        intro ω
        simp only [Real.norm_eq_abs, Pi.add_apply]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (S X n ω + 1)],
          by nlinarith [sq_nonneg (S X n ω - 1)]⟩
      _ = 1 + ∑ i ∈ range (n+1), a i ^ 2 := by
        rw [integral_add (integrable_const _) (hsq n), moment]; simp
      _ ≤ _ := add_le_add_right (hsum.sum_le_tsum _ (fun i _ => sq_nonneg _)) _

theorem signs_by_coins (r : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (hm : ∀ i, Measurable (r i)) (hi : iIndepFun r μ)
    (hp : ∀ i, μ.real {ω | r i ω = 1} = 1/2)
    (hn : ∀ i, μ.real {ω | r i ω = -1} = 1/2) :
    let s := S (fun i ω => r i ω * a i)
    (∀ (n : ℕ) (t : ℝ), 0 < t →
      μ.real {ω | ∃ k ≤ n, t < |s k ω|} ≤ (∑ i ∈ range (n+1), a i ^ 2) / t ^ 2) ∧
    (Summable (fun i => a i ^ 2) → ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => s n ω) atTop (𝓝 c)) := by
  let P := fun i => {ω | r i ω = 1}
  let N := fun i => {ω | r i ω = -1}
  have mp (i) : MeasurableSet (P i) := measurableSet_eq_fun (hm i) measurable_const
  have mn (i) : MeasurableSet (N i) := measurableSet_eq_fun (hm i) measurable_const
  have coin (i) : P i ∪ N i ∈ ae μ := by
    apply (mem_ae_iff_prob_eq_one ((mp i).union (mn i))).2
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    have hd : Disjoint (P i) (N i) := by
      refine Set.disjoint_left.mpr fun ω h h' => ?_
      exact (by norm_num : (1 : ℝ) ≠ -1) (Eq.trans (Eq.symm h) h')
    rw [measure_union hd (mn i), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one]
    change μ.real {ω | r i ω = 1} + μ.real {ω | r i ω = -1} = 1
    rw [hp, hn]; norm_num
  refine centered (X := fun i ω => r i ω * a i) a
    (fun i => ((hm i).mul_const _).stronglyMeasurable)
    (hi.comp (fun i x => x * a i) (fun _ => measurable_id.mul_const _)) ?_ ?_
  · intro i
    have h : r i =ᵐ[μ] fun ω => (P i).indicator (fun _ => (1 : ℝ)) ω -
        (N i).indicator (fun _ => (1 : ℝ)) ω := by
      filter_upwards [coin i] with ω hω
      rcases hω with h|h
      · change r i ω = 1 at h
        norm_num [P, N, Set.indicator, h]
      · change r i ω = -1 at h
        norm_num [P, N, Set.indicator, h]
    rw [integral_mul_const, integral_congr_ae h,
      integral_sub ((integrable_const _).indicator (mp i)) ((integrable_const _).indicator (mn i)),
      integral_indicator_const _ (mp i), integral_indicator_const _ (mn i)]
    simp [P, N, hp, hn]
  · intro i
    filter_upwards [coin i] with ω hω
    rcases hω with h|h
    · change r i ω = 1 at h
      simp [h]
    · change r i ω = -1 at h
      simp [h]

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Coins
