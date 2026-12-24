import Mathlib

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.SignsMartingale

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Set Ω}

def past (hm : ∀ i, MeasurableSet (E i)) : Filtration ℕ M where
  seq n := generateFrom {s | ∃ i < n, E i = s}
  mono' _ _ h := generateFrom_mono fun _ ⟨i, hi, he⟩ => ⟨i, hi.trans_le h, he⟩
  le' _ := generateFrom_le fun _ ⟨i, _, he⟩ => he ▸ hm i

def bet (E : ℕ → Set Ω) (a : ℕ → ℝ) (i : ℕ) (ω : Ω) :=
  (E i).indicator (fun _ => 2 * a i) ω - a i

variable (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ)
  (hp : ∀ i, μ.real (E i) = 1/2) (a : ℕ → ℝ)

omit M in
lemma measurableBet (i : ℕ) {m : MeasurableSpace Ω} (h : MeasurableSet[m] (E i)) :
    Measurable[m] (bet E a i) :=
  (measurable_const.indicator h).sub measurable_const

include hm in
lemma lp (i : ℕ) : MemLp (bet E a i) 2 μ :=
  ((memLp_const (2 * a i)).indicator (hm i).nullMeasurableSet).sub (memLp_const (a i))

include hm hp in
lemma fair (i : ℕ) : ∫ ω, bet E a i ω ∂μ = 0 := by
  unfold bet
  rw [integral_sub ((integrable_const _).indicator (hm i)) (integrable_const _),
    integral_indicator (hm i), setIntegral_const, hp, integral_const]
  simp

include hm hi in
omit [IsProbabilityMeasure μ] in
lemma fresh (i : ℕ) {f : Ω → ℝ} (hf : Measurable[past hm i] f) :
    IndepFun (bet E a i) f μ :=
  indep_of_indep_of_le (hi.indep_generateFrom_lt hm i)
    (measurableBet a i (measurableSet_generateFrom (by simp : E i ∈ ({E i} : Set (Set Ω))))).comap_le
    hf.comap_le

include hm hi hp in
lemma second (s : Finset ℕ) :
    (∫ ω, (∑ i ∈ s, bet E a i ω)^2 ∂μ) = ∑ i ∈ s, (a i)^2 := by
  have pair : Set.Pairwise ↑s fun i j => IndepFun (bet E a i) (bet E a j) μ := by
    have aux (i j : ℕ) (h : j < i) : IndepFun (bet E a i) (bet E a j) μ :=
      fresh hm hi a i (measurableBet a j (measurableSet_generateFrom ⟨j,h,rfl⟩))
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact (aux j i h).symm
    · exact aux i j h
  have hv := IndepFun.variance_sum (fun i (_ : i ∈ s) => lp hm a i (μ := μ)) pair
  have hz : (∫ ω, (∑ i ∈ s, bet E a i) ω ∂μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (lp hm a i).integrable (by norm_num))]
    simp [fair hm hp a]
  rw [variance_of_integral_eq_zero (memLp_finsetSum' s (fun i _ => lp hm a i)).aemeasurable hz] at hv
  simp only [Finset.sum_apply] at hv
  rw [hv]
  apply sum_congr rfl
  intro i _
  rw [variance_of_integral_eq_zero (lp hm a i).aemeasurable (fair hm hp a i)]
  have he : (fun ω => bet E a i ω ^ 2) = fun _ => a i ^ 2 := by
    funext ω
    by_cases h : ω ∈ E i <;> simp [bet,h]
    ring
  simp [he]

include hm hi hp in
/-- prob.limits.random-signs.proof-by-martingales. E i is the positive sign event. -/
theorem convergence (ha : Summable fun i => a i ^ 2) :
    ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ range n, bet E a i ω) atTop (𝓝 l) := by
  let S := fun n ω => ∑ i ∈ range n, bet E a i ω
  have ad : StronglyAdapted (past hm) S := by
    intro n
    exact (show Measurable[past hm n] (S n) from by
      unfold S
      apply Finset.measurable_fun_sum
      intro i h
      apply measurableBet
      exact measurableSet_generateFrom ⟨i,mem_range.mp h,rfl⟩).stronglyMeasurable
  have sl (n) : MemLp (S n) 2 μ := memLp_finsetSum (range n) fun i _ => lp hm a i
  have mart : Martingale S (past hm) μ := by
    apply martingale_of_setIntegral_eq_succ ad (fun i => (sl i).integrable (by norm_num))
    intro i A hA
    have h := (past hm).le i A hA
    have he := fresh hm hi a i (measurable_const.indicator hA :
      Measurable[past hm i] (A.indicator (fun _ => (1:ℝ))))
    have eq := he.integral_mul_eq_mul_integral (lp hm a i).aestronglyMeasurable
      (measurable_const.indicator h).aestronglyMeasurable
    rw [fair hm hp a, zero_mul] at eq
    have hz : ∫ ω in A, bet E a i ω ∂μ = 0 := by
      rw [← integral_indicator h]
      convert eq using 2
      funext ω
      by_cases hw : ω ∈ A <;> simp [hw]
    simp only [S, sum_range_succ]
    rw [integral_add ((sl i).integrable (by norm_num)).integrableOn
      ((lp hm a i).integrable (by norm_num)).integrableOn, hz, add_zero]
  apply mart.submartingale.exists_ae_tendsto_of_bdd
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top
    (r := 1 + ∑' i, a i ^ 2))
  rw [eLpNorm_one_eq_lintegral_eNorm (sl n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm ((sl n).integrable (by norm_num))]
  apply ENNReal.ofReal_le_ofReal
  have h := variance_nonneg (fun ω => ‖S n ω‖) μ
  rw [variance_eq_sub (sl n).norm] at h
  simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at h
  have he : (∫ ω, S n ω ^ 2 ∂μ) = _ := second hm hi hp a (range n)
  rw [he] at h
  simp only [Real.norm_eq_abs]
  nlinarith [ha.sum_le_tsum (range n) (fun i _ => sq_nonneg (a i))]

include hm hi hp in
/-- prob.limits.random-signs.proof-by-martingales, harmonic example. -/
theorem harmonic :
    (∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ range n,
      bet E (fun j => 1 / ((j : ℝ)+1)) i ω) atTop (𝓝 l)) ∧
    ¬ Summable (fun j : ℕ => 1 / ((j : ℝ)+1)) := by
  constructor
  · apply convergence hm hi hp
    simpa [div_pow] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  · simpa using mt (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
      Real.not_summable_one_div_natCast

end Arche.Lessons.LimitTheorems.SignsMartingale
