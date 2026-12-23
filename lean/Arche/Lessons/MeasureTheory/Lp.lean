import Mathlib
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.Lp

set_option maxHeartbeats 750000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
local notation "L" => Lp ℂ p μ
private lemma nz (p : ℝ≥0∞) [h : Fact (1 ≤ p)] : p ≠ 0 := (zero_lt_one.trans_le h.out).ne'

private lemma energy (ht : p ≠ ∞) (f : L) :
    (∫ x, ‖f x‖ ^ p.toReal ∂μ) = ‖f‖ ^ p.toReal := by
  have pos := ENNReal.toReal_pos (nz p) ht
  have nn : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ := integral_nonneg fun x => by positivity
  rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm (nz p) ht,
    ENNReal.toReal_ofReal (by positivity),Real.rpow_inv_rpow nn pos.ne']

private lemma convex {a b x y z q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (le : z ≤ x+y) (hq : 1 ≤ q) :
    z^q / (a+b)^q ≤ a/(a+b)*(x^q/a^q) + b/(a+b)*(y^q/b^q) := by
  have e := (convexOn_rpow hq).2 (mem_Ici.mpr (div_nonneg hx ha.le))
    (mem_Ici.mpr (div_nonneg hy hb.le)) (div_nonneg ha.le (add_pos ha hb).le)
    (div_nonneg hb.le (add_pos ha hb).le) (by field_simp)
  simp only [smul_eq_mul] at e
  rw [← Real.div_rpow hz (add_pos ha hb).le,← Real.div_rpow hx ha.le,← Real.div_rpow hy hb.le]
  refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by linarith : 0 ≤ q)) e
  field_simp
  linarith

/-- ana.measure.lp.proof (a), the triangle inequality by normalized convexity. -/
theorem triangle (ht : p ≠ ∞) (f g : L) : ‖f+g‖ ≤ ‖f‖ + ‖g‖ := by
  by_cases a : f = 0
  · simp [a]
  by_cases b : g = 0
  · simp [b]
  have ha := norm_pos_iff.mpr a
  have hb := norm_pos_iff.mpr b
  have q : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp.out
  have it (u : L) := (Lp.memLp u).integrable_norm_rpow (nz p) ht
  have e := integral_mono_ae ((it (f+g)).div_const ((‖f‖+‖g‖)^p.toReal))
    ((((it f).div_const (‖f‖^p.toReal)).const_mul (‖f‖/(‖f‖+‖g‖))).add
      (((it g).div_const (‖g‖^p.toReal)).const_mul (‖g‖/(‖f‖+‖g‖))))
    (by
      filter_upwards [Lp.coeFn_add f g] with x hx
      exact convex ha hb (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (hx ▸ norm_add_le (f x) (g x)) q)
  rw [integral_add' (((it f).div_const _).const_mul _) (((it g).div_const _).const_mul _),
    integral_const_mul, integral_const_mul, integral_div, integral_div, integral_div,
    energy ht,energy ht,energy ht,div_self (by positivity : ‖f‖^p.toReal ≠ 0),
    div_self (by positivity : ‖g‖^p.toReal ≠ 0),mul_one,mul_one,← add_div,
    div_self (by positivity), div_le_one (by positivity)] at e
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by linarith : 0 < p.toReal)).mp e

private lemma majorant (ht : p ≠ ∞) (d : ℕ → X → ℂ) (hm : ∀ i, AEStronglyMeasurable (d i) μ)
    (hs : ∑' i, eLpNorm (d i) p μ < ∞) :
    MemLp (fun x => ∑' i, ‖d i x‖ₑ) p μ := by
  let G := fun n => ∑ i ∈ Finset.range n, fun x => ‖d i x‖ₑ
  have mg (n) : AEStronglyMeasurable (G n) μ :=
    Finset.aestronglyMeasurable_sum _ fun i _ => (hm i).eNorm.aestronglyMeasurable
  have m : AEStronglyMeasurable (fun x => ∑' i, ‖d i x‖ₑ) μ :=
    (AEMeasurable.tsum (fun i => (hm i).eNorm)).aestronglyMeasurable
  have mon (x) : Monotone (fun n => G n x) := by
    apply monotone_nat_of_le_succ
    intro n
    simp [G,Finset.sum_apply,Finset.sum_range_succ]
  have lim (x) : Tendsto (fun n => G n x) atTop (𝓝 (∑' i, ‖d i x‖ₑ)) := by
    simpa [G,Finset.sum_apply] using (CompleteLattice.summable (f := fun i => ‖d i x‖ₑ)).hasSum.tendsto_sum_nat
  have mt := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (mg n).aemeasurable.pow_const p.toReal)
    (Eventually.of_forall fun x i j hij => ENNReal.rpow_le_rpow (mon x hij) ENNReal.toReal_nonneg)
    (F := fun x => (∑' i, ‖d i x‖ₑ)^p.toReal)
    (Eventually.of_forall fun x => (lim x).ennrpow_const _)
  refine (memLp_iff_eLpNorm_of_ne_zero (nz p)).2 <| lt_of_le_of_lt ?_ hs
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) ht m]
  simp only [eNorm_eq_self]
  apply le_of_tendsto' (mt.ennrpow_const (1/p.toReal))
  intro n
  have e := eLpNorm_sum_le (μ := μ) (s := Finset.range n)
    (f := fun i x => ‖d i x‖ₑ) hp.out
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) ht (mg n)] at e
  simp only [eNorm_eq_self,eLpNorm_eNorm _ (hm _)] at e
  exact e.trans (sum_le_tsum _)


private lemma series (ht : p ≠ ∞) (u : ℕ → L) (d : ℕ → X → ℂ)
    (md : ∀ i, AEStronglyMeasurable (d i) μ)
    (hs : ∑' i, eLpNorm (d i) p μ < ∞)
    (tel : ∀ x n, ∑ i ∈ Finset.range (n+1), d i x = u n x) :
    ∃ v : L, Tendsto u atTop (𝓝 v) ∧ ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  have m (i) := (Lp.memLp (u i)).aestronglyMeasurable
  let G := fun x => ∑' i, ‖d i x‖ₑ
  have mg : MemLp G p μ := majorant ht d md hs
  have fin : ∀ᵐ x ∂μ, G x < ∞ := by
    have e := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (nz p) ht mg.eLpNorm_lt_top
    simp only [eNorm_eq_self] at e
    filter_upwards [ae_lt_top' (mg.aemeasurable.pow_const _) e.ne] with x hx
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos (nz p) ht)] at hx
    exact lt_irrefl _ hx
  let f := fun x => ∑' i, d i x
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
    filter_upwards [fin] with x hx
    have h := (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne).of_norm.hasSum.tendsto_sum_nat
    simpa only [tel,Function.comp_def] using h.comp (tendsto_add_atTop_nat 1)
  have bf (x) : ‖f x‖ₑ ≤ G x := eNorm_tsum_le_tsum_eNorm
  have mf := aestronglyMeasurable_of_tendsto_ae atTop m lim
  have pf : MemLp f p μ := (memLp_iff_eLpNorm_of_ne_zero (nz p)).2
    (lt_of_le_of_lt (eLpNorm_mono_eNorm mf bf) mg.eLpNorm_lt_top)
  refine ⟨pf.toLp f,?_,?_⟩
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm u f pf]
    have bound (n x) : ‖u n x - f x‖ₑ ≤ (G+G) x := by
      refine eNorm_sub_le.trans (add_le_add ?_ (bf x))
      rw [← tel x n]
      exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
    have big := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (nz p) ht (mg.add mg).eLpNorm_lt_top
    simp only [eNorm_eq_self] at big
    have conv := tendsto_lintegral_of_dominated_convergence'
      (fun x => (G+G) x ^ p.toReal) (f := fun _ => 0)
      (fun n => ((m n).sub mf).eNorm.pow_const p.toReal)
      (fun n => Eventually.of_forall fun x => ENNReal.rpow_le_rpow (bound n x) ENNReal.toReal_nonneg)
      big.ne (by
        filter_upwards [lim] with x hx
        simpa [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos (nz p) ht)] using
          ((hx.sub_const (f x)).eNorm.ennrpow_const p.toReal))
    simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) ht ((m _).sub mf)]
    simpa [ENNReal.zero_rpow_of_pos (inv_pos.mpr (ENNReal.toReal_pos (nz p) ht))]
      using conv.ennrpow_const (1/p.toReal)
  · filter_upwards [lim,pf.coeFn_toLp] with x hx he
    rwa [he]

private lemma fast (ht : p ≠ ∞) (u : ℕ → L)
    (step : ∀ i, edist (u (i+1)) (u i) ≤ (2:ℝ≥0∞)⁻¹^(i+1)) :
    ∃ v : L, Tendsto u atTop (𝓝 v) ∧ ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  let d : ℕ → X → ℂ := fun n => match n with
    | 0 => u 0
    | i+1 => ⇑(u (i+1)) - ⇑(u i)
  have m (i) := (Lp.memLp (u i)).aestronglyMeasurable
  have md (i) : AEStronglyMeasurable (d i) μ := by
    cases i with
    | zero => exact m 0
    | succ i => exact (m _).sub (m _)
  have hs : ∑' i, eLpNorm (d i) p μ < ∞ := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine ENNReal.add_lt_top.mpr ⟨(Lp.memLp (u 0)).eLpNorm_lt_top,?_⟩
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun n : ℕ => (2:ℝ≥0∞)⁻¹^(n+1))
      (fun i => by simpa only [Lp.edist_def] using step i)) ?_
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.inv_lt_top.mpr (by
      exact (tsub_pos_of_lt (by norm_num : (2:ℝ≥0∞)⁻¹ < 1))))
  have tel (x) (n : ℕ) : ∑ i ∈ Finset.range (n+1), d i x = u n x := by
    induction n with
    | zero => simp [d]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [d]
  exact series ht u d md hs tel

private lemma extract (ht : p ≠ ∞) (u : ℕ → L) (hu : CauchySeq u) :
    ∃ v : L, Tendsto u atTop (𝓝 v) ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => u (k n) x) atTop (𝓝 (v x)) := by
  obtain ⟨k,hk,h⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (2:ℝ)⁻¹^(n+1)) (by intro; positivity)
  obtain ⟨v,hv,ae⟩ := fast ht (u ∘ k) (fun i => by
    rw [edist_dist]
    have e := ENNReal.ofReal_le_ofReal (h i (k (i+1)) (hk.monotone (Nat.le_succ i))).le
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat] at e
    exact e)
  exact ⟨v,tendsto_nhds_of_cauchySeq_of_subseq hu hk.tendsto_atTop hv,k,hk,ae⟩

/-- ana.measure.lp.proof (b), completeness and almost everywhere subsequential convergence. -/
theorem complete (ht : p ≠ ∞) :
    CompleteSpace (Lp ℂ p μ) ∧ ∀ u : ℕ → L, ∀ v : L, Tendsto u atTop (𝓝 v) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun n => u (k n) x) atTop (𝓝 (v x)) := by
  constructor
  · apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨v,hv,_⟩ := extract ht u hu
    exact ⟨v,hv⟩
  · intro u v hv
    obtain ⟨w,hw,h⟩ := extract ht u hv.cauchySeq
    rwa [tendsto_nhds_unique hv hw]

/-- ana.measure.lp.proof (a), the norm laws and closure on almost-everywhere classes. -/
theorem normLaws (ht : p ≠ ∞) (f g : L) (c : ℂ) :
    MemLp (⇑f + ⇑g) p μ ∧ MemLp (c • ⇑f) p μ ∧
    (‖f‖ = 0 ↔ ⇑f =ᵐ[μ] 0) ∧ ‖c • f‖ = ‖c‖ * ‖f‖ ∧ ‖f+g‖ ≤ ‖f‖ + ‖g‖ := by
  refine ⟨(Lp.memLp f).add (Lp.memLp g),(Lp.memLp f).const_smul c,?_,
    norm_smul _ _,triangle ht f g⟩
  rw [Lp.norm_def,ENNReal.toReal_eq_zero_iff,or_iff_left (Lp.memLp f).eLpNorm_lt_top.ne,
    eLpNorm_eq_zero_iff (nz p)]
