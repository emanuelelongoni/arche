import Mathlib
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Limits

def dirichlet := (range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ))

theorem dry (U : ℚ → Set ℝ) (ho : ∀ q, IsOpen (U q)) (hq : ∀ q, (q:ℝ) ∈ U q)
    (ε : ℝ≥0∞) (hs : ∑' q, volume (U q) ≤ ε) :
    IsClosed (⋃ q, U q)ᶜ ∧ volume (⋃ q, U q) ≤ ε ∧
      ∀ x ∈ (⋃ q, U q)ᶜ, dirichlet x = 0 ∧ ¬ ContinuousAt dirichlet x := by
  refine ⟨(isOpen_iUnion ho).isClosed_compl,(measure_iUnion_le U).trans hs,?_⟩
  intro x hx
  have hz : dirichlet x = 0 := by
    apply indicator_of_notMem
    rintro ⟨q,rfl⟩
    exact hx (mem_iUnion.mpr ⟨q,hq q⟩)
  refine ⟨hz,fun h => ?_⟩
  obtain ⟨δ,hd,he⟩ := Metric.continuousAt_iff.mp h 1 one_pos
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show x < x+δ by linarith)
  have b := he (x := (q:ℝ)) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]; linarith)
  rw [hz,dirichlet,indicator_of_mem (mem_range_self q)] at b
  norm_num at b

theorem powers :
    (∀ ε : ℝ, 0 < ε → ε < 1 → TendstoUniformlyOn (fun n : ℕ => fun x : ℝ => x^n)
      (fun _ => 0) atTop (Icc 0 (1-ε))) ∧
    ∀ N : Set ℝ, volume N = 0 → ∀ g : ℝ → ℝ, ¬ TendstoUniformlyOn
      (fun n : ℕ => fun x : ℝ => x^n) g atTop (Icc 0 1 \ N) := by
  constructor
  · intro ε l u
    refine Metric.tendstoUniformlyOn_iff.mpr fun δ hd => ?_
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr u.le) (sub_lt_self 1 l)
    filter_upwards [t.eventually (gt_mem_nhds hd)] with n hn
    rintro x ⟨a,b⟩
    rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg a _)]
    exact lt_of_le_of_lt (pow_le_pow_left₀ a b n) hn
  intro N hn g hg
  obtain ⟨n,h⟩ := (Metric.tendstoUniformlyOn_iff.mp hg (1/2) (by norm_num)).exists
  have op : IsOpen {x : ℝ | 1/2 < x^n} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ,hd,hs⟩ := Metric.isOpen_iff.mp op 1 (by simp; norm_num)
  have p : 0 < volume (Ioo (max 0 (1-δ)) 1) := by
    rw [Real.volume_Ioo,ENNReal.ofReal_pos]
    exact sub_pos.mpr (max_lt zero_lt_one (sub_lt_self _ hd))
  obtain ⟨x,⟨l,u⟩,out⟩ := Set.not_subset.mp (show ¬ Ioo (max 0 (1-δ)) 1 ⊆ N from
    fun sub => p.not_ge ((measure_mono sub).trans hn.le))
  obtain ⟨l,v⟩ := max_lt_iff.mp l
  have hit : x ∈ Icc (0:ℝ) 1 \ N := ⟨⟨l.le,u.le⟩,out⟩
  have eq := tendsto_nhds_unique (hg.tendsto_at hit) (tendsto_pow_atTop_nhds_zero_of_lt_one l.le u)
  have bad := h x hit
  rw [eq,dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg l.le _)] at bad
  exact bad.not_ge (show 1/2 < x^n from hs (by rw [Real.ball_eq_Ioo]; exact ⟨v,by linarith⟩)).le

theorem count {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : ℕ → Set X)
    (ha : ∀ i, MeasurableSet (A i)) (hs : ∑' i, μ (A i) ≠ ∞) :
    (∫⁻ x, Measure.count {i | x ∈ A i} ∂μ) = ∑' i, μ (A i) ∧
      ∀ᵐ x ∂μ, {i | x ∈ A i}.Finite := by
  classical
  let f (i : ℕ) := (A i).indicator (fun _ => (1:ℝ≥0∞))
  have eq (x : X) : Measure.count {i | x ∈ A i} = ∑' i, f i x := by
    rw [Measure.count_apply (Set.to_countable _).measurableSet,← ENNReal.tsum_set_one]
    rw [tsum_subtype {i | x ∈ A i} (fun _ => (1:ℝ≥0∞))]
    exact tsum_congr fun i => by simp [f,indicator]
  have hf (i) : Measurable (f i) := measurable_const.indicator (ha i)
  have sum : (∫⁻ x, ∑' i, f i x ∂μ) = ∑' i, μ (A i) := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable)]
    exact tsum_congr fun i => by simp [f,lintegral_indicator (ha i)]
  refine ⟨by simp_rw [eq]; exact sum,?_⟩
  filter_upwards [ae_lt_top (Measurable.tsum hf) (by rwa [sum])] with x hx
  exact Measure.count_apply_lt_top.mp (by rw [eq]; exact hx)

theorem tame (f : ℕ → ℝ → ℝ) (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Icc 0 1))) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
    ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), Tendsto (fun i => c i * f i x) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let A (n k : ℕ) := {x | (k:ℝ)+1 < |f n x|}
  have small (n : ℕ) : ∃ k, μ (A n k) < ENNReal.ofReal ((1/2:ℝ)^n) := by
    have m (k) : NullMeasurableSet (A n k) μ :=
      (hf n).abs.nullMeasurableSet_preimage (measurableSet_Ioi (a := (k:ℝ)+1))
    have d : Antitone (A n) := fun i j h x hx =>
      show (i:ℝ)+1 < |f n x| from lt_of_le_of_lt (by gcongr : (i:ℝ)+1 ≤ (j:ℝ)+1) hx
    have e : (⋂ k, A n k) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨k,hk⟩ := exists_nat_gt |f n x|
      have h : (k:ℝ)+1 < |f n x| := mem_iInter.mp hx k
      linarith
    have t := tendsto_measure_iInter_atTop m d ⟨0,measure_ne_top _ _⟩
    rw [e,measure_empty] at t
    exact (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity) :
      0 < ENNReal.ofReal ((1/2:ℝ)^n)))).exists
  choose k hk using small
  have sum : ∑' n, μ (A n (k n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum (g := fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) fun n => (hk n).le)
  refine ⟨fun n => (1/((n:ℝ)+1))/((k n:ℝ)+1),fun _ => by positivity,?_⟩
  filter_upwards [ae_eventually_notMem sum] with x hx
  apply squeeze_zero_norm' _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hx] with n hn
  have l : |f n x| ≤ (k n:ℝ)+1 := le_of_not_gt hn
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (1/((n:ℝ)+1))/((k n:ℝ)+1))).trans
    (div_mul_cancel₀ _ (by positivity : (k n:ℝ)+1 ≠ 0)).le

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Limits
