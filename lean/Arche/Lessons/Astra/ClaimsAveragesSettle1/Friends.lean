import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def Tail (P : Measure Ω) (X : Ω → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → P.real {ω | k ≤ X ω} = 1 / k

def cap (b n : ℕ) : ℝ := ↑(min n b : ℕ)

lemma mc (b : ℕ) : Measurable (cap b) := measurable_of_countable _
lemma lp {X : Ω → ℕ} (h : Measurable X) (b : ℕ) : MemLp (cap b ∘ X) 2 P :=
  memLp_of_bounded (a := 0) (b := b)
    (.of_forall fun _ω => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (min_le_right ..)⟩)
    ((mc b).comp h).aestronglyMeasurable _

lemma mean {X : Ω → ℕ} (h : Measurable X) (t : Tail P X) (b : ℕ) :
    ∫ ω, cap b (X ω) ∂P = harmonic b := by
  induction b with
  | zero => simp [cap]
  | succ b ih =>
    let s := {ω | b+1 ≤ X ω}
    have ms : MeasurableSet s := measurableSet_le measurable_const h
    have eq (ω) : cap (b+1) (X ω) = cap b (X ω) + s.indicator (1 : Ω → ℝ) ω := by
      by_cases e : b+1 ≤ X ω
      · rw [indicator_of_mem (show ω ∈ s from e), cap, cap,min_eq_right e,min_eq_right (show b ≤ X ω by omega)]; simp
      · rw [indicator_of_notMem (show ω ∉ s from e),cap,cap,min_eq_left (show X ω ≤ b+1 by omega),min_eq_left (show X ω ≤ b by omega),add_zero]
    simp_rw [eq]
    rw [integral_add (f := fun ω => cap b (X ω)) (g := s.indicator (1 : Ω → ℝ))
      ((lp h b).integrable (by norm_num)) ((integrable_const (1 : ℝ)).indicator ms), integral_indicator_one ms, ih,
      t _ (by omega), harmonic_succ]
    simp [one_div]

lemma harm : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  intro n
  exact log_add_one_le_harmonic n

theorem friend {X : Ω → ℕ} (h : Measurable X) (t : Tail P X) :
    (∀ k : ℕ, 0 < k → P.real {ω | X ω = k} = 1 / ((k:ℝ)*(k+1))) ∧
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂P) = ∞ := by
  constructor
  · intro k hk
    have e : {ω | X ω = k} = {ω | k ≤ X ω} \ {ω | k+1 ≤ X ω} := by
      ext; simp; omega
    rw [e,measureReal_sdiff (fun ω hω => le_trans (Nat.le_succ _) hω)
      (measurableSet_le measurable_const h), t k hk, t _ (by omega)]
    push_cast
    field_simp
    ring
  · by_contra ne
    obtain ⟨b,hb⟩ := (harm.eventually_gt_atTop
      (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal).exists
    have e := ofReal_integral_eq_lintegral_ofReal ((lp (P := P) h b).integrable (by norm_num))
      (.of_forall (fun _ => Nat.cast_nonneg _))
    simp only [Function.comp_def,mean h t] at e
    have u : ENNReal.ofReal (harmonic b) ≤ ∫⁻ ω, (X ω : ℝ≥0∞) ∂P := by
      rw [e]
      exact lintegral_mono fun ω => by simp [cap]
    exact hb.not_ge ((ENNReal.ofReal_le_iff_le_toReal ne).mp u)

def avg (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := (∑ i ∈ Finset.range n, Y i ω) / n

def A (X : ℕ → Ω → ℕ) := avg (fun i ω => (X i ω : ℝ))

variable {X : ℕ → Ω → ℕ}

theorem friends_average (h : ∀ i, Measurable (X i)) (t : Tail P (X 0))
    (ind : iIndepFun X P) (id : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => A X n ω) atTop atTop := by
  have aux (b : ℕ) := strong_law_ae_real (fun i => cap b ∘ X i)
    ((lp (P := P) (h 0) b).integrable (by norm_num))
    (fun i j hij => (ind.indepFun hij).comp (mc b) (mc b)) (fun i => (id i).comp (mc b))
  simp only [Function.comp_def,mean (h 0) t] at aux
  filter_upwards [ae_all_iff.mpr aux] with ω hw
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨b,hb⟩ := (harm.eventually_gt_atTop r).exists
  filter_upwards [(hw b).eventually (lt_mem_nhds hb)] with n hn
  exact le_trans (le_of_lt hn) (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (min_le_left (X i ω) b)) (Nat.cast_nonneg _))

lemma bc {α : Type*} [MeasurableSpace α] {Y : ℕ → Ω → α}
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (s : ℕ → Set α) (ms : ∀ i, MeasurableSet (s i))
    (div : ∑' i, P (Y i ⁻¹' s i) = ∞) : ∀ᵐ ω ∂P, ∃ᶠ i in atTop, Y i ω ∈ s i := by
  have m (i) : MeasurableSet (Y i ⁻¹' s i) := hm i (ms i)
  have ind : iIndepSet (fun i => Y i ⁻¹' s i) P := by
    apply (iIndepSet_iff_meas_biInter m).mpr
    intro I
    exact hi.measure_inter_preimage_eq_mul I (sets := s) (fun i _ => ms i)
  have e := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup m)).mpr
    (measure_limsup_eq_one m ind div)
  filter_upwards [e] with ω hw using mem_limsup_iff_frequently_mem.mp hw

omit [MeasurableSpace Ω] in
lemma increments {Y : ℕ → Ω → ℝ} {ω : Ω} {l : ℝ}
    (h : Tendsto (fun n => avg Y n ω) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => Y n ω / (n+1:ℝ)) atTop (𝓝 0) := by
  have e := (h.comp (tendsto_add_atTop_nat 1)).sub
    (h.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1))))
  rw [sub_zero,mul_one,sub_self] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,avg,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

omit [IsProbabilityMeasure P] in
lemma tail_infinite {Y : Ω → ℝ} (hm : Measurable Y)
    (h : (∫⁻ ω, ENNReal.ofReal |Y ω| ∂P) = ∞) :
    ∑' n : ℕ, P {ω | (n:ℝ) ≤ |Y ω|} = ∞ := by
  let s := fun n : ℕ => {ω | (n:ℝ) ≤ |Y ω|}
  have ms (n) : MeasurableSet (s n) := measurableSet_le measurable_const hm.abs
  let f := fun n => (s n).indicator (fun _ => (1:ℝ≥0∞))
  have le (ω) : ENNReal.ofReal |Y ω| ≤ ∑' n, f n ω := by
    let m := ⌊|Y ω|⌋₊
    apply le_trans _ (sum_le_tsum (Finset.range (m+1)) (f := fun n => f n ω))
    have e (i) (hi : i ∈ Finset.range (m+1)) : f i ω = 1 := by
      have hm' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact indicator_of_mem ((Nat.le_floor_iff (abs_nonneg _)).mp hm' : ω ∈ s i) _
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul,mul_one]
    exact_mod_cast ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one |Y ω|).le
  have k := lintegral_mono (μ := P) le
  rw [h, lintegral_tsum (fun i => (measurable_const.indicator (ms i)).aemeasurable)] at k
  simpa [f,s,lintegral_indicator,ms] using (top_unique k)

theorem infinite_mean {Y : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (Y i))
    (hi : iIndepFun Y P) (id : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h : (∫⁻ ω, ENNReal.ofReal |Y 0 ω| ∂P) = ∞) :
    ∀ᵐ ω ∂P, ¬ ∃ l, Tendsto (fun n => avg Y n ω) atTop (𝓝 l) := by
  let s := fun i : ℕ => {y : ℝ | (i:ℝ) ≤ |y|}
  have ms (i) : MeasurableSet (s i) := measurableSet_le measurable_const measurable_id.abs
  have d : ∑' i, P (Y i ⁻¹' s i) = ∞ := by
    rw [tsum_congr (fun i => (id i).measure_preimage_eq (ms i))]
    exact tail_infinite (hm 0) h
  filter_upwards [bc hm hi s ms d] with ω hw
  rintro ⟨l,hl⟩
  obtain ⟨i,hx,h1,h2⟩ := (hw.and_eventually ((eventually_ge_atTop 1).and
    ((increments hl).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))))).exists
  change (i:ℝ) ≤ |Y i ω| at hx
  rw [abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+1),div_lt_iff₀ (by positivity)] at h2
  linarith [show (1:ℝ) ≤ i by exact_mod_cast h1]
#check summable_condensed_iff_of_eventually_nonneg
#check Summable.of_nonneg_of_le
#check Summable.of_nonneg_of_le_eventually
#check Summable.of_eventuallyLE
#check summable_nat_add_iff
#check Frequently.comp_tendsto
#check frequently_atTop
#check Real.tendsto_log_div_atTop
#check tendsto_log_div_atTop
#check TendstoInMeasure
#check tendstoInMeasure_iff_measureReal_norm
#check tendstoInMeasure_iff_measureReal_dist
#check MeasureTheory.measureReal_biUnion_finset_le
#check measureReal_mono
#check memLp_finsetSum
#check integral_finsetSum
