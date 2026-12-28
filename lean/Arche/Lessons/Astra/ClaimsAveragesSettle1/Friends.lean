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
def target (n : ℕ) := ⌊100*((n:ℝ)+1)*log (n+1)⌋₊ + 1

lemma divergence : ¬ Summable (fun n => 1 / (target n : ℝ)) := by
  intro h
  have mono : Monotone target := by
    intro m n hmn
    have e : (m:ℝ)+1 ≤ n+1 := by gcongr
    have p : 0 ≤ log ((m:ℝ)+1) := log_nonneg (by simp)
    unfold target
    gcongr
  have d := (summable_condensed_iff_of_nonneg (f := fun n => 1 / (target n : ℝ))
    (fun n => by positivity) (fun m n _ hmn => by
      have hp : 0 < (target m : ℝ) := by unfold target; positivity
      exact one_div_le_one_div_of_le hp (Nat.cast_le.mpr (mono hmn)))).mpr h
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine (d.mul_left 201).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h2 : log ((2:ℝ)^n+1) ≤ n+1 := by
    calc
      _ ≤ log (2^(n+1)) := log_le_log (by positivity) (by rw [pow_succ];linarith)
      _ ≤ _ := by
        rw [log_pow]; push_cast
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have b : (target (2^n) : ℝ) ≤ 201*2^n*(n+1) := by
    unfold target
    rw [Nat.cast_add,Nat.cast_one]
    apply le_trans (add_le_add_left (Nat.floor_le (mul_nonneg (by positivity)
      (log_nonneg (by simp)))) _)
    push_cast
    nlinarith [mul_le_mul (show 100*((2:ℝ)^n+1) ≤ 200*2^n by linarith) h2
      (log_nonneg (by linarith)) (by positivity),show 0 ≤ (2:ℝ)^n*n by positivity]
  have hp : (0:ℝ) < target (2^n) := by unfold target; positivity
  push_cast
  field_simp
  linarith

lemma spikes (h : ∀ i, Measurable (X i)) (t : ∀ i, Tail P (X i))
    (hi : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, 100 * log n < A X n ω := by
  let s := fun n => Ici (target n)
  have d : ∑' i, P (X i ⁻¹' s i) = ∞ := by
    by_contra ne
    apply divergence
    exact (ENNReal.summable_toReal ne).congr fun i => t i _ (by unfold target;omega)
  filter_upwards [bc h hi s (fun i => measurableSet_Ici) d] with ω hw
  refine frequently_atTop.mpr fun m => ?_
  obtain ⟨n,hn,e⟩ := frequently_atTop.mp hw m
  refine ⟨n+1,by omega,?_⟩
  have k : 100*((n:ℝ)+1)*log (n+1) < X n ω := by
    apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
    simpa only [target,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (show target n ≤ X n ω from e)
  unfold A avg
  rw [lt_div_iff₀ (by positivity),Finset.sum_range_succ]
  push_cast
  linarith [show 0 ≤ ∑ i ∈ Finset.range n, (X i ω : ℝ) by positivity]

lemma second {Y : Ω → ℕ} (h : Measurable Y) (t : Tail P Y) (b : ℕ) :
    (∫ ω, cap b (Y ω)^2 ∂P) ≤ 2*b := by
  induction b with
  | zero => simp [cap]
  | succ b ih =>
    let s := {ω | b+1 ≤ Y ω}
    have ms : MeasurableSet s := measurableSet_le measurable_const h
    let c : ℝ := 2*b+1
    have eq (ω) : cap (b+1) (Y ω)^2 = cap b (Y ω)^2 + c * s.indicator (1 : Ω → ℝ) ω := by
      by_cases e : b+1 ≤ Y ω
      · rw [indicator_of_mem (show ω ∈ s from e),cap,cap,min_eq_right e,
          min_eq_right (show b ≤ Y ω by omega)]
        simp [c];ring
      · rw [indicator_of_notMem (show ω ∉ s from e),cap,cap,min_eq_left (show Y ω ≤ b+1 by omega),
          min_eq_left (show Y ω ≤ b by omega),mul_zero,add_zero]
    simp_rw [eq]
    rw [integral_add (f := fun ω => cap b (Y ω)^2) (g := fun ω => c * s.indicator 1 ω)
      (lp h b).integrable_sq (((integrable_const (1:ℝ)).indicator ms).const_mul c),
      integral_const_mul, integral_indicator_one ms, t _ (by omega)]
    push_cast
    have k : c*(1/((b:ℝ)+1)) ≤ 2 := by unfold c;field_simp;linarith
    linarith

lemma cut_bound (h : ∀ i, Measurable (X i)) (t : ∀ i, Tail P (X i))
    (hi : iIndepFun X P) (n b : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |(∑ i ∈ Finset.range n, (X i ω : ℝ)) - n*(harmonic b:ℝ)|} ≤
      n*(1/((b:ℝ)+1)) + n*(2*b)/c^2 := by
  let T := fun i => cap b ∘ X i
  let Z := ∑ i ∈ Finset.range n, T i
  have l (i) : MemLp (T i) 2 P := lp (h i) b
  have lz : MemLp Z 2 P := by
    simp only [Z]
    exact memLp_finsetSum' _ (fun i _ => l i)
  have m : (∫ ω, Z ω ∂P) = n*(harmonic b:ℝ) := by
    simp only [Z, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (l i).integrable (by norm_num))]
    simp [T,mean (h _) (t _)]
  have v : variance Z P ≤ n*(2*b:ℝ) := by
    rw [show Z = _ from rfl, IndepFun.variance_sum (fun i _ => l i)
      (fun _ _ _ _ e => (hi.indepFun e).comp (mc b) (mc b))]
    refine (Finset.sum_le_sum (g := fun _ => (2:ℝ)*b) fun i _ =>
      (variance_le_expectation_sq (l i).aestronglyMeasurable).trans (second (h i) (t i) b)).trans ?_
    simp
  have ch := meas_ge_le_variance_div_sq lz hc
  rw [m] at ch
  have err : P.real {ω | c ≤ |Z ω - n*(harmonic b:ℝ)|} ≤ n*(2*b)/c^2 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (ch.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right v (sq_nonneg c))))).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  let bad := fun i => {ω | b+1 ≤ X i ω}
  have bd : P.real (⋃ i ∈ Finset.range n, bad i) ≤ n*(1/((b:ℝ)+1)) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    have e (i) := t i (b+1) (by omega)
    simp only [bad,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,le_refl]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add bd err))
  intro ω hw
  by_cases he : ω ∈ ⋃ i ∈ Finset.range n, bad i
  · exact Or.inl he
  right
  have e : Z ω = ∑ i ∈ Finset.range n, (X i ω : ℝ) := by
    unfold Z
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi'
    have k : ¬ b+1 ≤ X i ω := fun w => he (mem_iUnion₂.mpr ⟨i,hi',w⟩)
    simp only [T,Function.comp_apply,cap,min_eq_left (show X i ω ≤ b by omega)]
  simpa only [mem_ofPred_eq,e] using hw

lemma harmonic_ratio :
    Tendsto (fun n : ℕ => (harmonic ⌊(n:ℝ)*log n⌋₊ : ℝ) / log n) atTop (𝓝 1) := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have q := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp l
  have u := (tendsto_inv_atTop_zero.comp l).add (tendsto_const_nhds (x := (1:ℝ)) |>.add q)
  rw [add_zero,zero_add] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [l.eventually_ge_atTop 1,eventually_gt_atTop 0] with n hn hn0
    change 1 ≤ log n at hn
    rw [le_div_iff₀ (by linarith : 0 < log n),one_mul]
    exact (log_le_log (by positivity : 0 < (n:ℝ))
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hn)).trans
        (log_le_harmonic_floor _ (by positivity))
  · filter_upwards [l.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hn hn'
    change 1 ≤ log n at hn
    have np : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hp : 0 < log n := by linarith
    apply le_trans (div_le_div_of_nonneg_right
      (harmonic_floor_le_one_add_log _ (one_le_mul_of_one_le_of_one_le np hn)) hp.le)
    change (1+log ((n:ℝ)*log n))/log n ≤ (log n)⁻¹ + (1+log (log n)/log n)
    rw [Real.log_mul (by linarith) hp.ne']
    field_simp
    linarith

theorem friends_log (h : ∀ i, Measurable (X i)) (t : ∀ i, Tail P (X i))
    (hi : iIndepFun X P) :
    TendstoInMeasure P (fun n ω => A X n ω / log n) atTop (fun _ => (1:ℝ)) ∧
    (∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, 100 * log n < A X n ω) := by
  refine ⟨tendstoInMeasure_iff_measureReal_norm.mpr fun ε he => ?_,spikes h t hi⟩
  let δ := ε/2
  have hd : 0 < δ := by unfold δ; positivity
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have u := (tendsto_inv_atTop_zero.comp l).const_mul (1 + 2/δ^2)
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [l.eventually_gt_atTop 0,eventually_gt_atTop 0,
    harmonic_ratio.eventually (Metric.ball_mem_nhds _ hd)] with n hl hn e
  change 0 < log n at hl
  let b := ⌊(n:ℝ)*log n⌋₊
  have hb : (b:ℝ) ≤ n*log n := Nat.floor_le (by positivity)
  have hb' : (n:ℝ)*log n < b+1 := Nat.lt_floor_add_one _
  have ee : |(harmonic b:ℝ)/log n - 1| < δ := by
    rwa [← Real.dist_eq]
  apply le_trans _ (show (n:ℝ)*(1/((b:ℝ)+1)) + n*(2*b)/(δ*(n*log n))^2 ≤
      (1+2/δ^2)*(log n)⁻¹ from ?_)
  · apply le_trans _ (cut_bound h t hi n b (by positivity : 0 < δ*(n*log n)))
    refine measureReal_mono ?_
    intro ω hw
    change ε ≤ ‖A X n ω / log n - 1‖ at hw
    rw [Real.norm_eq_abs] at hw
    have a := abs_sub_le (A X n ω / log n) ((harmonic b:ℝ)/log n) 1
    have k : δ ≤ |A X n ω / log n - (harmonic b:ℝ)/log n| := by unfold δ at *; linarith
    unfold A avg at k
    rw [div_div,show (harmonic b:ℝ)/log n = n*(harmonic b:ℝ)/(n*log n) by
      field_simp,← sub_div,abs_div,abs_of_pos (by positivity : 0 < n*log n),
      le_div_iff₀ (by positivity)] at k
    exact k
  · rw [add_mul,one_mul]
    apply add_le_add
    · field_simp;linarith
    · field_simp;linarith

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
