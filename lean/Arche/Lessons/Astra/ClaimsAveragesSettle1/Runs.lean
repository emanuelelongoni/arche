import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Runs

variable {Ω : Type*}

/-- The tosses are numbered starting at zero. -/
def block (H : ℕ → Set Ω) (a l : ℕ) := ⋂ i ∈ Finset.Ico a (a+l), H i

def run (H : ℕ → Set Ω) (ω : Ω) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun l => ∃ a, a+l ≤ n ∧ ω ∈ block H a l) n

lemma occurs (H : ℕ → Set Ω) (ω : Ω) (n : ℕ) :
    ∃ a, a+run H ω n ≤ n ∧ ω ∈ block H a (run H ω n) := by
  classical
  unfold run
  exact Nat.findGreatest_spec (P := fun l => ∃ a, a+l ≤ n ∧ ω ∈ block H a l)
    (Nat.zero_le _) ⟨0,by simp,by simp [block]⟩

lemma lower {H : ℕ → Set Ω} {ω : Ω} {a n l : ℕ} (h : a+l ≤ n)
    (hω : ω ∈ block H a l) : l ≤ run H ω n := by
  classical
  unfold run
  exact Nat.le_findGreatest (by omega) ⟨a,h,hω⟩

lemma increasing (H : ℕ → Set Ω) (ω : Ω) : Monotone (run H ω) := by
  intro m n h
  obtain ⟨a,ha,hw⟩ := occurs H ω m
  exact lower (ha.trans h) hw

def miss (H : ℕ → Set Ω) (l : ℕ) : ℕ → Set Ω
  | 0 => univ
  | n+1 => miss H l n ∩ (block H (n*l) l)ᶜ

lemma found {H : ℕ → Set Ω} {ω : Ω} {l n : ℕ} (h : ω ∉ miss H l n) :
    l ≤ run H ω (n*l) := by
  induction n with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [Nat.succ_mul]
    by_cases e : ω ∈ miss H l n
    · exact lower le_rfl (by_contra fun ne => h ⟨e,ne⟩ : ω ∈ block H (n*l) l)
    exact (ih e).trans (increasing H ω (by omega))

private lemma meas_block [MeasurableSpace Ω] {H : ℕ → Set Ω} {a l : ℕ}
    (h : ∀ i ∈ Finset.Ico a (a+l), MeasurableSet (H i)) : MeasurableSet (block H a l) :=
  Finset.measurableSet_biInter _ h

private lemma meas_miss [MeasurableSpace Ω] {H : ℕ → Set Ω} {n l : ℕ}
    (h : ∀ i < n*l, MeasurableSet (H i)) : MeasurableSet (miss H l n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    rw [Nat.succ_mul] at h
    exact (ih (fun i hi => h i (by omega))).inter
      (meas_block (fun i hi => h i (Finset.mem_Ico.mp hi).2)).compl

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Set Ω}

omit [IsProbabilityMeasure P] in
lemma prob_block (ind : iIndepSet H P) (fair : ∀ i, P.real (H i) = 1/2) (a l : ℕ) :
    P.real (block H a l) = (1/2:ℝ)^l := by
  rw [measureReal_def,block,ind.meas_biInter,ENNReal.toReal_prod]
  simp [← measureReal_def,fair]

lemma prob_miss (ind : iIndepSet H P) (meas : ∀ i, MeasurableSet (H i))
    (fair : ∀ i, P.real (H i) = 1/2) (l n : ℕ) :
    P.real (miss H l n) = (1-(1/2:ℝ)^l)^n := by
  induction n with
  | zero => simp [miss]
  | succ n ih =>
    have indep := ind.indep_generateFrom_of_disjoint meas (Iio (n*l)) (Ici (n*l))
      (disjoint_left.mpr fun _ a b => (show _ < n*l from a).not_ge b)
    have eq := (indep.indepSet_of_measurableSet (s := miss H l n) (t := (block H (n*l) l)ᶜ)
      (by
        apply @meas_miss Ω (MeasurableSpace.generateFrom {t | ∃ i ∈ Iio (n*l), H i = t}) H n l
        exact fun i hi => MeasurableSpace.measurableSet_generateFrom ⟨i,hi,rfl⟩)
      (by
        apply @MeasurableSet.compl
        apply @meas_block Ω (MeasurableSpace.generateFrom {t | ∃ i ∈ Ici (n*l), H i = t}) H (n*l) l
        exact fun i hi => MeasurableSpace.measurableSet_generateFrom
          ⟨i,(Finset.mem_Ico.mp hi).1,rfl⟩)).measure_inter_eq_mul
    rw [miss, measureReal_def,eq,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
      ih,probReal_compl_eq_one_sub (meas_block (fun i _ => meas i)),prob_block ind fair,pow_succ]

private lemma bc (E : ℕ → Set Ω) (f : ℕ → ℝ) (hf : Summable f)
    (h : ∀ i, P.real (E i) ≤ f i) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top hf.tsum_ofReal_ne_top (tsum_le_tsum fun i => ?_)
  simpa [measureReal_def] using ENNReal.ofReal_le_ofReal (h i)

def horizon (k m : ℕ) := 2^((k+1)*m)

lemma upper (ind : iIndepSet H P) (fair : ∀ i, P.real (H i) = 1/2) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, run H ω (horizon k m) ≤ (k+2)*m := by
  let E := fun m => ⋃ i ∈ Finset.range (horizon k m), block H i ((k+2)*m)
  have h (m : ℕ) : P.real (E m) ≤ (1/2:ℝ)^m := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simp only [prob_block ind fair,Finset.sum_const,Finset.card_range,nsmul_eq_mul,horizon]
    push_cast
    rw [show (k+2)*m = (k+1)*m+m by ring,pow_add,one_div,inv_pow,inv_pow]
    exact le_of_eq (by field_simp)
  filter_upwards [bc E _ (summable_geometric_of_lt_one (by norm_num) (by norm_num)) h] with ω hω
  filter_upwards [hω] with m hm
  obtain ⟨a,ha,hw⟩ := occurs H ω (horizon k m)
  by_contra! big
  apply hm
  refine mem_iUnion₂.mpr ⟨a,Finset.mem_range.mpr (by omega),?_⟩
  apply mem_iInter₂.mpr
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  exact mem_iInter₂.mp hw i (Finset.mem_Ico.mpr ⟨hi'.1,by omega⟩)

lemma bottom (ind : iIndepSet H P) (meas : ∀ i, MeasurableSet (H i))
    (fair : ∀ i, P.real (H i) = 1/2) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, k*m ≤ run H ω (horizon k m) := by
  let E := fun m => miss H (k*m) (2^(k*m)*m)
  have h (m : ℕ) : P.real (E m) ≤ exp (-1)^m := by
    unfold E
    rw [prob_miss ind meas fair]
    have nn : 0 ≤ 1 - (1/2:ℝ)^(k*m) :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have le : 1 - (1/2:ℝ)^(k*m) ≤ exp (-((1/2:ℝ)^(k*m))) := by
      linarith [add_one_le_exp (-((1/2:ℝ)^(k*m)))]
    refine (pow_le_pow_left₀ nn le _).trans_eq ?_
    rw [← exp_natCast_mul, ← exp_natCast_mul]
    push_cast
    congr 1
    rw [one_div,inv_pow]
    field_simp
  have fit : ∀ᶠ m : ℕ in atTop, (2^(k*m)*m)*(k*m) ≤ horizon k m := by
    have t := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).const_mul
      (k:ℝ)
    rw [mul_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with m hm
    change (k:ℝ)*(m^2/(2:ℝ)^m) < 1 at hm
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hm
    have small : k*m^2 ≤ 2^m := by exact_mod_cast hm.le
    unfold horizon
    rw [Nat.add_mul,one_mul,pow_add,show 2^(k*m)*m*(k*m) = 2^(k*m)*(k*m^2) by ring]
    exact Nat.mul_le_mul_left _ small
  have sm := summable_geometric_of_lt_one (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [bc E _ sm h] with ω hw
  filter_upwards [hw,fit] with m hm hfit
  exact (found hm).trans (increasing H ω hfit)

private lemma log_horizon (k m : ℕ) :
    logb 2 (horizon k m : ℝ) = (k+1:ℝ)*m := by
  unfold horizon
  push_cast
  rw [logb_pow, logb_self_eq_one (by norm_num)]
  push_cast
  ring

private lemma squeeze (D R k m ε : ℝ) (he : 0 < ε) (hk : 3/ε < k)
    (hm : k+2 ≤ m) (d₁ : (k+1)*m ≤ D) (d₂ : D ≤ (k+1)*(m+1))
    (r₁ : k*m ≤ R) (r₂ : R ≤ (k+2)*(m+1)) :
    dist (R/D) 1 < ε := by
  have kp := (show (0:ℝ) < 3/ε by positivity).trans hk
  have mp : 0 < m := by linarith
  have dp : 0 < D := lt_of_lt_of_le (by positivity) d₁
  have e : 3*m < ε*D := by
    calc
      _ < k*ε*m := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hk) mp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left d₁ he.le,mul_pos he mp]
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ dp]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ dp]
    linarith

/-- Almost sure asymptotic length of the longest contiguous run of heads. -/
theorem certificate (ind : iIndepSet H P) (meas : ∀ i, MeasurableSet (H i))
    (fair : ∀ i, P.real (H i) = 1/2) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (run H ω n : ℝ) / logb 2 n) atTop (𝓝 1) := by
  have all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ m in atTop,
      k*m ≤ run H ω (horizon k m) ∧ run H ω (horizon k m) ≤ (k+2)*m := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [bottom ind meas fair k,upper ind fair k] with ω l h using l.and h
  filter_upwards [all] with ω h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (3/ε)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h k)
  let b : ℕ := 2^(k+1)
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by norm_num)
  filter_upwards [eventually_ge_atTop (b^(M+k+2))] with n hn
  let m := Nat.log b n
  have large : M+k+2 ≤ m := Nat.le_log_of_pow_le hb hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have low : horizon k m ≤ n := by
    rw [horizon,pow_mul]
    exact Nat.pow_log_le_self b hn'.ne'
  have high : n ≤ horizon k (m+1) := by
    rw [horizon,pow_mul]
    exact (Nat.lt_pow_succ_log_self hb n).le
  have lo := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show 0 < (horizon k m:ℝ) by unfold horizon; positivity)
    (show (horizon k m:ℝ) ≤ n by exact_mod_cast low)
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ horizon k (m+1) by exact_mod_cast high)
  rw [log_horizon] at lo hi
  push_cast at hi
  have l := (hM m (by omega)).1.trans (increasing H ω low)
  have u := (increasing H ω high).trans (hM (m+1) (by omega)).2
  exact squeeze _ _ _ _ _ he hk (by exact_mod_cast (show k+2 ≤ m by omega))
    lo hi (by exact_mod_cast l) (by exact_mod_cast u)

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Runs
