import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Revenue equivalence: in an auction where honesty is an equilibrium, who gets the object
decides what is paid, up to one constant for each bidder. -/

namespace Arche.Lessons.Cooperation.Revenue
open MeasureTheory ProbabilityTheory Set Filter Topology

section Slope
variable {a b : ℝ} {Q U : ℝ → ℝ}

/-- Step 2 for functions on the line: a function whose increments lie between the values of a
nondecreasing `Q` with `0 ≤ Q ≤ 1` is the integral of `Q`. -/
lemma integral_of_slope {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) (mono : MonotoneOn Q (Icc a b))
    (Q0 : ∀ s ∈ Icc a b, 0 ≤ Q s) (Q1 : ∀ s ∈ Icc a b, Q s ≤ 1)
    (slope : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r →
      (r - s) * Q s ≤ U r - U s ∧ U r - U s ≤ (r - s) * Q r) :
    U t = U a + ∫ s in a..t, Q s := by
  -- the difference is at most `(t - a) / m` for each `m`
  have bound : ∀ m : ℕ, |U t - U a - ∫ s in a..t, Q s| ≤ (t - a) / ((m : ℝ) + 1) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set h := (t - a) / ((m : ℝ) + 1) with hh
    have h0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hat) hm.le
    have hmul : ((m : ℝ) + 1) * h = t - a := by rw [hh]; field_simp
    let p : ℕ → ℝ := fun k => a + k * h
    have p0 : p 0 = a := by simp [p]
    have pm : p (m + 1) = t := by simp only [p]; push_cast; rw [hmul]; ring
    have step : ∀ k, p (k + 1) - p k = h := fun k => by simp only [p]; push_cast; ring
    have le : ∀ k, p k ≤ p (k + 1) := fun k => by linarith [step k]
    have mem : ∀ k ≤ m + 1, p k ∈ Icc a b := fun k hk => by
      have : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
      have h1 : (k : ℝ) * h ≤ t - a := hmul ▸ mul_le_mul_of_nonneg_right this h0
      have h2 : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg h0
      constructor <;> simp only [p] <;> linarith
    have int : ∀ k < m + 1, IntervalIntegrable Q volume (p k) (p (k + 1)) := fun k hk => by
      apply MonotoneOn.intervalIntegrable
      rw [uIcc_of_le (le k)]
      exact mono.mono (Icc_subset_Icc (mem k hk.le).1 (mem (k + 1) hk).2)
    -- on each part the integral lies between the same two numbers as the increment of `U`
    have low : ∀ k < m + 1, h * Q (p k) ≤ ∫ s in p k..p (k + 1), Q s := fun k hk => by
      have := intervalIntegral.integral_mono_on (le k) (by simp) (int k hk)
        (f := fun _ => Q (p k)) (g := Q) fun s hs => mono (mem k hk.le)
          ⟨(mem k hk.le).1.trans hs.1, hs.2.trans (mem (k + 1) hk).2⟩ hs.1
      rwa [intervalIntegral.integral_const, step, smul_eq_mul] at this
    have high : ∀ k < m + 1, ∫ s in p k..p (k + 1), Q s ≤ h * Q (p (k + 1)) := fun k hk => by
      have := intervalIntegral.integral_mono_on (le k) (int k hk) (by simp)
        (f := Q) (g := fun _ => Q (p (k + 1))) fun s hs => mono
          ⟨(mem k hk.le).1.trans hs.1, hs.2.trans (mem (k + 1) hk).2⟩ (mem (k + 1) hk) hs.2
      rwa [intervalIntegral.integral_const, step, smul_eq_mul] at this
    -- add over the parts
    have total : ∑ k ∈ Finset.range (m + 1), ∫ s in p k..p (k + 1), Q s = ∫ s in a..t, Q s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals int, p0, pm]
    have tele : ∑ k ∈ Finset.range (m + 1), (U (p (k + 1)) - U (p k)) = U t - U a := by
      rw [Finset.sum_range_sub fun k => U (p k), p0, pm]
    have teleQ : ∑ k ∈ Finset.range (m + 1), (Q (p (k + 1)) - Q (p k)) = Q t - Q a := by
      rw [Finset.sum_range_sub fun k => Q (p k), p0, pm]
    have hab : a ≤ b := hat.trans htb
    calc |U t - U a - ∫ s in a..t, Q s|
        = |∑ k ∈ Finset.range (m + 1),
            ((U (p (k + 1)) - U (p k)) - ∫ s in p k..p (k + 1), Q s)| := by
          rw [Finset.sum_sub_distrib, tele, total]
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            |(U (p (k + 1)) - U (p k)) - ∫ s in p k..p (k + 1), Q s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), h * (Q (p (k + 1)) - Q (p k)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk := Finset.mem_range.mp hk
          obtain ⟨s1, s2⟩ := slope (p k) (mem k hk.le) (p (k + 1)) (mem (k + 1) hk) (le k)
          rw [step] at s1 s2
          have := low k hk
          have := high k hk
          rw [abs_le]
          constructor <;> linarith
      _ = h * (Q t - Q a) := by rw [← Finset.mul_sum, teleQ]
      _ ≤ h := by
          have := Q1 t ⟨hat, htb⟩
          have := Q0 a ⟨le_rfl, hab⟩
          exact mul_le_of_le_one_right h0 (by linarith)
  have lim : Tendsto (fun m : ℕ => (t - a) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - a)
    simpa [div_eq_mul_inv] using this
  have := abs_nonpos_iff.mp (ge_of_tendsto' lim bound)
  linarith

end Slope

variable {a b : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}

/-- A direct mechanism on the reports in `[a,b]^n`: bidder `i` gets the object with probability
`q i t` and pays `p i t`. -/
structure Mechanism (a b : ℝ) (ι : Type*) where
  q : ι → (ι → Icc a b) → ℝ
  p : ι → (ι → Icc a b) → ℝ
  measurable_q : ∀ i, Measurable (q i)
  measurable_p : ∀ i, Measurable (p i)
  q_nonneg : ∀ i t, 0 ≤ q i t
  q_le_one : ∀ i t, q i t ≤ 1
  p_bounded : ∀ i, ∃ C, ∀ t, |p i t| ≤ C

/-- The expectation of `f` if bidder `i` reports `s` and the others report their true numbers. -/
noncomputable def interim (ℙ : Measure Ω) (T : ι → Ω → Icc a b) (f : (ι → Icc a b) → ℝ) (i : ι)
    (s : Icc a b) : ℝ := ∫ ω, f (Function.update (fun j => T j ω) i s) ∂ℙ

namespace Mechanism
variable (m : Mechanism a b ι) (ℙ) (T : ι → Ω → Icc a b)

/-- The expected chance `Q_i(s)`. -/
noncomputable def Q (i : ι) (s : Icc a b) : ℝ := interim ℙ T (m.q i) i s

/-- The expected payment `M_i(s)`. -/
noncomputable def M (i : ι) (s : Icc a b) : ℝ := interim ℙ T (m.p i) i s

/-- The expected utility `U_i(s) = s Q_i(s) - M_i(s)` of an honest bidder. -/
noncomputable def U (i : ι) (s : Icc a b) : ℝ := s * m.Q ℙ T i s - m.M ℙ T i s

/-- Nobody expects to gain by a false report if the others are honest. -/
def Compatible : Prop := ∀ i (s t : Icc a b), t * m.Q ℙ T i s - m.M ℙ T i s ≤ m.U ℙ T i t

variable {m ℙ T}

omit [Fintype ι] in
/-- Step 1: two reports. -/
lemma two_reports (hc : m.Compatible ℙ T) (i : ι) (s t : Icc a b) :
    ((t : ℝ) - s) * m.Q ℙ T i s ≤ m.U ℙ T i t - m.U ℙ T i s ∧
      m.U ℙ T i t - m.U ℙ T i s ≤ ((t : ℝ) - s) * m.Q ℙ T i t := by
  have h1 := hc i s t
  have h2 := hc i t s
  unfold U at h1 h2 ⊢
  constructor <;> linarith

omit [Fintype ι] in
/-- Step 1: `Q_i` is nondecreasing. -/
lemma monotone_Q (hc : m.Compatible ℙ T) (i : ι) : Monotone (m.Q ℙ T i) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | h
  · exact le_rfl
  · obtain ⟨h1, h2⟩ := two_reports hc i s t
    exact le_of_mul_le_mul_left (h1.trans h2) (sub_pos.mpr h)

variable [IsProbabilityMeasure ℙ]

omit [Fintype ι] in
lemma Q_bounds (hT : ∀ i, Measurable (T i)) (i : ι) (s : Icc a b) :
    0 ≤ m.Q ℙ T i s ∧ m.Q ℙ T i s ≤ 1 := by
  have meas : Measurable fun ω => m.q i (Function.update (fun j => T j ω) i s) :=
    (m.measurable_q i).comp ((measurable_update_left).comp (Measurable.of_eval hT))
  refine ⟨integral_nonneg fun _ => m.q_nonneg _ _, ?_⟩
  have int : Integrable (fun ω => m.q i (Function.update (fun j => T j ω) i s)) ℙ :=
    Integrable.of_bound meas.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (m.q_nonneg _ _)]; exact m.q_le_one _ _)
  have := integral_mono int (integrable_const (1 : ℝ)) fun _ => m.q_le_one i _
  simpa [Q, interim] using this

omit [Fintype ι] in
/-- Step 2: the utility is an integral, and the formula for the expected payment. -/
lemma payment_formula (hab : a ≤ b) (hT : ∀ i, Measurable (T i)) (hc : m.Compatible ℙ T) (i : ι)
    (t : Icc a b) : m.M ℙ T i t = t * m.Q ℙ T i t - m.U ℙ T i ⟨a, le_rfl, hab⟩ -
      ∫ s in a..t, IccExtend hab (m.Q ℙ T i) s := by
  have key := integral_of_slope (a := a) (b := b) (Q := IccExtend hab (m.Q ℙ T i))
    (U := IccExtend hab (m.U ℙ T i)) t.2.1 t.2.2
    (((monotone_Q hc i).IccExtend (h := hab)).monotoneOn _)
    (fun s _ => (Q_bounds hT i _).1) (fun s _ => (Q_bounds hT i _).2)
    (fun s hs r hr _ => by
      rw [IccExtend_of_mem hab _ hs, IccExtend_of_mem hab _ hr, IccExtend_of_mem hab _ hs,
        IccExtend_of_mem hab _ hr]
      exact two_reports hc i ⟨s, hs⟩ ⟨r, hr⟩)
  rw [IccExtend_of_mem hab _ t.2, IccExtend_of_mem hab _ (left_mem_Icc.mpr hab)] at key
  have def' : m.U ℙ T i t = t * m.Q ℙ T i t - m.M ℙ T i t := rfl
  have key' : m.U ℙ T i t = _ := key
  linarith

end Mechanism

omit [Fintype ι] in
lemma measurable_replace {α : Type*} [MeasurableSpace α] (i : ι) :
    Measurable fun z : α × (ι → α) => Function.update z.2 i z.1 := by
  refine measurable_pi_iff.mpr fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · simpa using measurable_fst
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_snd

/-- If one coordinate of a point with a product law is replaced by an independent one with the
same law, the law is unchanged. -/
lemma replace {α : Type*} [MeasurableSpace α] (ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    Measure.map (fun z : α × (ι → α) => Function.update z.2 i z.1) ((ν i).prod (Measure.pi ν)) =
      Measure.pi ν := by
  have meas := measurable_replace (α := α) i
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.map_apply meas (MeasurableSet.univ_pi hS)]
  have : (fun z : α × (ι → α) => Function.update z.2 i z.1) ⁻¹' (univ.pi S) =
      S i ×ˢ univ.pi (Function.update S i univ) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using h
      · simpa [hj] using h' j
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ν j (S j)) (Finset.mem_univ i),
    Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Step 3, Fubini's theorem: `E f(T_1, …, T_n) = E F_i(T_i)`, where `F_i(s)` is the expectation
of `f` if the `i`th number is replaced by `s`. -/
lemma expectation [IsProbabilityMeasure ℙ] {T : ι → Ω → Icc a b} (hT : ∀ i, Measurable (T i))
    (ind : iIndepFun T ℙ) {f : (ι → Icc a b) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (i : ι) :
    ∫ ω, f (fun j => T j ω) ∂ℙ = ∫ ω, interim ℙ T f i (T i ω) ∂ℙ := by
  have : ∀ i, IsProbabilityMeasure (Measure.map (T i) ℙ) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hT i).aemeasurable).mpr inferInstance
  have joint := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hT i).aemeasurable).mp ind
  have hTT : Measurable fun ω j => T j ω := Measurable.of_eval hT
  have meas := measurable_replace (α := Icc a b) i
  have inner : ∀ s, interim ℙ T f i s =
      ∫ x, f (Function.update x i s) ∂(Measure.pi fun i => Measure.map (T i) ℙ) := fun s => by
    rw [← joint]
    exact (integral_map hTT.aemeasurable (f := fun x => f (Function.update x i s))
      (hf.comp measurable_update_left).aestronglyMeasurable).symm
  have int : Integrable (fun z : Icc a b × (ι → Icc a b) => f (Function.update z.2 i z.1))
      ((Measure.map (T i) ℙ).prod (Measure.pi fun i => Measure.map (T i) ℙ)) :=
    Integrable.of_bound (hf.comp meas).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  have outer : StronglyMeasurable fun s =>
      ∫ x, f (Function.update x i s) ∂(Measure.pi fun i => Measure.map (T i) ℙ) :=
    StronglyMeasurable.integral_prod_right
      (f := fun (s : Icc a b) (x : ι → Icc a b) => f (Function.update x i s))
      (hf.comp meas).stronglyMeasurable
  calc ∫ ω, f (fun j => T j ω) ∂ℙ
      = ∫ x, f x ∂(Measure.pi fun i => Measure.map (T i) ℙ) := by
        rw [← joint, integral_map hTT.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ z, f (Function.update z.2 i z.1)
          ∂((Measure.map (T i) ℙ).prod (Measure.pi fun i => Measure.map (T i) ℙ)) := by
        conv_lhs => rw [← replace (fun i => Measure.map (T i) ℙ) i]
        rw [integral_map meas.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ s, ∫ x, f (Function.update x i s) ∂(Measure.pi fun i => Measure.map (T i) ℙ)
          ∂(Measure.map (T i) ℙ) := integral_prod _ int
    _ = ∫ ω, interim ℙ T f i (T i ω) ∂ℙ := by
        rw [integral_map (hT i).aemeasurable outer.aestronglyMeasurable]
        simp only [inner]

/-- comb.cooperation.revenue.proof: (a) the formula for the expected payment of a bidder, and
(b) two mechanisms with the same `q_i` and the same `U_i(a)` have the same expected payments and
the same expected revenue. -/
theorem revenue (hab : a < b) [IsProbabilityMeasure ℙ] (T : ι → Ω → Icc a b)
    (hT : ∀ i, Measurable (T i)) (ind : iIndepFun T ℙ) :
    (∀ m : Mechanism a b ι, m.Compatible ℙ T → ∀ i, Monotone (m.Q ℙ T i) ∧
      ∀ t : Icc a b, m.M ℙ T i t = t * m.Q ℙ T i t - m.U ℙ T i ⟨a, le_rfl, hab.le⟩ -
        ∫ s in a..t, IccExtend hab.le (m.Q ℙ T i) s) ∧
    (∀ m m' : Mechanism a b ι, m.Compatible ℙ T → m'.Compatible ℙ T → m.q = m'.q →
      (∀ i, m.U ℙ T i ⟨a, le_rfl, hab.le⟩ = m'.U ℙ T i ⟨a, le_rfl, hab.le⟩) →
      (∀ i, ∫ ω, m.p i (fun j => T j ω) ∂ℙ = ∫ ω, m'.p i (fun j => T j ω) ∂ℙ) ∧
      ∫ ω, ∑ i, m.p i (fun j => T j ω) ∂ℙ = ∫ ω, ∑ i, m'.p i (fun j => T j ω) ∂ℙ) := by
  refine ⟨fun m hc i => ⟨Mechanism.monotone_Q hc i, Mechanism.payment_formula hab.le hT hc i⟩, ?_⟩
  intro m m' hc hc' hq hU
  have sameQ : ∀ i, m.Q ℙ T i = m'.Q ℙ T i := fun i => by unfold Mechanism.Q; rw [hq]
  have sameM : ∀ i, m.M ℙ T i = m'.M ℙ T i := fun i => funext fun t => by
    rw [Mechanism.payment_formula hab.le hT hc, Mechanism.payment_formula hab.le hT hc', sameQ, hU]
  have same : ∀ i, ∫ ω, m.p i (fun j => T j ω) ∂ℙ = ∫ ω, m'.p i (fun j => T j ω) ∂ℙ := fun i => by
    obtain ⟨C, hC⟩ := m.p_bounded i
    obtain ⟨C', hC'⟩ := m'.p_bounded i
    rw [expectation hT ind (m.measurable_p i) hC i, expectation hT ind (m'.measurable_p i) hC' i]
    exact integral_congr_ae (ae_of_all _ fun ω => congrFun (sameM i) (T i ω))
  have int : ∀ (m : Mechanism a b ι) i, Integrable (fun ω => m.p i (fun j => T j ω)) ℙ :=
    fun m i => by
      obtain ⟨C, hC⟩ := m.p_bounded i
      exact Integrable.of_bound ((m.measurable_p i).comp
        (Measurable.of_eval hT)).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  refine ⟨same, ?_⟩
  rw [integral_finsetSum _ fun i _ => int m i, integral_finsetSum _ fun i _ => int m' i]
  exact Finset.sum_congr rfl fun i _ => same i

end Arche.Lessons.Cooperation.Revenue
