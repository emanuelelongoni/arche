import Arche.Lessons.Processes.MemoryIncrements
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake

/-!
`prob.processes.false-inspection.witness`: the gap between two neighbouring events around a fixed
time `t > 0` has the mean length `(2 - e^{-rt})/r`, which is more than the mean `1/r` of a waiting
time.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.FalseInspection
open Shared Poisson
noncomputable section

variable {r : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}

/-! ### The number of events in an interval -/

/-- The number of the events in `(a, b]`, from the property (a) of a Poisson process. -/
lemma increment {M : ℝ≥0 → Ω → ℕ} (h : Increments P r M) {a b : ℝ≥0} (hab : a < b) :
    P.map (fun ω => M b ω - M a ω) = poissonMeasure (r * (b - a)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have := (h 1 ![0, b] rfl (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)).2 0
    simpa using this
  · have := (h 2 ![0, a, b] rfl (by
      have := pos_iff_ne_zero.mpr ha
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [this.trans hab])).2 1
    simpa using this

/-- The probability that there is no event in `(a, b]`. -/
lemma no_event (hr : 0 < r) (w : Waiting P r T) {a b : ℝ≥0} (hab : a ≤ b) :
    P {ω | count (fun i => T i ω) b = count (fun i => T i ω) a} =
      ENNReal.ofReal (Real.exp (-(r * (b - a)))) := by
  have := w.indep.isProbabilityMeasure
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hN : IsPoisson P r fun t ω => count (fun i => T i ω) (t : ℝ≥0) :=
    ⟨T, w, .of_forall fun _ _ => rfl⟩
  have h := congrArg (fun μ : Measure ℕ => μ {0})
    (increment (increments_of_seq hr (MemoryIncrements.increments_seq hr) hN) hab)
  have m (t : ℝ) : Measurable fun ω => count (fun i => T i ω) t :=
    (measurable_count t).comp (measurable_pi_iff.mpr w.meas)
  simp only [poissonMeasure_singleton] at h
  have md : Measurable fun ω => count (fun i => T i ω) b - count (fun i => T i ω) a :=
    (m _).sub (m _)
  rw [Measure.map_apply md (measurableSet_singleton 0)] at h
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_mul,
    NNReal.coe_sub hab.le] at h
  rw [← h]
  refine measure_congr ?_
  filter_upwards [w.good hr] with ω g
  have := count_mono g a.coe_nonneg (NNReal.coe_le_coe.mpr hab.le)
  change count (fun i => T i ω) b = count (fun i => T i ω) a ↔
    count (fun i => T i ω) b - count (fun i => T i ω) a = 0
  omega

/-! ### The last event before and the first event after `t` -/

/-- The last event before or at `t`, or `0` if there is none. -/
def last (x : ℕ → ℝ) (t : ℝ) : ℝ := arrival x (count x t)

/-- The first event after `t`. -/
def next (x : ℕ → ℝ) (t : ℝ) : ℝ := arrival x (count x t + 1)

lemma last_isGreatest {x : ℕ → ℝ} (h : Good x) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest ({0} ∪ {s | s ≤ t ∧ ∃ n, 1 ≤ n ∧ s = arrival x n}) (last x t) := by
  constructor
  · rcases Nat.eq_zero_or_pos (count x t) with e | e
    · left; simp [last, e]
    · exact .inr ⟨arrival_count_le h ht, _, e, rfl⟩
  · rintro s (rfl | ⟨hs, n, -, rfl⟩)
    · simpa [last] using h.strictMono.monotone (Nat.zero_le (count x t))
    · exact h.strictMono.monotone ((le_count h ht n).mpr hs)

lemma next_isLeast {x : ℕ → ℝ} (h : Good x) {t : ℝ} (ht : 0 ≤ t) :
    IsLeast {s | t < s ∧ ∃ n, 1 ≤ n ∧ s = arrival x n} (next x t) := by
  refine ⟨⟨lt_arrival_count h ht, _, Nat.le_add_left 1 _, rfl⟩, ?_⟩
  rintro s ⟨hs, n, -, rfl⟩
  refine h.strictMono.monotone (Nat.succ_le_of_lt ?_)
  by_contra hn
  exact absurd ((le_count h ht n).mp (not_lt.mp hn)) (not_le.mpr hs)

lemma measurable_arrival_at : Measurable fun p : ℕ × (ℕ → ℝ) => arrival p.2 p.1 :=
  measurable_from_prod_countable_right fun n => measurable_arrival n

lemma measurable_last (t : ℝ) : Measurable fun x => last x t :=
  measurable_arrival_at.comp ((measurable_count t).prodMk measurable_id)

lemma measurable_next (t : ℝ) : Measurable fun x => next x t :=
  measurable_arrival_at.comp (((measurable_count t).add_const 1).prodMk measurable_id)

/-! ### The two means -/

/-- A nonnegative variable with a finite mean, computed in `[0, ∞]`. -/
lemma mean_of_lintegral {f : Ω → ℝ} (hf : Measurable f) (nn : ∀ᵐ ω ∂P, 0 ≤ f ω) {c : ℝ}
    (hc : 0 ≤ c) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal c) :
    Integrable f P ∧ ∫ ω, f ω ∂P = c := by
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal nn, h]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae nn hf.aestronglyMeasurable, h, ENNReal.toReal_ofReal hc]

/-- `∫₀^∞ e^{-ru} du = 1/r`. -/
lemma lintegral_exp (hr : 0 < r) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * u)) = ENNReal.ofReal (1 / r) := by
  have rp : -(r : ℝ) < 0 := neg_neg_iff_pos.mpr hr
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi rp 0)
    (.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi rp]
  congr 1; simp

/-- `S' - t > u` means that there is no event in `(t, t + u]`. So the mean of `S' - t` is `1/r`. -/
lemma mean_next (hr : 0 < r) (w : Waiting P r T) (t : ℝ≥0) :
    Integrable (fun ω => next (fun i => T i ω) t - t) P ∧
      ∫ ω, (next (fun i => T i ω) t - t) ∂P = 1 / r := by
  have rp : (0 : ℝ) < r := hr
  have m : Measurable fun ω => next (fun i => T i ω) t - t :=
    ((measurable_next t).comp (measurable_pi_iff.mpr w.meas)).sub_const _
  have nn : ∀ᵐ ω ∂P, 0 ≤ next (fun i => T i ω) t - t :=
    (w.good hr).mono fun ω g => sub_nonneg.mpr (lt_arrival_count g t.coe_nonneg).le
  refine mean_of_lintegral m nn (by positivity) ?_
  rw [lintegral_eq_lintegral_meas_lt P nn m.aemeasurable]
  have tail {u : ℝ} (hu : 0 < u) : P {ω | u < next (fun i => T i ω) t - t} =
      ENNReal.ofReal (Real.exp (-r * u)) := by
    lift u to ℝ≥0 using hu.le
    have := no_event hr w (le_self_add : t ≤ t + u)
    rw [show -(r : ℝ) * u = -(r * ((t + u : ℝ≥0) - t)) by rw [NNReal.coe_add]; ring, ← this]
    refine measure_congr ?_
    filter_upwards [w.good hr] with ω g
    rw [count_eq g (NNReal.coe_nonneg _), NNReal.coe_add, lt_sub_iff_add_lt', next]
    exact ⟨fun h => ⟨(arrival_count_le g t.coe_nonneg).trans (by linarith), h⟩, fun h => h.2⟩
  rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => tail hu, lintegral_exp hr]

/-- For `u ≤ t` the event `t - S ≥ u` means that there is no event in `(t - u, t]`, and for `u > t`
it is impossible. So the mean of `t - S` is `(1 - e^{-rt})/r`. -/
lemma mean_last (hr : 0 < r) (w : Waiting P r T) (t : ℝ≥0) :
    Integrable (fun ω => t - last (fun i => T i ω) t) P ∧
      ∫ ω, (t - last (fun i => T i ω) t) ∂P = (1 - Real.exp (-(r * t))) / r := by
  have rp : (0 : ℝ) < r := hr
  have m : Measurable fun ω => t - last (fun i => T i ω) t :=
    ((measurable_last t).comp (measurable_pi_iff.mpr w.meas)).const_sub _
  have nn : ∀ᵐ ω ∂P, 0 ≤ t - last (fun i => T i ω) t :=
    (w.good hr).mono fun ω g => sub_nonneg.mpr (arrival_count_le g t.coe_nonneg)
  have c : 0 ≤ (1 - Real.exp (-(r * t))) / r := div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) rp.le
  refine mean_of_lintegral m nn c ?_
  rw [lintegral_eq_lintegral_meas_le P nn m.aemeasurable]
  have tail {u : ℝ} (hu : 0 < u) : P {ω | u ≤ t - last (fun i => T i ω) t} =
      (Iic (t : ℝ)).indicator (fun u => ENNReal.ofReal (Real.exp (-r * u))) u := by
    lift u to ℝ≥0 using hu.le
    by_cases ut : (u : ℝ) ≤ t
    · rw [indicator_of_mem (show (u : ℝ) ∈ Iic (t : ℝ) from ut)]
      have cs : ((t - u : ℝ≥0) : ℝ) = t - u := NNReal.coe_sub (NNReal.coe_le_coe.mp ut)
      have := no_event hr w (tsub_le_self : t - u ≤ t)
      rw [cs, sub_sub_cancel, ← neg_mul] at this
      rw [← this]
      refine measure_congr ?_
      filter_upwards [w.good hr] with ω g
      refine Iff.trans ?_ eq_comm
      rw [count_eq g (sub_nonneg.mpr ut), last, le_sub_comm]
      exact ⟨fun h => ⟨h, (sub_lt_self _ hu).trans (lt_arrival_count g t.coe_nonneg)⟩, fun h => h.1⟩
    · rw [indicator_of_notMem (show (u : ℝ) ∉ Iic (t : ℝ) from ut)]
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [w.good hr] with ω g h
      have := (last_isGreatest g t.coe_nonneg).2 (.inl rfl)
      have h' : (u : ℝ) ≤ t - last (fun i => T i ω) t := h
      linarith
  rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => tail hu,
    setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ => (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le t.coe_nonneg]
  · congr 1
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.mpr rp.ne'),
      integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul, neg_mul]
    field_simp; ring
  · exact (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr rp) 0).mono_set Ioc_subset_Ioi_self

/-! ### The claim and the witness -/

/-- Let `T` be the waiting times of a Poisson process with the rate `r`. `S` is the last event before
or at `t`, or `0` if there is none, and `S'` is the first event after `t`. -/
structure Around (P : Measure Ω) (T : ℕ → Ω → ℝ) (t : ℝ≥0) (S S' : Ω → ℝ) : Prop where
  last : ∀ᵐ ω ∂P, IsGreatest
    ({0} ∪ {s : ℝ | s ≤ t ∧ ∃ n, 1 ≤ n ∧ s = arrival (fun i => T i ω) n}) (S ω)
  next : ∀ᵐ ω ∂P, IsLeast {s : ℝ | t < s ∧ ∃ n, 1 ≤ n ∧ s = arrival (fun i => T i ω) n} (S' ω)

/-- The claim `prob.processes.false-inspection`: the interval in which `t` lies has the mean length
`1/r`. -/
def Claim : Prop := ∀ (r t : ℝ≥0), 0 < r → 0 < t → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
  (T : ℕ → Ω → ℝ), Waiting P r T → ∀ S S' : Ω → ℝ, Around P T t S S' → ∫ ω, (S' ω - S ω) ∂P = 1 / r

/-- The means of `S' - t`, of `t - S` and of the length `S' - S` of the gap around `t`. -/
theorem means (hr : 0 < r) (w : Waiting P r T) {t : ℝ≥0} {S S' : Ω → ℝ} (h : Around P T t S S') :
    ∫ ω, (S' ω - t) ∂P = 1 / r ∧ ∫ ω, (t - S ω) ∂P = (1 - Real.exp (-(r * t))) / r ∧
      Integrable (fun ω => S' ω - S ω) P ∧
        ∫ ω, (S' ω - S ω) ∂P = (2 - Real.exp (-(r * t))) / r := by
  have e : ∀ᵐ ω ∂P, S ω = last (fun i => T i ω) t :=
    (w.good hr).mp (h.last.mono fun ω a g => a.unique (last_isGreatest g t.coe_nonneg))
  have e' : ∀ᵐ ω ∂P, S' ω = next (fun i => T i ω) t :=
    (w.good hr).mp (h.next.mono fun ω a g => a.unique (next_isLeast g t.coe_nonneg))
  obtain ⟨i₁, m₁⟩ := mean_next hr w t
  obtain ⟨i₂, m₂⟩ := mean_last hr w t
  have e₃ : (fun ω => S' ω - S ω) =ᵐ[P] fun ω =>
      (next (fun i => T i ω) t - t) + (t - last (fun i => T i ω) t) := by
    filter_upwards [e, e'] with ω a b
    rw [a, b]; ring
  refine ⟨(integral_congr_ae (e'.mono fun ω a => by simp only [a])).trans m₁,
    (integral_congr_ae (e.mono fun ω a => by simp only [a])).trans m₂,
    (i₁.add i₂).congr e₃.symm, ?_⟩
  rw [integral_congr_ae e₃, integral_add i₁ i₂, m₁, m₂]
  ring

/-- **`prob.processes.false-inspection.witness`.** The mean length of the gap around `t > 0` is
`(2 - e^{-rt})/r`, which is more than `1/r`, for every rate `r > 0` and every such `t`; so the claim is
false. For large `t` the mean is nearly `2/r`, while each single waiting time has the mean `1/r`. -/
theorem witness : (∀ (r t : ℝ≥0), 0 < r → 0 < t → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (T : ℕ → Ω → ℝ), Waiting P r T → ∀ S S' : Ω → ℝ, Around P T t S S' →
        ∫ ω, (S' ω - S ω) ∂P = (2 - Real.exp (-(r * t))) / r ∧
          (1 : ℝ) / r < (2 - Real.exp (-(r * t))) / r) ∧
    ¬ Claim ∧
    (∀ r : ℝ≥0, 0 < r → Tendsto (fun t : ℝ => (2 - Real.exp (-(r * t))) / r) atTop (𝓝 (2 / r))) ∧
    ∀ (r : ℝ≥0), 0 < r → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ → Ω → ℝ),
      Waiting P r T → ∀ n, ∫ ω, T n ω ∂P = 1 / r := by
  have more {r t : ℝ≥0} (hr : 0 < r) (ht : 0 < t) :
      (1 : ℝ) / r < (2 - Real.exp (-(r * t))) / r := by
    have rp : (0 : ℝ) < r := hr
    have tp : (0 : ℝ) < t := ht
    have : Real.exp (-(r * t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    exact div_lt_div_of_pos_right (by linarith) rp
  refine ⟨fun r t hr ht Ω _ P T w S S' h => ⟨(means hr w h).2.2.2, more hr ht⟩, fun claim => ?_,
    fun r hr => ?_, fun r hr Ω _ P T w n => ?_⟩
  · -- the sequences of waiting times themselves form a Poisson process with the rate `1`
    have w := waiting_seq (r := 1) one_pos
    have h : Around (seqLaw 1) (fun i x => x i) 1 (fun x => last x (1 : ℝ≥0))
        fun x => next x (1 : ℝ≥0) :=
      ⟨(good_seq one_pos).mono fun x g => last_isGreatest g NNReal.zero_le_coe,
        (good_seq one_pos).mono fun x g => next_isLeast g NNReal.zero_le_coe⟩
    have a := claim 1 1 one_pos one_pos _ _ _ w _ _ h
    have b := (means one_pos w h).2.2.2
    exact absurd (a.symm.trans b) (more one_pos one_pos).ne
  · have rp : (0 : ℝ) < r := hr
    have : Tendsto (fun t : ℝ => Real.exp (-(r * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop rp)
    simpa using (this.const_sub 2).div_const (r : ℝ)
  · -- the first event after `0` comes at the time `T₁`
    rw [((w.times hr).ident n).integral_eq, ← (mean_next hr w 0).2]
    refine integral_congr_ae ((w.good hr).mono fun ω g => ?_)
    simp [next, count_zero g, arrival]

end
end Arche.Lessons.Processes.FalseInspection
