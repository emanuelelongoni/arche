import Arche.Lessons.ProbDonsker.Exit
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib

/-! Skorokhod's embedding of a random walk in Brownian motion, `prob.donsker.embedding`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Embedding
open Shared Exit

variable (μ : Measure ℝ)

/-- `c = E(X⁺)`. -/
def cc : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ

/-- The pairs `u ≤ 0 < v`. -/
def quad : Set (ℝ × ℝ) := Iic 0 ×ˢ Ioi 0

lemma measurableSet_quad : MeasurableSet quad := measurableSet_Iic.prod measurableSet_Ioi

/-- Step 1: the distribution of the random interval, with the density `(v-u)/c`. -/
def pair : Measure (ℝ × ℝ) :=
  ((μ.prod μ).restrict quad).withDensity fun q => ENNReal.ofReal (q.2 - q.1) / cc μ

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- As `E(X) = 0`, also `E(X⁻) = c`; and `0 < c < ∞`. -/
lemma cc_facts (hi : Integrable (fun x : ℝ => x) μ) (h0 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1) :
    ∫⁻ x, ENNReal.ofReal (-x) ∂μ = cc μ ∧ cc μ ≠ 0 ∧ cc μ ≠ ∞ := by
  have f1 : cc μ ≠ ∞ := hi.lintegral_lt_top.ne
  have f2 : ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞ := hi.neg.lintegral_lt_top.ne
  have e := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  rw [h0, eq_comm, sub_eq_zero] at e
  have e' : ∫⁻ x, ENNReal.ofReal (-x) ∂μ = cc μ := ((ENNReal.toReal_eq_toReal_iff' f1 f2).1 e).symm
  refine ⟨e', fun hc => ?_, f1⟩
  rw [hc] at e'
  have g1 := (lintegral_eq_zero_iff (by fun_prop)).1 hc
  have g2 := (lintegral_eq_zero_iff (by fun_prop)).1 e'
  have : ∫ x, x ^ 2 ∂μ = ∫ _x : ℝ, (0 : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [g1, g2] with x h1 h2
    have h3 := ENNReal.ofReal_eq_zero.1 h1
    have h4 := ENNReal.ofReal_eq_zero.1 h2
    have : x = 0 := le_antisymm h3 (by linarith)
    simp [this]
  rw [h2] at this
  simp at this

/-- The double integral of Steps 1 and 2: the cross terms separate. -/
lemma mix (hc : ∫⁻ x, ENNReal.ofReal (-x) ∂μ = cc μ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q in quad, (ENNReal.ofReal q.2 * g q.1 + ENNReal.ofReal (-q.1) * g q.2) ∂(μ.prod μ)
      = cc μ * ∫⁻ x, g x ∂μ := by
  have p1 : ∫⁻ v in Ioi 0, ENNReal.ofReal v ∂μ = cc μ := by
    rw [cc, ← lintegral_add_compl (μ := μ) (fun x : ℝ => ENNReal.ofReal x) (measurableSet_Ioi (a := (0:ℝ))), eq_comm]
    conv_rhs => rw [← add_zero (∫⁻ v in Ioi 0, ENNReal.ofReal v ∂μ)]
    congr 1
    refine (setLIntegral_congr_fun measurableSet_Ioi.compl fun x hx => ?_).trans lintegral_zero
    exact ENNReal.ofReal_eq_zero.2 (not_lt.1 hx)
  have p2 : ∫⁻ u in Iic 0, ENNReal.ofReal (-u) ∂μ = cc μ := by
    rw [← hc, ← lintegral_add_compl (μ := μ) (fun x : ℝ => ENNReal.ofReal (-x)) (measurableSet_Iic (a := (0:ℝ))), eq_comm]
    conv_rhs => rw [← add_zero (∫⁻ v in Iic 0, ENNReal.ofReal (-v) ∂μ)]
    congr 1
    refine (setLIntegral_congr_fun measurableSet_Iic.compl fun x hx => ?_).trans lintegral_zero
    exact ENNReal.ofReal_eq_zero.2 (by have : 0 < x := not_le.1 (show ¬ x ≤ 0 from hx); linarith)
  rw [quad, ← Measure.prod_restrict, lintegral_add_left (by fun_prop)]
  have m1 := lintegral_prod_mul (μ := μ.restrict (Iic 0)) (ν := μ.restrict (Ioi 0))
    (f := g) (g := fun v => ENNReal.ofReal v) hg.aemeasurable (by fun_prop)
  have m2 := lintegral_prod_mul (μ := μ.restrict (Iic 0)) (ν := μ.restrict (Ioi 0))
    (f := fun u => ENNReal.ofReal (-u)) (g := g) (by fun_prop) hg.aemeasurable
  simp_rw [mul_comm (ENNReal.ofReal _) (g (Prod.fst _))]
  rw [m1, m2, p1, p2, mul_comm _ (cc μ), ← mul_add]
  congr 1
  rw [← lintegral_add_compl (μ := μ) g (measurableSet_Iic (a := (0:ℝ))), compl_Iic]

omit [IsProbabilityMeasure μ] in
lemma lintegral_pair {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(pair μ)
      = (cc μ)⁻¹ * ∫⁻ q in quad, ENNReal.ofReal (q.2 - q.1) * f q ∂(μ.prod μ) := by
  rw [pair, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun q => ?_
  simp only [Pi.mul_apply, div_eq_mul_inv]
  ring

/-- Step 1: the total mass is `1`. -/
lemma isProbability_pair (hc : ∫⁻ x, ENNReal.ofReal (-x) ∂μ = cc μ) (h1 : cc μ ≠ 0)
    (h2 : cc μ ≠ ∞) : IsProbabilityMeasure (pair μ) := by
  constructor
  have h := lintegral_pair μ (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have m := mix μ hc (g := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_one, measure_univ] at m h
  rw [h, ← ENNReal.inv_mul_cancel h1 h2, ← m]
  congr 1
  refine setLIntegral_congr_fun measurableSet_quad fun q hq => ?_
  have h3 : 0 < q.2 := hq.2
  have h4 : q.1 ≤ 0 := hq.1
  rw [← ENNReal.ofReal_add h3.le (by linarith)]
  congr 1

omit [IsProbabilityMeasure μ] in
lemma ae_quad : ∀ᵐ q ∂(pair μ), q ∈ quad :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_quad)

/-- Where and when the path leaves the interval `q`. -/
def data (q : ℝ × ℝ) (w : Traj) : ℝ × ℝ≥0∞ := (w (tau q w).toNNReal, tau q w)

lemma measurable_data : Measurable (fun p : (ℝ × ℝ) × Traj => data p.1 p.2) :=
  (measurable_eval.comp (measurable_hit_out.ennreal_toNNReal.prodMk measurable_snd)).prodMk
    measurable_hit_out

/-- Step 2 for a fixed interval. -/
lemma lintegral_exit {q : ℝ × ℝ} (hq : q ∈ quad) (g : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (q.2 - q.1) * ∫⁻ w, g (data q w).1 ∂wiener
      = ENNReal.ofReal q.2 * g q.1 + ENNReal.ofReal (-q.1) * g q.2 := by
  have h2 : 0 < q.2 := hq.2
  have h1 : q.1 ≤ 0 := hq.1
  obtain ⟨hf, hp, -⟩ := exit_law h1 h2
  set A : Set Traj := {w | w (tau q w).toNNReal = q.2} with hA
  have hAm : MeasurableSet A := measurable_at (measurable_tau q) (measurableSet_singleton q.2)
  have hpos : 0 < q.2 - q.1 := by linarith
  have hA1 : wiener A = ENNReal.ofReal (-q.1 / (q.2 - q.1)) := by
    rw [← hp, ofReal_measureReal]
  have hA2 : wiener Aᶜ = ENNReal.ofReal (q.2 / (q.2 - q.1)) := by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub hAm, hp]
    congr 1; field_simp; ring
  have e1 : ∫⁻ w in A, g (data q w).1 ∂wiener = g q.2 * wiener A := by
    rw [← setLIntegral_const]
    exact setLIntegral_congr_fun hAm fun w hw => congrArg g hw
  have e2 : ∫⁻ w in Aᶜ, g (data q w).1 ∂wiener = g q.1 * wiener Aᶜ := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun_ae hAm.compl ?_
    filter_upwards [hf, ae_zero] with w h3 h4 hw
    exact congrArg g ((at_tau h1 h2.le h4 h3).resolve_right hw)
  rw [← lintegral_add_compl _ hAm, e1, e2, hA1, hA2, mul_add]
  have k : ∀ (x : ℝ) (y : ℝ≥0∞), 0 ≤ x → ENNReal.ofReal (q.2 - q.1)
      * (y * ENNReal.ofReal (x / (q.2 - q.1))) = ENNReal.ofReal x * y := by
    intro x y hx
    rw [mul_left_comm, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne', mul_comm]
  rw [k _ _ (by linarith), k _ _ h2.le, add_comm]

/-- Step 2: the exit point has the distribution of `X`. -/
lemma law_exit (hc : ∫⁻ x, ENNReal.ofReal (-x) ∂μ = cc μ) (h1 : cc μ ≠ 0) (h2 : cc μ ≠ ∞)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, ∫⁻ w, g (data q w).1 ∂wiener ∂(pair μ) = ∫⁻ x, g x ∂μ := by
  rw [lintegral_pair μ (Measurable.lintegral_prod_right'
    (f := fun p : (ℝ × ℝ) × Traj => g (data p.1 p.2).1) (hg.comp measurable_data.fst)),
    setLIntegral_congr_fun measurableSet_quad (fun q hq => lintegral_exit hq g), mix μ hc hg,
    ← mul_assoc, ENNReal.inv_mul_cancel h1 h2, one_mul]

/-- Step 2: the mean of the exit time is `E(X²) = 1`. -/
lemma mean_exit (hc : ∫⁻ x, ENNReal.ofReal (-x) ∂μ = cc μ) (h1 : cc μ ≠ 0) (h2 : cc μ ≠ ∞)
    (hi : Integrable (fun x : ℝ => x ^ 2) μ) (hs : ∫ x, x ^ 2 ∂μ = 1) :
    ∫⁻ q, ∫⁻ w, (data q w).2 ∂wiener ∂(pair μ) = 1 := by
  have hm := mix μ hc (g := fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop)
  rw [lintegral_pair μ (Measurable.lintegral_prod_right'
    (f := fun p : (ℝ × ℝ) × Traj => (data p.1 p.2).2) measurable_data.snd)]
  have e : ∀ q ∈ quad, ENNReal.ofReal (q.2 - q.1) * ∫⁻ w, (data q w).2 ∂wiener
      = ENNReal.ofReal q.2 * ENNReal.ofReal (q.1 ^ 2)
        + ENNReal.ofReal (-q.1) * ENNReal.ofReal (q.2 ^ 2) := by
    intro q hq
    have h4 : 0 < q.2 := hq.2
    have h3 : q.1 ≤ 0 := hq.1
    have := (exit_law h3 h4).2.2
    have h5 : 0 ≤ -q.1 := by linarith
    simp only [data]
    rw [this, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h4.le,
      ← ENNReal.ofReal_mul h5, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_quad e, hm, ← mul_assoc,
    ENNReal.inv_mul_cancel h1 h2, one_mul,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg x), hs,
    ENNReal.ofReal_one]

/-! Step 3: one interval after the other. -/

/-- `T_k` for the intervals `p`. -/
def times (p : ℕ → ℝ × ℝ) (w : Traj) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => times p w k + tau (p k) (shift (times p w k).toNNReal w)

/-- The increment of the path between `T_k` and `T_{k+1}` and the time between them. -/
def inc (p : ℕ → ℝ × ℝ) (k : ℕ) (w : Traj) : ℝ × ℝ≥0∞ :=
  data (p k) (shift (times p w k).toNNReal w)

lemma measurable_tau_joint : Measurable (fun p : (ℝ × ℝ) × Traj => tau p.1 p.2) :=
  measurable_hit_out

lemma measurable_times (k : ℕ) :
    Measurable (fun x : Traj × (ℕ → ℝ × ℝ) => times x.2 x.1 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable (fun x : Traj × (ℕ → ℝ × ℝ) =>
        shift (times x.2 x.1 k).toNNReal x.1) :=
      measurable_shift.comp (ih.ennreal_toNNReal.prodMk measurable_fst)
    have h2 : Measurable (fun x : Traj × (ℕ → ℝ × ℝ) => x.2 k) := by fun_prop
    have h3 : Measurable (fun x : Traj × (ℕ → ℝ × ℝ) =>
        tau (x.2 k) (shift (times x.2 x.1 k).toNNReal x.1)) :=
      measurable_tau_joint.comp (f := fun x : Traj × (ℕ → ℝ × ℝ) =>
        (x.2 k, shift (times x.2 x.1 k).toNNReal x.1)) (h2.prodMk h1)
    simp only [times]
    exact ih.add h3

lemma measurable_inc (k : ℕ) : Measurable (fun x : Traj × (ℕ → ℝ × ℝ) => inc x.2 k x.1) := by
  refine measurable_data.comp (Measurable.prodMk (by fun_prop) ?_)
  exact measurable_shift.comp ((measurable_times k).ennreal_toNNReal.prodMk measurable_fst)

lemma times_mono (p : ℕ → ℝ × ℝ) (w : Traj) : Monotone (times p w) :=
  monotone_nat_of_le_succ fun _ => le_self_add

lemma Known.mono {E : Type*} {T T' : Traj → ℝ≥0∞} {f : Traj → E} (h : Known T f)
    (hT : ∀ w, T w ≤ T' w) : Known T' f :=
  fun t w w' h1 h2 => h t w w' ((hT w).trans_lt h1) h2

/-- The `T_k` are stopping times, and what happens up to `T_{k+1}` is known then. -/
lemma known_times (p : ℕ → ℝ × ℝ) (k : ℕ) : Known (fun w => times p w k) (fun w => times p w k) ∧
    Known (fun w => times p w (k + 1)) (inc p k) := by
  have step : ∀ k, Known (fun w => times p w k) (fun w => times p w k) →
      Known (fun w => times p w (k + 1)) (inc p k) := by
    intro k ih t w w' h hw
    have h0 : times p w k ≤ times p w (k + 1) := times_mono p w k.le_succ
    have h1 : times p w' k = times p w k := ih t w w' (h0.trans_lt h) hw
    have hfin : times p w k ≠ ∞ := ((h0.trans_lt h).trans_le le_top).ne
    set r := (times p w k).toNNReal with hr
    have e : (r : ℝ≥0∞) = times p w k := ENNReal.coe_toNNReal hfin
    have hrt : r ≤ t := by rw [← ENNReal.coe_le_coe, e]; exact (h0.trans_lt h).le
    have h2 : tau (p k) (shift r w) < ((t - r : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub, e]
      exact lt_tsub_iff_left.2 h
    have h3 : ∀ s ≤ t - r, shift r w s = shift r w' s := by
      intro s hs
      have : r + s ≤ t := by rw [add_comm]; exact (le_tsub_iff_right hrt).1 hs
      simp only [shift_apply, hw _ this, hw _ hrt]
    have h4 := known_tau (p k) _ _ _ h2 h3
    have h5 := known_eval (known_tau (p k)) _ _ _ h2 h3
    simp only [inc, data, h1, ← hr]
    exact Prod.ext h5 h4
  have h1 : Known (fun w => times p w k) (fun w => times p w k) := by
    induction k with
    | zero => exact fun _ _ _ _ _ => rfl
    | succ k ih =>
      intro t w w' h hw
      have h0 : times p w k ≤ times p w (k + 1) := times_mono p w k.le_succ
      have e1 : times p w' k = times p w k := ih t w w' (h0.trans_lt h) hw
      have e2 : (inc p k w').2 = (inc p k w).2 := congrArg Prod.snd (step k ih t w w' h hw)
      change times p w' k + (inc p k w').2 = times p w k + (inc p k w).2
      rw [e1, e2]
  exact ⟨h1, step k h1⟩

lemma measurable_times' (p : ℕ → ℝ × ℝ) (k : ℕ) : Measurable (fun w => times p w k) :=
  (measurable_times k).comp (measurable_id.prodMk measurable_const)

lemma measurable_inc' (p : ℕ → ℝ × ℝ) (k : ℕ) : Measurable (inc p k) :=
  (measurable_inc k).comp (measurable_id.prodMk measurable_const)

/-- The path after `T_k` is a Brownian motion independent of what happened before. -/
lemma markov_times {p : ℕ → ℝ × ℝ} (hp : ∀ k, p k ∈ quad) (k : ℕ) :
    (∀ᵐ w ∂wiener, times p w k < ∞) ∧ ∀ {E : Type} [MeasurableSpace E] {Z : Traj → E},
      Measurable Z → Known (fun w => times p w k) Z →
      wiener.map (fun w => (Z w, shift (times p w k).toNNReal w)) = (wiener.map Z).prod wiener := by
  have h1 : ∀ᵐ w ∂wiener, times p w k < ∞ := by
    induction k with
    | zero => exact ae_of_all _ fun _ => ENNReal.zero_lt_top
    | succ k ih =>
      have hm := strong_markov (measurable_times' p k) (known_times p k).1 ih
        (Z := fun _ => ()) measurable_const fun _ _ _ _ _ => rfl
      have hs : Measurable (fun w => shift (times p w k).toNNReal w) :=
        measurable_shift.comp ((measurable_times' p k).ennreal_toNNReal.prodMk measurable_id)
      have h2 : wiener.map (fun w => shift (times p w k).toNNReal w) = wiener := by
        have := congrArg (Measure.map Prod.snd) hm
        rw [Measure.map_map measurable_snd (measurable_const.prodMk hs),
          Measure.map_snd_prod, measure_univ, one_smul] at this
        exact this
      have h3 : ∀ᵐ w ∂wiener, tau (p k) w < ∞ := (exit_law (hp k).1 (hp k).2).1
      rw [← h2] at h3
      have h4 := ae_of_ae_map hs.aemeasurable h3
      filter_upwards [ih, h4] with w h5 h6 using ENNReal.add_lt_top.2 ⟨h5, h6⟩
  exact ⟨h1, fun hZ hZ' => strong_markov (measurable_times' p k) (known_times p k).1 h1 hZ hZ'⟩

/-- Step 3 for constant pairs. -/
lemma fixed {p : ℕ → ℝ × ℝ} (hp : ∀ k, p k ∈ quad) {g : ℕ → ℝ × ℝ≥0∞ → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (m : ℕ) :
    ∫⁻ w, ∏ i ∈ Finset.range m, g i (inc p i w) ∂wiener
      = ∏ i ∈ Finset.range m, ∫⁻ w, g i (data (p i) w) ∂wiener := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    rw [← ih]
    let Z : Traj → ℝ≥0∞ := fun w => ∏ i ∈ Finset.range m, g i (inc p i w)
    have hZ : Measurable Z :=
      Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_inc' p i)
    have hZ' : Known (fun w => times p w m) Z := by
      intro t w w' h hw
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Known.mono (known_times p i).2 (fun w => times_mono p w (Finset.mem_range.1 hi)) t w w' h hw]
    have hM := (markov_times hp m).2 hZ hZ'
    have hd : Measurable (fun w => g m (data (p m) w)) :=
      (hg m).comp (measurable_data.comp (measurable_const.prodMk measurable_id))
    have hf : Measurable (fun x : ℝ≥0∞ × Traj => x.1 * g m (data (p m) x.2)) :=
      measurable_fst.mul (hd.comp measurable_snd)
    have hpm : Measurable (fun w => (Z w, shift (times p w m).toNNReal w)) := hZ.prodMk
      (measurable_shift.comp ((measurable_times' p m).ennreal_toNNReal.prodMk measurable_id))
    calc ∫⁻ w, Z w * g m (inc p m w) ∂wiener
        = ∫⁻ x, x.1 * g m (data (p m) x.2) ∂((wiener.map Z).prod wiener) := by
          rw [← hM, lintegral_map hf hpm]; rfl
      _ = (∫⁻ z, z ∂(wiener.map Z)) * ∫⁻ w, g m (data (p m) w) ∂wiener :=
          lintegral_prod_mul (f := fun z => z) aemeasurable_id hd.aemeasurable
      _ = _ := by rw [lintegral_map (f := fun z => z) measurable_id hZ]

/-- The probability space: a Brownian path and independent pairs. -/
def space : Measure (Traj × (ℕ → ℝ × ℝ)) := wiener.prod (Measure.infinitePi fun _ => pair μ)

omit [IsProbabilityMeasure μ] in
/-- Step 3: we integrate over the values of the pairs. -/
lemma mixed [IsProbabilityMeasure (pair μ)] {g : ℕ → ℝ × ℝ≥0∞ → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (m : ℕ) :
    ∫⁻ x, ∏ i ∈ Finset.range m, g i (inc x.2 i x.1) ∂(space μ)
      = ∏ i ∈ Finset.range m, ∫⁻ q, ∫⁻ w, g i (data q w) ∂wiener ∂(pair μ) := by
  have hG : ∀ i, Measurable (fun q => ∫⁻ w, g i (data q w) ∂wiener) := fun i =>
    Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × Traj => g i (data p.1 p.2))
      ((hg i).comp measurable_data)
  have hq : ∀ᵐ p ∂(Measure.infinitePi fun _ : ℕ => pair μ), ∀ k, p k ∈ quad := by
    refine ae_all_iff.2 fun k => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => pair μ) k).quasiMeasurePreserving.ae
      (ae_quad μ)
  have hf : Measurable (fun x : Traj × (ℕ → ℝ × ℝ) =>
      ∏ i ∈ Finset.range m, g i (inc x.2 i x.1)) :=
    Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_inc i)
  rw [space, lintegral_prod_symm' _ hf]
  calc _ = ∫⁻ p, ∏ i ∈ Finset.range m, ∫⁻ w, g i (data (p i) w) ∂wiener
          ∂(Measure.infinitePi fun _ : ℕ => pair μ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hq] with p hp using fixed hp hg m
    _ = _ := by
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
          (iIndepFun_infinitePi (P := fun _ : ℕ => pair μ) (X := fun i q =>
            ∫⁻ w, g i (data q w) ∂wiener) hG) fun i => (hG i).comp (measurable_pi_apply i)]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ => pair μ) i).lintegral_comp (hG i)

instance [IsProbabilityMeasure (pair μ)] : IsProbabilityMeasure (space μ) := by
  unfold space; infer_instance

omit [IsProbabilityMeasure μ] in
lemma single [IsProbabilityMeasure (pair μ)] {g : ℝ × ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    ∫⁻ x, g (inc x.2 k x.1) ∂(space μ) = ∫⁻ q, ∫⁻ w, g (data q w) ∂wiener ∂(pair μ) := by
  have h := mixed μ (g := fun i => if i = k then g else fun _ => 1)
    (fun i => by split_ifs <;> [exact hg; exact measurable_const]) (k + 1)
  have e : ∀ i ∈ Finset.range k, ¬ i = k := fun i hi => (Finset.mem_range.1 hi).ne
  have e1 : ∀ x : Traj × (ℕ → ℝ × ℝ), ∏ i ∈ Finset.range (k + 1),
      (if i = k then g else fun _ => 1) (inc x.2 i x.1) = g (inc x.2 k x.1) := by
    intro x
    rw [Finset.prod_range_succ, Finset.prod_eq_one fun i hi => by rw [ite_eq_right (e i hi)]]
    simp
  simp_rw [e1] at h
  rw [h, Finset.prod_range_succ, Finset.prod_eq_one fun i hi => by
    simp_rw [ite_eq_right (e i hi)]; simp]
  simp

omit [IsProbabilityMeasure μ] in
/-- The pairs of an increment and a waiting time are independent. -/
lemma indep_inc [IsProbabilityMeasure (pair μ)] :
    iIndepFun (fun k (x : Traj × (ℕ → ℝ × ℝ)) => inc x.2 k x.1) (space μ) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hs => ?_
  let g : ℕ → ℝ × ℝ≥0∞ → ℝ≥0∞ := fun i => if i ∈ S then (sets i).indicator 1 else fun _ => 1
  have hg : ∀ i, Measurable (g i) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [g, ite_eq_left hi]; exact measurable_one.indicator (hs i hi)
    · simp only [g, ite_eq_right hi]; exact measurable_const
  have hsub : S ⊆ Finset.range (S.sup id + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hm := (mixed μ hg (S.sup id + 1)).trans
    (Finset.prod_congr rfl fun i _ => (single μ (hg i) i).symm)
  rw [← Finset.prod_subset hsub fun i _ hi => by simp [g, hi]] at hm
  have e : ∀ x : Traj × (ℕ → ℝ × ℝ), ∏ i ∈ Finset.range (S.sup id + 1), g i (inc x.2 i x.1)
      = (⋂ i ∈ S, (fun x : Traj × (ℕ → ℝ × ℝ) => inc x.2 i x.1) ⁻¹' sets i).indicator 1 x := by
    intro x
    rw [← Finset.prod_subset hsub fun i _ hi => by simp [g, hi]]
    by_cases hx : ∀ i ∈ S, inc x.2 i x.1 ∈ sets i
    · rw [indicator_of_mem (by simpa using hx)]
      exact Finset.prod_eq_one fun i hi => by simp [g, hi, hx i hi]
    · rw [indicator_of_notMem (by simpa using hx)]
      push Not at hx
      obtain ⟨i, hi, h'⟩ := hx
      exact Finset.prod_eq_zero hi (by simp [g, hi, h'])
  have hSm : MeasurableSet
      (⋂ i ∈ S, (fun x : Traj × (ℕ → ℝ × ℝ) => inc x.2 i x.1) ⁻¹' sets i) :=
    Finset.measurableSet_biInter _ fun i hi => measurable_inc i (hs i hi)
  simp_rw [e] at hm
  rw [lintegral_indicator_one hSm] at hm
  rw [hm]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← lintegral_indicator_one (measurable_inc i (hs i hi))]
  refine lintegral_congr fun x => ?_
  simp only [g, ite_eq_left hi]
  rfl

/-- The outcomes for which all `T_k` are finite. -/
def good : Set (Traj × (ℕ → ℝ × ℝ)) := {x | ∀ k, times x.2 x.1 k < ∞}

lemma measurableSet_good : MeasurableSet good := by
  have : good = ⋂ k, {x | times x.2 x.1 k < ∞} := by ext; simp [good]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_times k) measurable_const

/-- The times of the embedding, changed to `0` on a set of probability `0`. -/
def T (k : ℕ) (x : Traj × (ℕ → ℝ × ℝ)) : ℝ≥0 :=
  good.indicator (fun x => (times x.2 x.1 k).toNNReal) x

lemma measurable_T (k : ℕ) : Measurable (T k) :=
  (measurable_times k).ennreal_toNNReal.indicator measurableSet_good

lemma T_succ {x : Traj × (ℕ → ℝ × ℝ)} (hx : x ∈ good) (k : ℕ) :
    T (k + 1) x = T k x + (inc x.2 k x.1).2.toNNReal ∧
    x.1 (T (k + 1) x) - x.1 (T k x) = (inc x.2 k x.1).1 := by
  have h1 : T (k + 1) x = T k x + (inc x.2 k x.1).2.toNNReal := by
    simp only [T, indicator_of_mem hx]
    have h2 : times x.2 x.1 k + (inc x.2 k x.1).2 < ∞ := hx (k + 1)
    rw [← ENNReal.toNNReal_add (hx k).ne (ENNReal.add_lt_top.1 h2).2.ne]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [T, indicator_of_mem hx]
  rfl

/-- `prob.donsker.embedding.proof`: Skorokhod's embedding. -/
theorem embedding {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℝ} (hX : AEMeasurable X P₀) (h0 : ∫ ω, X ω ∂P₀ = 0) (h2 : ∫ ω, X ω ^ 2 ∂P₀ = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → Ω → ℝ) (T : ℕ → Ω → ℝ≥0),
      IsBrownianReal B P ∧ (∀ ω, Continuous (B · ω)) ∧ (∀ t, Measurable (B t)) ∧
      (∀ k, Measurable (T k)) ∧ (∀ ω, T 0 ω = 0) ∧ (∀ ω, Monotone (T · ω)) ∧
      -- (a)
      iIndepFun (fun k ω => B (T (k + 1) ω) ω - B (T k ω) ω) P ∧
      (∀ k, IdentDistrib (fun ω => B (T (k + 1) ω) ω - B (T k ω) ω) X P P₀) ∧
      -- (b)
      iIndepFun (fun k ω => (T (k + 1) ω : ℝ) - T k ω) P ∧
      (∀ k, IdentDistrib (fun ω => (T (k + 1) ω : ℝ) - T k ω) (fun ω => (T 1 ω : ℝ) - T 0 ω) P P) ∧
      (∀ k, Integrable (fun ω => (T (k + 1) ω : ℝ) - T k ω) P) ∧
      ∀ k, ∫ ω, ((T (k + 1) ω : ℝ) - T k ω) ∂P = 1 := by
  set μ := P₀.map X with hμ
  have hsq : Integrable (fun ω => X ω ^ 2) P₀ := by
    by_contra h; rw [integral_undef h] at h2; exact zero_ne_one h2
  have hXi : Integrable X P₀ :=
    ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 hsq).integrable one_le_two
  have i1 : Integrable (fun x : ℝ => x) μ :=
    (integrable_map_measure (by fun_prop) hX).2 hXi
  have i2 : Integrable (fun x : ℝ => x ^ 2) μ :=
    (integrable_map_measure (by fun_prop) hX).2 hsq
  have m1 : ∫ x, x ∂μ = 0 := by rw [hμ, integral_map hX (by fun_prop)]; exact h0
  have m2 : ∫ x, x ^ 2 ∂μ = 1 := by rw [hμ, integral_map hX (by fun_prop)]; exact h2
  obtain ⟨c1, c2, c3⟩ := cc_facts μ i1 m1 m2
  have hpair := isProbability_pair μ c1 c2 c3
  -- the waiting times have mean one, so they are finite almost surely
  have hmean : ∀ k, ∫⁻ x, (inc x.2 k x.1).2 ∂(space μ) = 1 := fun k => by
    rw [single μ measurable_snd k, mean_exit μ c1 c2 c3 i2 m2]
  have hfin : ∀ᵐ x ∂(space μ), ∀ k, (inc x.2 k x.1).2 < ∞ := ae_all_iff.2 fun k =>
    ae_lt_top (measurable_inc k).snd (by rw [hmean k]; exact ENNReal.one_ne_top)
  have hgood : ∀ᵐ x ∂(space μ), x ∈ good := by
    filter_upwards [hfin] with x hx k
    induction k with
    | zero => exact ENNReal.zero_lt_top
    | succ k ih => exact ENNReal.add_lt_top.2 ⟨ih, hx k⟩
  have ea : ∀ k, (fun x : Traj × (ℕ → ℝ × ℝ) => (inc x.2 k x.1).1)
      =ᵐ[space μ] fun x => x.1 (T (k + 1) x) - x.1 (T k x) := fun k => by
    filter_upwards [hgood] with x hx using (T_succ hx k).2.symm
  have eb : ∀ k, (fun x : Traj × (ℕ → ℝ × ℝ) => (inc x.2 k x.1).2.toReal)
      =ᵐ[space μ] fun x => (T (k + 1) x : ℝ) - T k x := fun k => by
    filter_upwards [hgood] with x hx
    rw [(T_succ hx k).1, NNReal.coe_add, add_sub_cancel_left]; rfl
  have hB : HasLaw (fun x : Traj × (ℕ → ℝ × ℝ) => x.1) wiener (space μ) :=
    measurePreserving_fst.hasLaw
  have law : ∀ (k : ℕ) {S : Set (ℝ × ℝ≥0∞)}, MeasurableSet S →
      space μ ((fun x : Traj × (ℕ → ℝ × ℝ) => inc x.2 k x.1) ⁻¹' S)
        = ∫⁻ q, ∫⁻ w, S.indicator 1 (data q w) ∂wiener ∂(pair μ) := by
    intro k S hS
    rw [← single μ (measurable_one.indicator hS) k, ← lintegral_indicator_one
      (measurable_inc k hS)]
    rfl
  have ident : ∀ k, IdentDistrib (fun x : Traj × (ℕ → ℝ × ℝ) => inc x.2 k x.1)
      (fun x => inc x.2 0 x.1) (space μ) (space μ) := by
    intro k
    refine ⟨(measurable_inc k).aemeasurable, (measurable_inc 0).aemeasurable, ?_⟩
    ext S hS
    rw [Measure.map_apply (measurable_inc k) hS, Measure.map_apply (measurable_inc 0) hS,
      law k hS, law 0 hS]
  refine ⟨Traj × (ℕ → ℝ × ℝ), inferInstance, space μ, inferInstance, fun t x => x.1 t, T,
    ⟨⟨fun I => (brownian_wiener.hasLaw I).comp hB⟩, ae_of_all _ fun x => x.1.continuous⟩,
    fun x => x.1.continuous, fun t => (ContinuousMap.measurable_eval t).comp measurable_fst,
    measurable_T, fun x => ?_, fun x => ?_, ?_, fun k => ?_, ?_, fun k => ?_, fun k => ?_,
    fun k => ?_⟩
  · simp only [T, times]
    by_cases hx : x ∈ good <;> simp [hx]
  · refine monotone_nat_of_le_succ fun k => ?_
    by_cases hx : x ∈ good
    · rw [(T_succ hx k).1]; exact le_self_add
    · simp [T, hx]
  · exact ((indep_inc μ).comp (fun _ => Prod.fst) fun _ => measurable_fst).congr ea
  · refine ⟨((measurable_inc k).fst.aemeasurable).congr (ea k), hX, ?_⟩
    rw [← Measure.map_congr (ea k)]
    ext S hS
    have hS' : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hS
    have h3 := (single μ (hS'.comp measurable_fst) k).trans (law_exit μ c1 c2 c3 hS')
    rw [lintegral_indicator_one hS] at h3
    rw [← hμ, ← h3, Measure.map_apply (measurable_inc k).fst hS,
      ← lintegral_indicator_one ((measurable_inc k).fst hS)]
    rfl
  · exact ((indep_inc μ).comp (fun _ y => y.2.toReal) fun _ => measurable_snd.ennreal_toReal).congr
      eb
  · refine IdentDistrib.trans (IdentDistrib.of_ae_eq
      (measurable_inc k).snd.ennreal_toReal.aemeasurable (eb k)).symm ?_
    refine IdentDistrib.trans ((ident k).comp measurable_snd.ennreal_toReal) ?_
    exact IdentDistrib.of_ae_eq (measurable_inc 0).snd.ennreal_toReal.aemeasurable (eb 0)
  · refine Integrable.congr ?_ (eb k)
    exact integrable_toReal_of_lintegral_ne_top (measurable_inc k).snd.aemeasurable
      (by rw [hmean k]; exact ENNReal.one_ne_top)
  · rw [← integral_congr_ae (eb k), integral_toReal (measurable_inc k).snd.aemeasurable
      (ae_all_iff.1 hfin k), hmean k, ENNReal.toReal_one]

end Arche.Lessons.ProbDonsker.Embedding
