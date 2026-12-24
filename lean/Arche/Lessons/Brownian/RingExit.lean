import Arche.Lessons.Brownian.Dirichlet

/-! The probability that Brownian motion hits a small sphere before a large one: "The idea" and
Step 1 of `prob.brownian.recurrence.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.RingExit
open StoppingTimes Restart PathSpace Rotation SphereExit WalkMeans Dirichlet
open Arche.Lessons.Brownian.Vector
open Arche.Lessons.Pde.MeanValue (E Harm MV meanValue)
open Arche.Lessons.Pde.PoissonBall (p pot potSmooth lapPot)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}
  {x : E n} {r R : ℝ}

/-! ### The function `g` -/

/-- `g(s) = -ln s` for `n = 2` and `g(s) = s^{2-n}` for `n ≥ 3`. -/
noncomputable def g (n : ℕ) (s : ℝ) : ℝ := if n = 2 then -Real.log s else (s ^ (n - 2))⁻¹

theorem harm_const_mul {U : Set (E n)} (hn : 0 < n) (op : IsOpen U) {f : E n → ℝ} (hf : Harm U f)
    (c : ℝ) : Harm U fun y => c * f y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have cf : ContinuousOn f U := fun y hy => (hf y hy).1.continuousAt.continuousWithinAt
  refine ((meanValue op).2 (continuousOn_const.mul cf) fun y t ht hs => ?_).2
  change ∫ z in ball y t, c * f z = t ^ n * (_ * (c * f y))
  rw [integral_const_mul, ((meanValue op).1 hf).1 y t ht hs]
  ring

/-- `g(|x|)` is harmonic for `x ≠ 0`. -/
theorem harm_g (hn : 2 ≤ n) : Harm {0}ᶜ fun y : E n => g n ‖y‖ := by
  have h1 : Harm {0}ᶜ (pot (0 : E n)) := fun y hy =>
    ⟨(potSmooth hy).of_le (by decide), lapPot hy⟩
  have e : (fun y : E n => g n ‖y‖) =
      fun y => (if n = 2 then -(1 / 2) else p n + 1) * pot (0 : E n) y := by
    ext y
    rcases eq_or_ne n 2 with h2 | h2
    · subst h2
      have : p 2 + 1 = 0 := by rw [p]; norm_num
      simp only [g, pot, this, ite_true, sub_zero, Real.log_pow]
      push_cast; ring
    · have h3 : p n + 1 ≠ 0 := by
        rw [p]; intro h
        exact h2 (by exact_mod_cast (by linarith : (n : ℝ) = 2))
      simp only [g, pot, h2, h3, ite_false, sub_zero]
      rw [mul_div_cancel₀ _ h3, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
        ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg y), Nat.cast_sub hn, p]
      congr 1
      push_cast; ring
  rw [e]
  exact harm_const_mul (by omega) isOpen_compl_singleton h1 _

theorem g_lt (hn : 2 ≤ n) (hr : 0 < r) (h : r < R) : g n R < g n r := by
  unfold g
  split_ifs with h2
  · exact neg_lt_neg (Real.log_lt_log hr h)
  · exact inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ h hr.le (by omega))

theorem continuousOn_g : ContinuousOn (g n) (Ioi 0) := by
  unfold g
  split_ifs with h2
  · exact (Real.continuousOn_log.mono fun s hs => (ne_of_gt hs : s ≠ 0)).neg
  · exact (continuousOn_id.pow _).inv₀ fun s hs => pow_ne_zero _ (ne_of_gt hs)

/-- `g(r) → ∞` for `r → 0`. -/
theorem tendsto_g_zero (hn : 2 ≤ n) : Tendsto (g n) (𝓝[>] 0) atTop := by
  unfold g
  split_ifs with h2
  · exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  · refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun s : ℝ => s ^ (n - 2)) (𝓝 0) (𝓝 (0 ^ (n - 2))) := (continuous_pow _).tendsto 0
      rw [zero_pow (by omega)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_pos (mem_Ioi.1 hs) _

/-! ### Step 1 -/

theorem measurable_exitTime (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (x : E n)
    (r : ℝ) : Measurable fun ω => exitTime r fun t => x + pt B t ω := by
  have hS : IsClosed {q : E n × E n | ‖q.1 + q.2‖ = r} :=
    isClosed_eq (by fun_prop) continuous_const
  have h1 := (measurable_first hS).comp ((measurable_prodMk_left (x := x)).comp
    (measurable_toPaths (measurable_pt h) (continuous_pt hc)))
  have e : (fun ω => exitTime r fun t => x + pt B t ω) = _ :=
    funext fun ω => first_congr (T := {q : E n × E n | ‖q.1 + q.2‖ = r})
      (g := fun t => (x, pt B t ω)) (fun t => by simp) 0
  rw [e]
  exact h1

/-- Let `0 < r < |x| < R`. The path `x + B_t` hits the sphere of radius `r` before the one of radius
`R` with the probability `(g(|x|) - g(R)) / (g(r) - g(R))`. -/
theorem ring (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 2 ≤ n)
    (hr : 0 < r) (h1 : r < ‖x‖) (h2 : ‖x‖ < R) :
    P.real {ω | exitTime r (fun t => x + pt B t ω) < exitTime R fun t => x + pt B t ω} =
      (g n ‖x‖ - g n R) / (g n r - g n R) := by
  have := h.isProbabilityMeasure
  let U : Set (E n) := {y | r < ‖y‖ ∧ ‖y‖ < R}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have bd : Bornology.IsBounded U := isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => hy.2.le⟩
  have cl : closure U ⊆ {y | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} := closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  have cu : ContinuousOn (fun y : E n => g n ‖y‖) (closure U) :=
    continuousOn_g.comp continuous_norm.continuousOn fun y hy => hr.trans_le (cl hy).1
  have hu : Harm U fun y : E n => g n ‖y‖ := fun y hy =>
    harm_g hn y (norm_pos_iff.1 (hr.trans hy.1))
  have key := (formula h hc (by omega) op bd cu hu (x := x) ⟨h1, h2⟩).2
  let A : Set Ω := {ω | exitTime r (fun t => x + pt B t ω) < exitTime R fun t => x + pt B t ω}
  have mA : MeasurableSet A :=
    measurableSet_lt (measurable_exitTime h hc x r) (measurable_exitTime h hc x R)
  -- at the time `τ` the norm is `r` or `R`, and this decides which sphere comes first
  have e : ∀ᵐ ω ∂P, g n ‖place U x B ω‖ = g n R + A.indicator (fun _ => g n r - g n R) ω := by
    filter_upwards [leave_finite h hc (by omega) bd x] with ω hω
    have c : Continuous fun t => x + pt B t ω := continuous_const.add (continuous_pt hc ω)
    have b := place_border h hc op (x := x) ⟨h1, h2⟩ hω
    have late {s : ℝ} (hs : s = r ∨ s = R) : leave U x B ω ≤ exitTime s fun t => x + pt B t ω := by
      refine le_iInf fun t => first_le zero_le fun (h3 : _ ∈ U) => ?_
      have h4 : ‖x + pt B t.1 ω‖ = s := mem_sphere_zero_iff_norm.1 t.2.2
      rcases hs with rfl | rfl
      · exact h3.1.ne' h4
      · exact h3.2.ne h4
    have eT := ENNReal.coe_toNNReal hω.ne
    have at_ {s : ℝ} (hs : ‖place U x B ω‖ = s) :
        exitTime s (fun t => x + pt B t ω) ≤ leave U x B ω := by
      rw [← eT]
      exact first_le zero_le (mem_sphere_zero_iff_norm.2 hs)
    rcases eq_or_lt_of_le (cl b.1).1 with h3 | h3
    · have h4 : ω ∈ A := by
        refine ((at_ h3.symm).trans (late (.inr rfl))).lt_of_ne fun h5 => ?_
        have h6 : exitTime R (fun t => x + pt B t ω) = leave U x B ω :=
          le_antisymm (h5 ▸ at_ h3.symm) (late (.inr rfl))
        have h7 := (first_mem isClosed_sphere c (h6.trans_lt hω)).2
        rw [show first (sphere 0 R) 0 (fun t => x + pt B t ω) = leave U x B ω from h6,
          mem_sphere_zero_iff_norm] at h7
        exact (h1.trans h2).ne (h3.trans h7)
      rw [indicator_of_mem h4, ← h3]; ring
    · have h4 : ‖place U x B ω‖ = R :=
        le_antisymm (cl b.1).2 (le_of_not_gt fun h5 => b.2 ⟨h3, h5⟩)
      have h5 : ω ∉ A := ((at_ h4).trans (late (.inl rfl))).not_gt
      rw [indicator_of_notMem h5, h4, add_zero]
  rw [integral_congr_ae e, integral_add (integrable_const _) ((integrable_const _).indicator mA),
    integral_indicator mA, setIntegral_const, integral_const] at key
  simp only [probReal_univ, smul_eq_mul] at key
  rw [eq_div_iff (sub_pos.2 (g_lt hn hr (h1.trans h2))).ne']
  linarith

/-! ### `R → ∞` -/

/-- A path is bounded up to each time, so it reaches the sphere of radius `R` later if `R` is
large. -/
theorem late_exit {f : ℝ≥0 → E n} (hf : Continuous f) (t : ℝ≥0) :
    ∃ M : ℝ, ∀ R > M, (t : ℝ≥0∞) < exitTime R f := by
  obtain ⟨M, hM⟩ := (Reflection.compact_Iic t).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun R hR => lt_of_not_ge fun h => ?_⟩
  have h1 := (first_mem isClosed_sphere hf (h.trans_lt ENNReal.coe_lt_top)).2
  rw [mem_sphere_zero_iff_norm] at h1
  exact (hM _ (Reflection.toNNReal_le h)).not_gt (hR.trans_eq h1.symm)

/-- The limit for `R → ∞` is the probability that the small sphere is hit at all. -/
theorem tendsto_ring (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 2 ≤ n)
    (hr : 0 < r) (h1 : r < ‖x‖) :
    Tendsto (fun N : ℕ => (g n ‖x‖ - g n N) / (g n r - g n N)) atTop
      (𝓝 (P.real {ω | exitTime r (fun t => x + pt B t ω) < ∞})) := by
  have := h.isProbabilityMeasure
  have m := measurable_exitTime h hc x
  have lim : Tendsto (fun N : ℕ => P {ω | exitTime r (fun t => x + pt B t ω) <
      exitTime N fun t => x + pt B t ω}) atTop
        (𝓝 (P {ω | exitTime r (fun t => x + pt B t ω) < ∞})) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (measurableSet_lt (m r) measurable_const) (fun N => measurableSet_lt (m r) (m N))
      (ae_of_all _ fun ω => ?_)
    simp only [mem_ofPred_eq]
    rcases eq_or_ne (exitTime r fun t => x + pt B t ω) ∞ with h3 | h3
    · exact .of_forall fun N => by simp [h3]
    · obtain ⟨M, hM⟩ := late_exit (continuous_const.add (continuous_pt hc ω) :
        Continuous fun t => x + pt B t ω) (exitTime r fun t => x + pt B t ω).toNNReal
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop M] with N hN
      have := hM N hN
      rw [ENNReal.coe_toNNReal h3] at this
      exact iff_of_true this h3.lt_top
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ‖x‖] with N hN
  exact ring h hc hn hr h1 hN

end Arche.Lessons.Brownian.RingExit
