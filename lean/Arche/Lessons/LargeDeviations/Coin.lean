import Arche.Lessons.Derivatives.Taylor
import Arche.Lessons.LargeDeviations.Cramer

/-!
# The rate function of a coin
-/

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open Arche.Lessons.LargeDeviations.Legendre Arche.Lessons.LargeDeviations.RateFunction
  Arche.Lessons.LargeDeviations.Cramer

namespace Arche.Lessons.LargeDeviations.Coin

/-- `D(x) = x ln (x / p) + (1 - x) ln ((1 - x) / (1 - p))`, where `0 ln 0 = 0`. -/
noncomputable def D (p x : ℝ) : ℝ := x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))

/-- `Λ(t) = ln (1 - p + p exp t)`. -/
noncomputable def L (p t : ℝ) : ℝ := Real.log (1 - p + p * Real.exp t)

variable {p : ℝ}

lemma arg_pos (h0 : 0 < p) (h1 : p < 1) (t : ℝ) : 0 < 1 - p + p * Real.exp t := by
  have := mul_pos h0 (Real.exp_pos t)
  linarith

lemma L_hasDerivAt (h0 : 0 < p) (h1 : p < 1) (t : ℝ) :
    HasDerivAt (L p) (p * Real.exp t / (1 - p + p * Real.exp t)) t :=
  (((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)).log (arg_pos h0 h1 t).ne'

/-! ### Step 1: the supremum -/

/-- For `0 < x < 1` the largest value of `t x - Λ(t)` is `D(x)`. -/
lemma le_D (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ t₀, t₀ * x - L p t₀ = D p x ∧ ∀ t, t * x - L p t ≤ D p x := by
  have hp1 : 0 < 1 - p := by linarith
  have hx1' : 0 < 1 - x := by linarith
  set w := x * (1 - p) / ((1 - x) * p) with hw
  have hw0 : 0 < w := by positivity
  have hexp : Real.exp (Real.log w) = w := Real.exp_log hw0
  have harg : 1 - p + p * w = (1 - p) / (1 - x) := by rw [hw]; field_simp; ring
  have hval : Real.log w * x - L p (Real.log w) = D p x := by
    rw [L, hexp, harg, D, hw, Real.log_div (by positivity) (by positivity),
      Real.log_mul hx0.ne' hp1.ne', Real.log_mul hx1'.ne' h0.ne', Real.log_div hp1.ne' hx1'.ne',
      Real.log_div hx0.ne' h0.ne', Real.log_div hx1'.ne' hp1.ne']
    ring
  refine ⟨Real.log w, hval, fun t ↦ ?_⟩
  -- the derivative of `g t = t x - Λ(t)` is strictly decreasing and vanishes at `ln w`
  let g' : ℝ → ℝ := fun t ↦ x - p * Real.exp t / (1 - p + p * Real.exp t)
  have hg : ∀ t, HasDerivAt (fun t ↦ t * x - L p t) (g' t) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).mul_const x).fun_sub (L_hasDerivAt h0 h1 t)
  have hanti : StrictAnti g' := fun s t hst ↦ by
    have hs := arg_pos h0 h1 s
    have ht := arg_pos h0 h1 t
    refine sub_lt_sub_left ?_ x
    rw [div_lt_div_iff₀ hs ht]
    have := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hst) (mul_pos h0 hp1)
    nlinarith
  have hzero : g' (Real.log w) = 0 := by
    change x - p * Real.exp (Real.log w) / (1 - p + p * Real.exp (Real.log w)) = 0
    rw [hexp, harg, hw]; field_simp; ring
  have hcont : Continuous fun t ↦ t * x - L p t :=
    continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  rw [← hval]
  rcases le_total t (Real.log w) with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Iic (Real.log w)) hcont.continuousOn
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) h self_mem_Iic h
    rw [(hg s).deriv, ← hzero]
    exact hanti.antitone (interior_subset hs)
  · refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.log w)) hcont.continuousOn
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) self_mem_Ici h h
    rw [(hg s).deriv, ← hzero]
    exact hanti.antitone (interior_subset hs)

/-- `g_0(t) = -ln (1 - p + p exp t) → -ln (1 - p)` for `t → -∞`. -/
lemma tendsto_zero (h1 : p < 1) : Tendsto (fun t ↦ -L p t) atBot (𝓝 (-Real.log (1 - p))) := by
  have : Tendsto (fun t ↦ 1 - p + p * Real.exp t) atBot (𝓝 (1 - p + p * 0)) :=
    (Real.tendsto_exp_atBot.const_mul p).const_add _
  rw [mul_zero, add_zero] at this
  exact (this.log (by linarith)).neg

/-- `g_1(t) = t - Λ(t) = -ln ((1 - p) exp (-t) + p)`. -/
lemma g_one (h0 : 0 < p) (h1 : p < 1) (t : ℝ) :
    t - L p t = -Real.log ((1 - p) * Real.exp (-t) + p) := by
  have h2 : (1 - p) * Real.exp (-t) + p = Real.exp (-t) * (1 - p + p * Real.exp t) := by
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination -p * this
  rw [h2, Real.log_mul (Real.exp_pos _).ne' (arg_pos h0 h1 t).ne', Real.log_exp, L]
  ring

lemma tendsto_one (h0 : 0 < p) (h1 : p < 1) :
    Tendsto (fun t ↦ t - L p t) atTop (𝓝 (-Real.log p)) := by
  simp_rw [g_one h0 h1]
  have : Tendsto (fun t ↦ (1 - p) * Real.exp (-t) + p) atTop (𝓝 ((1 - p) * 0 + p)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _).add_const _
  rw [mul_zero, zero_add] at this
  exact (this.log h0.ne').neg

lemma D_zero (p : ℝ) : D p 0 = -Real.log (1 - p) := by simp [D, Real.log_inv]

lemma D_one (p : ℝ) : D p 1 = -Real.log p := by simp [D, Real.log_inv]

/-- Step 1. The transform of `Λ` is `D` on `[0, 1]`. -/
lemma transform_L (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    transform (fun t ↦ (L p t : EReal)) x = D p x := by
  have hle : ∀ t, ((t * x - L p t : ℝ) : EReal) ≤ transform (fun t ↦ (L p t : EReal)) x := fun t ↦
    le_transform (fun t ↦ (L p t : EReal)) x t
  have hge : (∀ t, t * x - L p t ≤ D p x) → transform (fun t ↦ (L p t : EReal)) x ≤ D p x :=
    fun h ↦ iSup_le fun t ↦ EReal.coe_le_coe_iff.2 (h t)
  rcases hx.1.eq_or_lt with rfl | hx0
  · refine le_antisymm (hge fun t ↦ ?_) ?_
    · rw [D_zero, mul_zero, zero_sub, neg_le_neg_iff]
      exact Real.log_le_log (by linarith) (by nlinarith [mul_pos h0 (Real.exp_pos t)])
    · rw [D_zero]
      refine le_of_tendsto (continuous_coe_real_ereal.tendsto _ |>.comp (tendsto_zero h1))
        (Eventually.of_forall fun t ↦ ?_)
      simpa using hle t
  rcases hx.2.eq_or_lt with rfl | hx1
  · refine le_antisymm (hge fun t ↦ ?_) ?_
    · rw [D_one, mul_one, g_one h0 h1, neg_le_neg_iff]
      exact Real.log_le_log h0 (by nlinarith [mul_pos (sub_pos.2 h1) (Real.exp_pos (-t))])
    · rw [D_one]
      refine le_of_tendsto (continuous_coe_real_ereal.tendsto _ |>.comp (tendsto_one h0 h1))
        (Eventually.of_forall fun t ↦ ?_)
      simpa using hle t
  · obtain ⟨t₀, h2, h3⟩ := le_D h0 h1 hx0 hx1
    exact le_antisymm (hge h3) (h2 ▸ hle t₀)

/-- Step 1. The transform of `Λ` is `∞` outside `[0, 1]`. -/
lemma transform_L_top (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    transform (fun t ↦ (L p t : EReal)) x = ⊤ := by
  have key : ∀ l : Filter ℝ, l.NeBot → Tendsto (fun t ↦ t * x - L p t) l atTop →
      transform (fun t ↦ (L p t : EReal)) x = ⊤ := by
    intro l hl h
    rw [EReal.eq_top_iff_forall_lt]
    intro c
    obtain ⟨t, ht⟩ := (h.eventually_gt_atTop c).exists
    exact (EReal.coe_lt_coe_iff.2 ht).trans_le (le_transform (fun t ↦ (L p t : EReal)) x t)
  rcases lt_or_ge x 0 with h | h
  · refine key atBot inferInstance ?_
    have := (tendsto_id.atBot_mul_const_of_neg h).atTop_add (tendsto_zero h1)
    exact this.congr fun t ↦ by simp [sub_eq_add_neg]
  · have h2 : 1 < x := by by_contra! h3; exact hx ⟨h, h3⟩
    refine key atTop inferInstance ?_
    have := (tendsto_id.atTop_mul_const (sub_pos.2 h2)).atTop_add (tendsto_one h0 h1)
    exact this.congr fun t ↦ by simp only [id]; ring

/-! ### Step 2: the comparison with a square -/

lemma D_eq (h0 : 0 < p) (h1 : p < 1) (x : ℝ) : D p x = x * Real.log x - x * Real.log p
    + ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - p)) := by
  have h1' : 1 - p ≠ 0 := by linarith
  rw [D]
  congr 1
  · rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [Real.log_div h h0.ne']; ring
  · rcases eq_or_ne (1 - x) 0 with h | h
    · simp [h]
    · rw [Real.log_div h h1']; ring

/-- `D` is continuous, because `x ln x → 0` for `x → 0`. -/
lemma continuous_D (h0 : 0 < p) (h1 : p < 1) : Continuous (D p) := by
  have h2 : Continuous fun x : ℝ ↦ (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  rw [funext (D_eq h0 h1)]
  exact (Real.continuous_mul_log.sub (by fun_prop)).add (h2.sub (by fun_prop))

lemma D_hasDerivAt (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (D p) (Real.log (x * (1 - p) / ((1 - x) * p))) x := by
  have hx1' : 0 < 1 - x := by linarith
  have hp1 : 0 < 1 - p := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hb := (Real.hasDerivAt_mul_log hx1'.ne').comp x ha
  have := ((Real.hasDerivAt_mul_log hx0.ne').fun_sub
    ((hasDerivAt_id x).mul_const (Real.log p))).fun_add
    (hb.fun_sub (ha.mul_const (Real.log (1 - p))))
  rw [funext (D_eq h0 h1)]
  refine HasDerivAt.congr_deriv this ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx0.ne' hp1.ne',
    Real.log_mul hx1'.ne' h0.ne']
  ring

lemma D'_hasDerivAt (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun x ↦ Real.log (x * (1 - p) / ((1 - x) * p))) (1 / (x * (1 - x))) x := by
  have hx1' : 0 < 1 - x := by linarith
  have hp1 : 0 < 1 - p := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ (1 - x) * p) (-1 * p) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).mul_const p
  have h2 := (((hasDerivAt_id x).mul_const (1 - p)).fun_div ha (by positivity)).log
    (by simp only [id]; positivity)
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [id]
  field_simp
  ring

/-- Step 2. Taylor's formula with the second derivative `1 / (u (1 - u))`. -/
lemma D_taylor (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ u ∈ uIcc p x, u ∈ Ioo (0 : ℝ) 1 ∧ D p x = 1 / (u * (1 - u)) / 2 * (x - p) ^ 2 := by
  have hp1 : 0 < 1 - p := by linarith
  have hD0 : D p p = 0 := by simp [D, h0.ne', hp1.ne']
  rcases eq_or_ne p x with rfl | hne
  · exact ⟨p, left_mem_uIcc, hx, by simp [hD0]⟩
  let F : ℕ → ℝ → ℝ := fun k ↦ match k with
    | 0 => D p
    | 1 => fun x ↦ Real.log (x * (1 - p) / ((1 - x) * p))
    | _ => fun x ↦ 1 / (x * (1 - x))
  have hin : ∀ t ∈ uIcc p x, t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    (ordConnected_Ioo.uIcc_subset ⟨h0, h1⟩ hx) ht
  obtain ⟨u, hu, hF⟩ := Arche.Lessons.Derivatives.Taylor.remainder F 1 hne fun t ht k hk ↦ by
    have := hin t ht
    interval_cases k
    · exact D_hasDerivAt h0 h1 this.1 this.2
    · exact D'_hasDerivAt h0 h1 this.1 this.2
  have hD1 : Real.log (p * (1 - p) / ((1 - p) * p)) = 0 := by
    rw [mul_comm p, div_self (by positivity), Real.log_one]
  refine ⟨u, Ioo_subset_Icc_self hu, hin u (Ioo_subset_Icc_self hu), ?_⟩
  simpa [F, Arche.Lessons.Derivatives.Taylor.poly, Finset.sum_range_succ, hD0, hD1,
    Nat.factorial] using hF

/-- Step 2. The comparison with a square: the second derivative is at least `4`, and at the two ends
the inequality follows from the continuity of `D`. -/
lemma partB (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    2 * (x - p) ^ 2 ≤ D p x := by
  have hopen : ∀ x ∈ Ioo (0 : ℝ) 1, 2 * (x - p) ^ 2 ≤ D p x := by
    intro x hx
    obtain ⟨u, -, hu', hF⟩ := D_taylor h0 h1 hx
    have h4 : 4 ≤ 1 / (u * (1 - u)) := by
      have : 0 < u * (1 - u) := mul_pos hu'.1 (by linarith [hu'.2])
      rw [le_div_iff₀ this]
      nlinarith [sq_nonneg (2 * u - 1)]
    rw [hF]
    nlinarith [sq_nonneg (x - p)]
  have hcl : IsClosed {x | 2 * (x - p) ^ 2 ≤ D p x} :=
    isClosed_le (by fun_prop) (continuous_D h0 h1)
  have := hcl.closure_subset_iff.2 hopen
  rw [closure_Ioo zero_ne_one] at this
  exact this hx

/-! ### The variable -/

section Variable

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω' → ℝ} {Xs : ℕ → Ω → ℝ}

/-- `X` is the result of a coin with the chance `p`: `P(X = 1) = p` and `P(X = 0) = 1 - p`. -/
structure IsCoin (X : Ω' → ℝ) (P' : Measure Ω') (p : ℝ) : Prop where
  aemeasurable : AEMeasurable X P'
  one : P' {ω | X ω = 1} = ENNReal.ofReal p
  zero : P' {ω | X ω = 0} = ENNReal.ofReal (1 - p)

omit [IsProbabilityMeasure P'] in
lemma IsCoin.map_one (h : IsCoin X P' p) : P'.map X {1} = ENNReal.ofReal p := by
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton _), ← h.one]; rfl

omit [IsProbabilityMeasure P'] in
lemma IsCoin.map_zero (h : IsCoin X P' p) : P'.map X {0} = ENNReal.ofReal (1 - p) := by
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton _), ← h.zero]; rfl

lemma IsCoin.ae_mem (h : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1) :
    ∀ᵐ y ∂P'.map X, y ∈ ({1, 0} : Set ℝ) := by
  have hm : MeasurableSet ({1, 0} : Set ℝ) := (Set.toFinite _).measurableSet
  refine (prob_compl_eq_zero_iff (μ := P'.map X) hm).2 ?_
  rw [show ({1, 0} : Set ℝ) = {1} ∪ {0} from rfl, measure_union (by simp)
    (measurableSet_singleton _), h.map_one, h.map_zero, ← ENNReal.ofReal_add h0.le (by linarith)]
  simp

/-- `E(exp (t X)) = 1 - p + p exp t`. -/
lemma IsCoin.logMoment (h : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1) :
    logMoment X P' = fun t ↦ (L p t : EReal) := by
  funext t
  have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P'
      = ENNReal.ofReal (1 - p + p * Real.exp t) := by
    rw [← lintegral_map' (f := fun y ↦ ENNReal.ofReal (Real.exp (t * y))) (by fun_prop)
      h.aemeasurable, ← Measure.restrict_eq_self_of_ae_mem (h.ae_mem h0 h1),
      lintegral_insert (by simp), lintegral_singleton, h.map_one, h.map_zero,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le h0.le)
        (mul_nonneg (Real.exp_pos _).le (by linarith))]
    congr 1
    simp; ring
  rw [RateFunction.logMoment, e, ENNReal.log_ofReal_of_pos (arg_pos h0 h1 t), L]

/-- `E(X) = p`, the slope of `Λ` at `0`. -/
lemma IsCoin.mean (h : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1) : ∫ ω, X ω ∂P' = p := by
  have h2 := (mean_facts (X := X) (P := P') h.aemeasurable one_pos fun t _ ↦ by
    rw [h.logMoment h0 h1]; exact EReal.coe_lt_top _).2.2
  rw [h.logMoment h0 h1] at h2
  have h3 := h2.unique (L_hasDerivAt h0 h1 0)
  simpa using h3

omit [IsProbabilityMeasure P'] in
/-- Exchanging the two sides of the coin. -/
lemma IsCoin.flip (h : IsCoin X P' p) : IsCoin (fun ω ↦ 1 - X ω) P' (1 - p) where
  aemeasurable := h.aemeasurable.const_sub 1
  one := by
    rw [← h.zero]; congr 1; ext ω; change 1 - X ω = 1 ↔ X ω = 0
    constructor <;> intro h <;> linarith
  zero := by
    rw [sub_sub_cancel, ← h.one]; congr 1; ext ω; change 1 - X ω = 0 ↔ X ω = 1
    constructor <;> intro h <;> linarith

lemma D_flip (p x : ℝ) : D (1 - p) (1 - x) = D p x := by
  simp only [D, sub_sub_cancel]; ring

omit [IsProbabilityMeasure P] in
lemma ae_mem_all (hc : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1)
    (hid : ∀ i, IdentDistrib (Xs i) X P P') : ∀ᵐ ω ∂P, ∀ i, Xs i ω ∈ ({1, 0} : Set ℝ) :=
  ae_all_iff.2 fun i ↦ by
    have := hc.ae_mem h0 h1
    rw [← (hid i).map_eq] at this
    exact ae_of_ae_map (hid i).aemeasurable_fst this

omit [IsProbabilityMeasure P] in
/-- The probability that all results are `1`. -/
lemma all_ones (hc : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1) (hind : iIndepFun Xs P)
    (hid : ∀ i, IdentDistrib (Xs i) X P P') (n : ℕ) :
    P {ω | (n : ℝ) ≤ ∑ i ∈ Finset.range n, Xs i ω} = ENNReal.ofReal p ^ n := by
  have hae := ae_mem_all hc h0 h1 hid
  have h2 : ({ω | (n : ℝ) ≤ ∑ i ∈ Finset.range n, Xs i ω} : Set Ω)
      =ᵐ[P] (⋂ i ∈ Finset.range n, Xs i ⁻¹' {1} : Set Ω) := by
    filter_upwards [hae] with ω hω
    change (n : ℝ) ≤ ∑ i ∈ Finset.range n, Xs i ω ↔ ω ∈ ⋂ i ∈ Finset.range n, Xs i ⁻¹' {1}
    have hle : ∀ i ∈ Finset.range n, Xs i ω ≤ 1 := fun i _ ↦ by
      rcases hω i with h | h
      · exact h.le
      · rw [h]; exact zero_le_one
    rw [mem_iInter₂]
    constructor
    · intro h i hi
      have h3 : ∑ i ∈ Finset.range n, Xs i ω = ∑ i ∈ Finset.range n, (1 : ℝ) :=
        le_antisymm (Finset.sum_le_sum hle) (by simpa using h)
      exact (Finset.sum_eq_sum_iff_of_le hle).1 h3 i hi
    · intro h
      rw [Finset.sum_congr rfl fun i hi ↦ (h i hi : Xs i ω = 1)]
      simp
  rw [measure_congr h2, hind.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ ↦ {1}) fun i _ ↦ measurableSet_singleton _]
  have h3 : ∀ i ∈ Finset.range n, P (Xs i ⁻¹' {1}) = ENNReal.ofReal p := fun i _ ↦ by
    rw [(hid i).measure_mem_eq (measurableSet_singleton _), ← hc.one]; rfl
  rw [Finset.prod_congr rfl h3]; simp

omit [IsProbabilityMeasure P] in
/-- The remark after the proof: for `a > 1` the probability is `0`. -/
lemma above_one (hc : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1)
    (hid : ∀ i, IdentDistrib (Xs i) X P P') {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 1 < a) :
    P {ω | a * n ≤ ∑ i ∈ Finset.range n, Xs i ω} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_mem_all hc h0 h1 hid] with ω hω
  refine not_le.2 ?_
  have hle : ∑ i ∈ Finset.range n, Xs i ω ≤ ∑ i ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by
      rcases hω i with h | h
      · exact h.le
      · rw [h]; exact zero_le_one
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
  nlinarith

/-- Step 3, the first limit. -/
lemma upper_limit (hc : IsCoin X P' p) (h0 : 0 < p) (h1 : p < 1) (hind : iIndepFun Xs P)
    (hid : ∀ i, IdentDistrib (Xs i) X P P') {a : ℝ} (ha : a ∈ Icc p 1) :
    Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
      ENNReal.log (P {ω | a * n ≤ ∑ i ∈ Finset.range n, Xs i ω})) atTop
      (𝓝 ((-D p a : ℝ) : EReal)) := by
  rcases ha.2.eq_or_lt with rfl | ha1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp_rw [one_mul]
    rw [all_ones hc h0 h1 hind hid, ENNReal.log_pow, ENNReal.log_ofReal_of_pos h0, D_one, neg_neg]
    change _ = _ * (((n : ℝ) : EReal) * _)
    rw [← EReal.coe_mul, ← EReal.coe_mul]
    congr 1
    field_simp
  · have hpos : 0 < P' {ω | a < X ω} := by
      have h2 : 0 < P' {ω | X ω = 1} := by rw [hc.one]; simpa using h0
      refine h2.trans_le (measure_mono fun ω (hω : X ω = 1) ↦ ?_)
      change a < X ω
      rwa [hω]
    have h3 := (cramer (P := P) hind hid one_pos fun t _ ↦ by
      rw [hc.logMoment h0 h1]; exact EReal.coe_lt_top _).2.2 a (by rw [hc.mean h0 h1]; exact ha.1)
      hpos
    have h4 : rate X P' a = D p a := by
      rw [rate, hc.logMoment h0 h1, transform_L h0 h1 ⟨h0.le.trans ha.1, ha.2⟩]
    rw [h4, ← EReal.coe_neg] at h3
    refine h3.1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    congr 3
    ext ω
    change a ≤ (∑ i ∈ Finset.range n, Xs i ω) / n ↔ a * n ≤ ∑ i ∈ Finset.range n, Xs i ω
    exact le_div_iff₀ hn'

/-- prob.deviations.coin.proof. Let `X` be the result of a coin with the chance `p`, `0 < p < 1`,
and let `Xs 0, Xs 1, …` be independent with the law of `X`. The three parts of the atom. -/
theorem coin (h0 : 0 < p) (h1 : p < 1) (hc : IsCoin X P' p) (hind : iIndepFun Xs P)
    (hid : ∀ i, IdentDistrib (Xs i) X P P') :
    -- (a)
    ((∀ x ∈ Icc (0 : ℝ) 1, rate X P' x = D p x) ∧ (∀ x ∉ Icc (0 : ℝ) 1, rate X P' x = ⊤) ∧
      rate X P' 0 = Real.log (1 / (1 - p)) ∧ rate X P' 1 = Real.log (1 / p)) ∧
    -- (b)
    (∀ x ∈ Icc (0 : ℝ) 1, 2 * (x - p) ^ 2 ≤ D p x) ∧
    -- (c)
    (∀ a ∈ Icc p 1, Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
      ENNReal.log (P {ω | a * n ≤ ∑ i ∈ Finset.range n, Xs i ω})) atTop
      (𝓝 ((-D p a : ℝ) : EReal))) ∧
    ∀ b ∈ Icc 0 p, Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
      ENNReal.log (P {ω | ∑ i ∈ Finset.range n, Xs i ω ≤ b * n})) atTop
      (𝓝 ((-D p b : ℝ) : EReal)) := by
  have hr : rate X P' = transform fun t ↦ (L p t : EReal) := by rw [rate, hc.logMoment h0 h1]
  refine ⟨⟨fun x hx ↦ by rw [hr, transform_L h0 h1 hx], fun x hx ↦ by
    rw [hr, transform_L_top h0 h1 hx], ?_, ?_⟩, fun x hx ↦ partB h0 h1 hx,
    fun a ha ↦ upper_limit hc h0 h1 hind hid ha, fun b hb ↦ ?_⟩
  · rw [hr, transform_L h0 h1 (by simp), D_zero, one_div, Real.log_inv]
  · rw [hr, transform_L h0 h1 (by simp), D_one, one_div, Real.log_inv]
  · have h2 := upper_limit (P := P) (Xs := fun i ω ↦ 1 - Xs i ω) (a := 1 - b) hc.flip
      (by linarith) (by linarith) (hind.comp (fun _ v ↦ 1 - v) fun _ ↦ measurable_const.sub
        measurable_id) (fun i ↦ (hid i).comp (measurable_const.sub measurable_id))
      ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [D_flip] at h2
    refine h2.congr fun n ↦ ?_
    congr 3
    ext ω
    change (1 - b) * n ≤ ∑ i ∈ Finset.range n, (1 - Xs i ω) ↔
      ∑ i ∈ Finset.range n, Xs i ω ≤ b * n
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith

end Variable

end Arche.Lessons.LargeDeviations.Coin
