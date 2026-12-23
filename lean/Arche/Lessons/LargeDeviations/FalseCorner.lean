import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Arche.Lessons.LargeDeviations.Principle

namespace Arche.Lessons.LargeDeviations.FalseCorner
open Filter MeasureTheory Set Topology ExpGrowth
open LargeDeviations.Principle
open scoped ENNReal

/-- The law with the masses `1/2` at `1` and at `-1`. -/
noncomputable def coin : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)

theorem coin_apply (A : Set ℝ) (hA : MeasurableSet A) :
    coin A = 2⁻¹ * A.indicator 1 1 + 2⁻¹ * A.indicator 1 (-1) := by
  simp [coin, Measure.dirac_apply' _ hA]

instance : IsProbabilityMeasure coin :=
  ⟨by rw [coin_apply _ .univ]; simp [ENNReal.inv_two_add_inv_two]⟩

/-- The transform `sup_t (t x - Λ t)`. -/
noncomputable def transform (Λ : ℝ → ℝ) (x : ℝ) : EReal := ⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)

theorem integrable_coin (f : ℝ → ℝ) : Integrable f coin :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

theorem integral_coin (f : ℝ → ℝ) : ∫ x, f x ∂coin = 1 / 2 * f 1 + 1 / 2 * f (-1) := by
  rw [coin, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp

/-- `½ e^{n|t|} ≤ E e^{n t Z} ≤ e^{n|t|}`. -/
theorem moment_bounds (n : ℕ) (t : ℝ) :
    1 / 2 * Real.exp (n * |t|) ≤ ∫ x, Real.exp (n * t * x) ∂coin ∧
      ∫ x, Real.exp (n * t * x) ∂coin ≤ Real.exp (n * |t|) := by
  rw [integral_coin]
  have p1 := Real.exp_pos (n * t * 1)
  have p2 := Real.exp_pos (n * t * -1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : Real.exp (n * t * 1) ≤ Real.exp (n * |t|) :=
    Real.exp_le_exp.mpr (by nlinarith [le_abs_self t])
  have h2 : Real.exp (n * t * -1) ≤ Real.exp (n * |t|) :=
    Real.exp_le_exp.mpr (by nlinarith [neg_abs_le t])
  refine ⟨?_, by linarith⟩
  rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
  · have : Real.exp (n * |t|) = Real.exp (n * t * 1) := by rw [e, mul_one]
    linarith
  · have : Real.exp (n * |t|) = Real.exp (n * t * -1) := by rw [e]; congr 1; ring
    linarith

/-- `Λ t = |t|`. -/
theorem limit (t : ℝ) : Tendsto (fun n : ℕ => 1 / (n : ℝ) *
    Real.log (∫ x, Real.exp (n * t * x) ∂coin)) atTop (𝓝 |t|) := by
  have l1 : Tendsto (fun n : ℕ => |t| - Real.log 2 / n) atTop (𝓝 |t|) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).const_sub |t|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  all_goals
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨h1, h2⟩ := moment_bounds n t
    have pos : 0 < ∫ x, Real.exp (n * t * x) ∂coin := lt_of_lt_of_le (by positivity) h1
    rw [one_div_mul_eq_div]
  · have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at this
    rw [le_div_iff₀ n0, sub_mul, div_mul_cancel₀ _ n0.ne']
    linarith
  · have := Real.log_le_log pos h2
    rw [Real.log_exp] at this
    rw [div_le_iff₀ n0]; linarith

/-- The transform of `|t|`: `0` on `[-1, 1]` and `∞` outside. -/
theorem transform_abs (x : ℝ) : (|x| ≤ 1 → transform (fun t => |t|) x = 0) ∧
    (1 < |x| → transform (fun t => |t|) x = ⊤) := by
  constructor
  · intro hx
    refine le_antisymm (iSup_le fun t => ?_) (le_iSup_of_le 0 (by simp))
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
    calc t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul _ _
      _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg t) hx
  · intro hx
    refine EReal.eq_top_iff_forall_lt _ |>.mpr fun y => ?_
    -- choose `t` with the sign of `x` and large
    have hd : 0 < |x| - 1 := sub_pos.mpr hx
    obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ y < s * (|x| - 1) := by
      refine ⟨(|y| + 1) / (|x| - 1), by positivity, ?_⟩
      rw [div_mul_cancel₀ _ hd.ne']; linarith [le_abs_self y]
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩
    · refine lt_of_lt_of_le ?_ (le_iSup _ s)
      rw [EReal.coe_lt_coe_iff]
      simp only [abs_of_nonneg s0]
      rw [e] at hs; linarith
    · refine lt_of_lt_of_le ?_ (le_iSup _ (-s))
      rw [EReal.coe_lt_coe_iff]
      simp only [abs_neg, abs_of_nonneg s0]
      rw [e] at hs; linarith

/-- No mass between the two points. -/
theorem gap : coin (Ioo (-(1 / 2)) (1 / 2)) = 0 := by
  rw [coin_apply _ measurableSet_Ioo, indicator_of_notMem (by norm_num),
    indicator_of_notMem (by norm_num)]
  simp

/-- The principle fails for the transform, at the open set `(-1/2, 1/2)`. -/
theorem fails : ¬ LDP (fun _ => coin) (transform fun t => |t|) := by
  intro h
  have h1 := h.lower (Ioo (-(1 / 2)) (1 / 2)) isOpen_Ioo
  simp only [gap] at h1
  have h2 : ⨅ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), transform (fun t => |t|) x ≤ 0 :=
    (iInf₂_le 0 (by norm_num)).trans ((transform_abs 0).1 (by simp)).le
  have h3 : (0 : EReal) ≤ expGrowthInf fun _ => 0 :=
    le_trans (by rw [EReal.le_neg, neg_zero]; exact h2) h1
  have h4 : expGrowthInf (fun _ => (0 : ℝ≥0∞)) = ⊥ := expGrowthInf_zero
  rw [h4] at h3
  simp at h3

/-! ### What is true -/

/-- `0` at `1` and `-1`, and `∞` everywhere else. -/
noncomputable def right (x : ℝ) : EReal := open Classical in if x = 1 ∨ x = -1 then 0 else ⊤

theorem right_principle : LDP (fun _ => coin) right := by
  have r1 : right 1 = 0 := ite_eq_left (Or.inl rfl)
  have r2 : right (-1) = 0 := ite_eq_left (Or.inr rfl)
  refine ⟨⟨fun x => ?_, fun c hc => ?_⟩, fun F hF => ?_, fun G hG => ?_⟩
  · unfold right; split_ifs <;> simp
  · have : {x | right x ≤ c} = {1, -1} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, right]
      split_ifs with h <;> simp [h, hc]
    rw [this]; exact (Set.toFinite _).isClosed
  · by_cases h : (1 : ℝ) ∈ F ∨ (-1 : ℝ) ∈ F
    · refine (expGrowthSup_prob_nonpos (fun _ => coin) F).trans ?_
      rw [EReal.le_neg, neg_zero]
      rcases h with h | h
      exacts [(iInf₂_le _ h).trans r1.le, (iInf₂_le _ h).trans r2.le]
    · push Not at h
      have z : coin F = 0 := by
        rw [coin_apply _ hF.measurableSet, indicator_of_notMem h.1, indicator_of_notMem h.2]; simp
      simp only [z]
      exact (expGrowthSup_zero : expGrowthSup (fun _ => (0 : ℝ≥0∞)) = ⊥).le.trans bot_le
  · refine lower_of_points fun y hy => ?_
    by_cases h : y = 1 ∨ y = -1
    swap
    · rw [right, ite_eq_right h]; simp
    have pos : coin G ≠ 0 := by
      rw [coin_apply _ hG.measurableSet]
      rcases h with rfl | rfl <;> simp [indicator_of_mem hy]
    rw [expGrowthInf_const pos (measure_ne_top _ _), right, ite_eq_left h, neg_zero]

/-- Convexity of a function with values in `[-∞, ∞]`, by its epigraph. -/
def IsConvex (I : ℝ → EReal) : Prop := Convex ℝ {p : ℝ × ℝ | I p.1 ≤ p.2}

theorem transform_convex (Λ : ℝ → ℝ) : IsConvex (transform Λ) := by
  rintro ⟨x, u⟩ hx ⟨y, v⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, transform, iSup_le_iff, EReal.coe_le_coe_iff, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  intro t
  have h1 := mul_le_mul_of_nonneg_left (hx t) ha
  have h2 := mul_le_mul_of_nonneg_left (hy t) hb
  calc t * (a * x + b * y) - Λ t = a * (t * x - Λ t) + b * (t * y - Λ t) := by
        linear_combination (-(Λ t)) * hab.symm
    _ ≤ _ := add_le_add h1 h2

theorem right_not_convex : ¬ IsConvex right := by
  intro h
  have h1 := h (x := (1, 0)) (by simp [right]) (y := (-1, 0)) (by simp [right])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp [right] at h1

/-- The points strictly between `-1` and `1` are not slopes of `|t|`. -/
theorem no_slope {x : ℝ} (hx : |x| < 1) (t : ℝ) : ¬ HasDerivAt (fun t : ℝ => |t|) x t := by
  intro h
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [h.unique (hasDerivAt_abs_neg ht)] at hx; simp at hx
  · exact not_differentiableAt_abs_zero h.differentiableAt
  · rw [h.unique (hasDerivAt_abs_pos ht)] at hx; simp at hx

/-- prob.deviations.false-corner.witness. First the negation of the claim. Then the witness: the
values of `Λ` and of its transform, the open set at which (L) fails, and the paragraph on what is
true. -/
theorem false_corner :
    (¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : ℕ → Ω → ℝ) (Λ : ℝ → ℝ), (∀ n, Measurable (Z n)) →
        (∀ n t, Integrable (fun ω => Real.exp (n * t * Z n ω)) P) →
        (∀ t, Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ ω, Real.exp (n * t * Z n ω) ∂P))
          atTop (𝓝 (Λ t))) →
        LDP (fun n => P.map (Z n)) fun x => ⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)) ∧
    (coin {1} = 1 / 2 ∧ coin {-1} = 1 / 2) ∧
    (∀ (n : ℕ) (t : ℝ), 1 / 2 * Real.exp (n * |t|) ≤ ∫ x, Real.exp (n * t * x) ∂coin ∧
      ∫ x, Real.exp (n * t * x) ∂coin ≤ Real.exp (n * |t|)) ∧
    (∀ x : ℝ, (|x| ≤ 1 → transform (fun t => |t|) x = 0) ∧
      (1 < |x| → transform (fun t => |t|) x = ⊤)) ∧
    coin (Ioo (-(1 / 2)) (1 / 2)) = 0 ∧
    LDP (fun _ => coin) right ∧ ¬ IsConvex right ∧ (∀ Λ, IsConvex (transform Λ)) ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => |t|) 0 ∧
    ∀ x : ℝ, |x| < 1 → ∀ t, ¬ HasDerivAt (fun t : ℝ => |t|) x t := by
  refine ⟨fun h => fails ?_, ⟨?_, ?_⟩, moment_bounds, transform_abs, gap, right_principle,
    right_not_convex, transform_convex, not_differentiableAt_abs_zero, fun x hx => no_slope hx⟩
  · have := h ℝ inferInstance coin inferInstance (fun _ x => x) (fun t => |t|)
      (fun _ => measurable_id) (fun n t => integrable_coin _) limit
    simp only [Measure.map_id'] at this
    exact this
  · rw [coin_apply _ (measurableSet_singleton _)]; norm_num [indicator]
  · rw [coin_apply _ (measurableSet_singleton _)]; norm_num [indicator]

end Arche.Lessons.LargeDeviations.FalseCorner
