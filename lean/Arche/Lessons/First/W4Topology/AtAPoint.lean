import Arche.Lessons.First.W4Topology.MetricTopology
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

/-!
Continuity at one point, by neighbourhoods, and a function that is continuous at `0` only. Mathlib's
`ContinuousAt` is not used.
-/

namespace Arche.Lessons.First.W4Topology.AtAPoint

open Topology Neighbourhoods MetricTopology

variable {X Y Z : Type*}

/-- `f` is continuous at `x`: the inverse image of each neighbourhood of `f x` is a neighbourhood
of `x`. -/
def ContAt (s : TopologicalSpace X) (t : TopologicalSpace Y) (f : X → Y) (x : X) : Prop :=
  ∀ N, IsNbhd t (f x) N → IsNbhd s x (f ⁻¹' N)

/-- Step 1: continuity is continuity at every point. -/
theorem continuous_iff (s : TopologicalSpace X) (t : TopologicalSpace Y) (f : X → Y) :
    Continuous[s, t] f ↔ ∀ x, ContAt s t f x := by
  constructor
  · rintro hf x N ⟨V, hV, hx, hVN⟩
    exact ⟨f ⁻¹' V, hf.isOpen_preimage V hV, hx, Set.preimage_mono hVN⟩
  · refine fun h => ⟨fun V hV => (isOpen_iff_isNbhd s _).2 fun x hx => ?_⟩
    exact h x V ⟨V, hV, hx, subset_rfl⟩

/-- Step 2: in metric spaces continuity at `x` is the condition with `ε` and `δ`. -/
theorem contAt_iff {d : X → X → ℝ} {e : Y → Y → ℝ} (hd : IsMetric d) (he : IsMetric e)
    (f : X → Y) (x : X) :
    ContAt (metricTopology d) (metricTopology e) f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x', d x' x < δ → e (f x') (f x) < ε := by
  -- the condition says that inverse images of balls are neighbourhoods
  have key : (∀ ε > 0, ∃ δ > 0, ∀ x', d x' x < δ → e (f x') (f x) < ε) ↔
      ∀ ε > 0, IsNbhd (metricTopology d) x (f ⁻¹' ball e (f x) ε) :=
    forall₂_congr fun ε _ => (isNbhd_iff hd x (f ⁻¹' ball e (f x) ε)).symm
  rw [key]
  constructor
  · exact fun h ε hε => h _ ((isNbhd_iff he _ _).2 ⟨ε, hε, subset_rfl⟩)
  · intro h N hN
    obtain ⟨ε, hε, hεN⟩ := (isNbhd_iff he _ _).1 hN
    exact (threeRules_nbhd (metricTopology d)).larger x _ (h ε hε) _ (Set.preimage_mono hεN)

/-- Step 3: composites. -/
theorem contAt_comp {s : TopologicalSpace X} {t : TopologicalSpace Y} {u : TopologicalSpace Z}
    {f : X → Y} {g : Y → Z} {x : X} (hf : ContAt s t f x) (hg : ContAt t u g (f x)) :
    ContAt s u (g ∘ f) x :=
  fun N hN => hf (g ⁻¹' N) (hg N hN)

/-- Certifies `top.nearness.at-a-point.proof`. (a) Continuity is continuity at every point. (b) The
condition with `ε` and `δ` in metric spaces. (c) Composites. -/
theorem at_a_point {X Y Z : Type*} (f : X → Y) :
    (∀ (s : TopologicalSpace X) (t : TopologicalSpace Y),
      Continuous[s, t] f ↔ ∀ x, ContAt s t f x) ∧
    (∀ (d : X → X → ℝ) (e : Y → Y → ℝ), IsMetric d → IsMetric e → ∀ x,
      (ContAt (metricTopology d) (metricTopology e) f x ↔
        ∀ ε > 0, ∃ δ > 0, ∀ x', d x' x < δ → e (f x') (f x) < ε)) ∧
    ∀ (s : TopologicalSpace X) (t : TopologicalSpace Y) (u : TopologicalSpace Z) (g : Y → Z) (x : X),
      ContAt s t f x → ContAt t u g (f x) → ContAt s u (g ∘ f) x :=
  ⟨fun s t => continuous_iff s t f, fun _ _ hd he x => contAt_iff hd he f x,
    fun _ _ _ _ _ hf hg => contAt_comp hf hg⟩

/-! ### A function that is continuous at one point only -/

/-- The usual distance on the real line. -/
def lineDist (x y : ℝ) : ℝ := |x - y|

theorem isMetric_lineDist : IsMetric lineDist where
  nonneg _ _ := abs_nonneg _
  eq_zero _ _ := abs_eq_zero.trans sub_eq_zero
  symm := abs_sub_comm
  triangle x y a := abs_sub_le x a y

/-- The usual topology of the real line, given by `|x - y|`. -/
abbrev line : TopologicalSpace ℝ := metricTopology lineDist

/-- It is the topology that Mathlib puts on `ℝ`. -/
theorem line_eq : line = (inferInstance : TopologicalSpace ℝ) := by
  apply TopologicalSpace.ext
  funext U
  exact propext (Metric.isOpen_iff (s := U)).symm

open Classical in
/-- `f x = x` for rational `x` and `f x = 0` for irrational `x`. -/
noncomputable def f (x : ℝ) : ℝ := if Irrational x then 0 else x

theorem f_irr {x : ℝ} (h : Irrational x) : f x = 0 := ite_eq_left h

theorem f_rat (q : ℚ) : f q = q := ite_eq_right q.not_irrational

theorem f_zero : f 0 = 0 := by simpa using f_rat 0

theorem abs_f_le (x : ℝ) : |f x - f 0| ≤ |x| := by
  rw [f_zero, sub_zero]
  by_cases h : Irrational x
  · rw [f_irr h, abs_zero]
    exact abs_nonneg x
  · rw [f, ite_eq_right h]

/-- At `0` one may take `δ = ε`. -/
theorem contAt_zero : ContAt line line f 0 := by
  refine (contAt_iff isMetric_lineDist isMetric_lineDist f 0).2 fun ε hε => ⟨ε, hε, fun x hx => ?_⟩
  have hx' : |x - 0| < ε := hx
  rw [sub_zero] at hx'
  exact (abs_f_le x).trans_lt hx'

/-- Around `a ≠ 0` there are points `x`, as close as one likes, with `|f x - f a| ≥ |a| / 2`. -/
theorem far_values {a : ℝ} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, |x - a| < δ ∧ |a| / 2 ≤ |f x - f a| := by
  have hpos : 0 < |a| := abs_pos.2 ha
  by_cases h : Irrational a
  · -- a rational `x` close to `a` with `|x| > |a| / 2`
    have : ∃ q : ℚ, |(q : ℝ) - a| < δ ∧ |a| / 2 < |(q : ℝ)| := by
      rcases lt_or_gt_of_ne ha with h0 | h0
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self a hδ)
        refine ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
        rw [abs_of_neg h0, abs_of_neg (h2.trans h0)]
        linarith
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ)
        refine ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
        rw [abs_of_pos h0, abs_of_pos (h0.trans h1)]
        linarith
    obtain ⟨q, h1, h2⟩ := this
    refine ⟨q, h1, ?_⟩
    rw [f_irr h, f_rat, sub_zero]
    exact h2.le
  · -- an irrational `x` close to `a`
    obtain ⟨x, hx, h1, h2⟩ := exists_irrational_btwn (lt_add_of_pos_right a hδ)
    refine ⟨x, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [f_irr hx, f, ite_eq_right h, zero_sub, abs_neg]
    linarith

/-- No `δ` works for `ε = |a| / 2`. -/
theorem not_contAt {a : ℝ} (ha : a ≠ 0) : ¬ ContAt line line f a := by
  intro h
  obtain ⟨δ, hδ, H⟩ := (contAt_iff isMetric_lineDist isMetric_lineDist f a).1 h (|a| / 2)
    (half_pos (abs_pos.2 ha))
  obtain ⟨x, h1, h2⟩ := far_values ha hδ
  exact absurd (H x h1) (not_lt.2 h2)

theorem preimage_eq : f ⁻¹' Set.Ioo (-1) 1 =
    {x | (¬ Irrational x ∧ -1 < x ∧ x < 1) ∨ Irrational x} := by
  ext x
  by_cases h : Irrational x
  · simp [f_irr h, h]
  · simp [f, h]

theorem irrational_sqrt_five : Irrational (√5) := by
  simpa using (show Nat.Prime 5 by norm_num).irrational_sqrt

/-- No interval around `√5` lies in the inverse image of `(-1, 1)`. -/
theorem no_interval {δ : ℝ} (hδ : 0 < δ) :
    ¬ Set.Ioo (√5 - δ) (√5 + δ) ⊆ f ⁻¹' Set.Ioo (-1) 1 := by
  intro h
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (√5) hδ)
  have hq : f q < 1 := (h ⟨by linarith, h2⟩).2
  rw [f_rat] at hq
  have : (1 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Certifies `top.nearness.eg-one-point`. The function `f` is continuous at `0` and at no other
point. The inverse image of `(-1, 1)` consists of the rational numbers between `-1` and `1` and all
irrational numbers. It contains `(-1, 1)` and is a neighbourhood of `0`. It contains `√5` but no
interval around `√5`, and it is not open. -/
theorem eg_one_point :
    line = (inferInstance : TopologicalSpace ℝ) ∧
    ((∀ x, |f x - f 0| ≤ |x|) ∧ ∀ a, ContAt line line f a ↔ a = 0) ∧
    f ⁻¹' Set.Ioo (-1) 1 = {x | (¬ Irrational x ∧ -1 < x ∧ x < 1) ∨ Irrational x} ∧
    (Set.Ioo (-1) 1 ⊆ f ⁻¹' Set.Ioo (-1) 1 ∧ IsNbhd line 0 (f ⁻¹' Set.Ioo (-1) 1)) ∧
    (√5 ∈ f ⁻¹' Set.Ioo (-1) 1 ∧
      (∀ δ > 0, ¬ Set.Ioo (√5 - δ) (√5 + δ) ⊆ f ⁻¹' Set.Ioo (-1) 1) ∧
      ¬ IsOpen[line] (f ⁻¹' Set.Ioo (-1) 1)) := by
  have hsub : Set.Ioo (-1) 1 ⊆ f ⁻¹' Set.Ioo (-1) 1 := by
    rw [preimage_eq]
    intro x hx
    by_cases h : Irrational x
    · exact Or.inr h
    · exact Or.inl ⟨h, hx⟩
  have h5 : √5 ∈ f ⁻¹' Set.Ioo (-1) 1 := by
    rw [preimage_eq]
    exact Or.inr irrational_sqrt_five
  refine ⟨line_eq, ⟨abs_f_le, fun a => ⟨fun h => ?_, fun h => h ▸ contAt_zero⟩⟩, preimage_eq,
    ⟨hsub, (isNbhd_iff isMetric_lineDist 0 _).2 ⟨1, one_pos, fun x hx => hsub ?_⟩⟩,
    h5, fun δ hδ => no_interval hδ, fun ho => ?_⟩
  · by_contra ha
    exact not_contAt ha h
  · have hx' : |x - 0| < 1 := hx
    rw [sub_zero] at hx'
    exact abs_lt.1 hx'
  · obtain ⟨δ, hδ, h⟩ := ho _ h5
    refine no_interval hδ fun x hx => h ?_
    change |x - √5| < δ
    exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

end Arche.Lessons.First.W4Topology.AtAPoint
