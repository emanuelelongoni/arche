import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open intervalIntegral

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Ring

def Solution (h u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    Function.Periodic u 1 ∧ ∀ x, -deriv (deriv u) x = h x

noncomputable def green (y : ℝ) : ℝ := (y ^ 2 - y) / 2 + 1 / 12

private lemma primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, f t) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma primitive_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f 1) (hm : (∫ t in (0 : ℝ)..1, f t) = 0) :
    Function.Periodic (fun z => ∫ t in (0 : ℝ)..z, f t) 1 := by
  intro x
  change (∫ t in (0 : ℝ)..(x + 1), f t) = ∫ t in (0 : ℝ)..x, f t
  rw [hp.intervalIntegral_add_eq_add 0 x hf.intervalIntegrable, zero_add, hm, add_zero]

private lemma periodic_deriv {u : ℝ → ℝ} (hp : Function.Periodic u 1) :
    Function.Periodic (deriv u) 1 := by
  intro x
  rw [← deriv_comp_add_const u 1 x, funext hp]

private lemma mean_zero_of_solution {h u : ℝ → ℝ}
    (hh : Continuous h) (hu : Solution h u) : (∫ x in (0 : ℝ)..1, h x) = 0 := by
  have hd (x : ℝ) : HasDerivAt (deriv u) (-h x) x := by
    convert (hu.2.1 x).hasDerivAt using 1
    linarith [hu.2.2.2 x]
  have hi := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x) (hh.neg.intervalIntegrable _ _)
  have h01 : deriv u 1 = deriv u 0 := by
    simpa only [zero_add] using periodic_deriv hu.2.2.1 0
  rw [integral_neg, h01, sub_self] at hi
  exact neg_eq_zero.mp hi

private lemma solution_of_mean_zero {h : ℝ → ℝ} (hh : Continuous h)
    (hp : Function.Periodic h 1) (hm : (∫ x in (0 : ℝ)..1, h x) = 0) :
    ∃ u, Solution h u := by
  let H (x : ℝ) := ∫ t in (0 : ℝ)..x, h t
  let m := ∫ t in (0 : ℝ)..1, H t
  have hH (x : ℝ) : HasDerivAt H (h x) x := primitive_deriv hh x
  have hdH : Differentiable ℝ H := fun x => (hH x).differentiableAt
  have hc : Continuous H := hdH.continuous
  have hr : Continuous (fun x => H x - m) := hc.sub continuous_const
  have hz : (∫ x in (0 : ℝ)..1, H x - m) = 0 := by
    rw [integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    simp [m]
  let u (x : ℝ) := -(∫ t in (0 : ℝ)..x, H t - m)
  have hdu (x : ℝ) : HasDerivAt u (m - H x) x := by
    have hd := (primitive_deriv hr x).neg
    rw [neg_sub] at hd
    exact hd
  have hdu_eq : deriv u = fun x => m - H x := funext fun x => (hdu x).deriv
  have hdd (x : ℝ) : HasDerivAt (deriv u) (-h x) x := by
    rw [hdu_eq]
    exact (hH x).const_sub m
  refine ⟨u, fun x => (hdu x).differentiableAt, fun x => (hdd x).differentiableAt, ?_, ?_⟩
  · have hHr : Function.Periodic (fun x => H x - m) 1 :=
      fun x => congrArg (fun z => z - m) (primitive_periodic hh hp hm x)
    exact fun x => congrArg Neg.neg (primitive_periodic hr hHr hz x)
  · intro x
    rw [(hdd x).deriv, neg_neg]

private lemma difference_is_constant {h u v : ℝ → ℝ}
    (hu : Solution h u) (hv : Solution h v) : ∃ c : ℝ, ∀ x, v x = u x + c := by
  let d (x : ℝ) := v x - u x
  have hd : Differentiable ℝ d := hv.1.sub hu.1
  have hp : Function.Periodic d 1 := fun x => by
    change v (x + 1) - u (x + 1) = v x - u x
    rw [hv.2.2.1 x, hu.2.2.1 x]
  have heq : deriv d = fun x => deriv v x - deriv u x := by
    funext x
    exact ((hv.1 x).hasDerivAt.sub (hu.1 x).hasDerivAt).deriv
  have hdd : Differentiable ℝ (deriv d) := by
    rw [heq]
    exact hv.2.1.sub hu.2.1
  have hz (x : ℝ) : deriv (deriv d) x = 0 := by
    rw [heq]
    change deriv (deriv v - deriv u) x = 0
    rw [((hv.2.1 x).hasDerivAt.sub (hu.2.1 x).hasDerivAt).deriv]
    linarith [hu.2.2.2 x, hv.2.2.2 x]
  have hc (x : ℝ) : deriv d x = deriv d 0 := is_const_of_deriv_eq_zero hdd hz x 0
  have hl (x : ℝ) : HasDerivAt d (deriv d 0) x := hc x ▸ (hd x).hasDerivAt
  have he := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hl x) (continuous_const.intervalIntegrable _ _)
  have h01 : d 1 = d 0 := by simpa only [zero_add] using hp 0
  have h0 : deriv d 0 = 0 := by simpa [h01] using he
  refine ⟨d 0, fun x => ?_⟩
  have hx := is_const_of_deriv_eq_zero hd (fun t => (hc t).trans h0) x 0
  change v x - u x = d 0 at hx
  linarith

private lemma add_constant {h u : ℝ → ℝ} (hu : Solution h u) (c : ℝ) :
    Solution h (fun x => u x + c) := by
  refine ⟨hu.1.add_const c, ?_, fun x => congrArg (· + c) (hu.2.2.1 x), ?_⟩
  · rw [deriv_add_const']
    exact hu.2.1
  · rw [deriv_add_const']
    exact hu.2.2.2

private lemma mean_add_constant {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) :
    (∫ x in (0 : ℝ)..1, u x + c) = (∫ x in (0 : ℝ)..1, u x) + c := by
  rw [integral_add (hu.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), integral_const]
  simp

private lemma green_deriv (y : ℝ) : HasDerivAt green (y - 1 / 2) y := by
  have hd := (((hasDerivAt_id y).pow 2).sub (hasDerivAt_id y)).div_const (2 : ℝ)
  change HasDerivAt (fun t => (t ^ 2 - t) / 2 + 1 / 12) (y - 1 / 2) y
  convert hd.add_const (1 / 12 : ℝ) using 1
  · funext t
    rfl
  · norm_num [id]
    ring

private lemma green_formula {h u : ℝ → ℝ} (hh : Continuous h) (hu : Solution h u)
    (hm : (∫ y in (0 : ℝ)..1, u y) = 0) (x : ℝ) :
    u x = ∫ y in (0 : ℝ)..1, green y * h (x - y) := by
  let w (y : ℝ) := u (x - y)
  let v (y : ℝ) := -deriv u (x - y)
  have ha (y : ℝ) : HasDerivAt (fun z => x - z) (-1) y :=
    (hasDerivAt_id y).const_sub x
  have hw (y : ℝ) : HasDerivAt w (v y) y := by
    change HasDerivAt (u ∘ (x - ·)) (-deriv u (x - y)) y
    convert (hu.1 (x - y)).hasDerivAt.comp y (ha y) using 1
    ring
  have hv (y : ℝ) : HasDerivAt v (-h (x - y)) y := by
    change HasDerivAt (-(deriv u ∘ (x - ·))) (-h (x - y)) y
    convert ((hu.2.1 (x - y)).hasDerivAt.comp y (ha y)).neg using 1
    linarith [hu.2.2.2 (x - y)]
  have hdv : Differentiable ℝ v := fun y => (hv y).differentiableAt
  have hvc : Continuous v := hdv.continuous
  have hhc : Continuous (fun y => -h (x - y)) :=
    (hh.comp (continuous_const.sub continuous_id)).neg
  have h1 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun y _ => green_deriv y) (fun y _ => hv y)
    ((continuous_id.sub continuous_const).intervalIntegrable _ _) (hhc.intervalIntegrable _ _)
  have h2 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun y _ => (hasDerivAt_id y).sub_const (1 / 2)) (fun y _ => hw y)
    (continuous_const.intervalIntegrable _ _) (hvc.intervalIntegrable _ _)
  have hw0 : w 0 = u x := by simp [w]
  have hw1 : w 1 = u x := hu.2.2.1.sub_eq x
  have hv01 : v 1 = v 0 := by simp [v, (periodic_deriv hu.2.2.1).sub_eq x]
  have hm' : (∫ y in (0 : ℝ)..1, w y) = 0 := by
    change (∫ y in (0 : ℝ)..1, u (x - y)) = 0
    rw [integral_comp_sub_left, sub_zero]
    simpa only [zero_add, sub_add_cancel] using
      (hu.2.2.1.intervalIntegral_add_eq (x - 1) 0).trans (by simpa only [zero_add] using hm)
  have hg1 : green 1 = 1 / 12 := by norm_num [green]
  have hg0 : green 0 = 1 / 12 := by norm_num [green]
  simp only [mul_neg, integral_neg, hv01, hg1, hg0, sub_self, zero_sub] at h1
  simp only [id_eq, hw0, hw1, one_mul, hm', sub_zero] at h2
  linarith

/-- The periodic load criterion, freedom to add constants, and the normalized integral formula. -/
theorem loadedRing (h : ℝ → ℝ) (hh : Continuous h) (hp : Function.Periodic h 1) :
    ((∃ u, Solution h u) ↔ (∫ x in (0 : ℝ)..1, h x) = 0) ∧
    ((∫ x in (0 : ℝ)..1, h x) = 0 →
      (∀ u v, Solution h u → Solution h v → ∃ c : ℝ, ∀ x, v x = u x + c) ∧
      (∀ u, Solution h u → ∀ c : ℝ, Solution h (fun x => u x + c)) ∧
      (∃! u, Solution h u ∧ (∫ x in (0 : ℝ)..1, u x) = 0) ∧
      ∀ u, Solution h u → (∫ x in (0 : ℝ)..1, u x) = 0 →
        ∀ x, u x = ∫ y in (0 : ℝ)..1, green y * h (x - y)) := by
  constructor
  · exact ⟨fun ⟨_, hu⟩ => mean_zero_of_solution hh hu, solution_of_mean_zero hh hp⟩
  intro hm
  refine ⟨fun _ _ => difference_is_constant, fun _ => add_constant, ?_,
    fun _ hu hz => green_formula hh hu hz⟩
  obtain ⟨u, hu⟩ := solution_of_mean_zero hh hp hm
  let m := ∫ x in (0 : ℝ)..1, u x
  let u₀ (x : ℝ) := u x + -m
  have hs : Solution h u₀ := add_constant hu (-m)
  have hz : (∫ x in (0 : ℝ)..1, u₀ x) = 0 := by
    change (∫ x in (0 : ℝ)..1, u x + -m) = 0
    rw [mean_add_constant hu.1.continuous]
    exact add_neg_cancel m
  refine ⟨u₀, ⟨hs, hz⟩, fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := difference_is_constant hs hv.1
  have he := hv.2
  rw [funext hc, mean_add_constant hs.1.continuous, hz, zero_add] at he
  funext x
  simp [hc x, he]

end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Ring
