import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.ana.integral.gaussian.under-the-bell.yaml`.
The integral from `a` to `b` is Mathlib's interval integral. Sums that begin at `n = 2` are indexed
by `n + 2` with `n = 0, 1, 2, …`.
-/

namespace Arche.Drills.Items.UnderTheBell

open Set Filter intervalIntegral Real
open scoped Topology

/-! ### Rules read backwards -/

/-- `under-the-bell/three-turns`: the three integrals are `1`, `2` and `0`. The first is found by
parts, the second with `t = x² + 9`, and in the third the function is odd and the two halves
cancel. -/
theorem three_turns :
    ((∫ x in (0 : ℝ)..1, x * exp x) = 1 ∧
      (∫ x in (0 : ℝ)..4, x / √(x ^ 2 + 9)) = 2 ∧
      (∫ x in (-3 : ℝ)..3, x ^ 2 * sin x) = 0) ∧
    ((∫ x in (0 : ℝ)..1, x * exp x) = exp 1 - ∫ x in (0 : ℝ)..1, exp x) ∧
    (∫ x in (0 : ℝ)..1, exp x) = exp 1 - 1 ∧
    ((∫ x in (0 : ℝ)..4, x / √(x ^ 2 + 9)) = ∫ t in (9 : ℝ)..25, 1 / (2 * √t)) ∧
    (∫ t in (9 : ℝ)..25, 1 / (2 * √t)) = √25 - √9 ∧
    (∀ x : ℝ, (-x) ^ 2 * sin (-x) = -(x ^ 2 * sin x)) ∧
    (∫ x in (-3 : ℝ)..0, x ^ 2 * sin x) = -∫ x in (0 : ℝ)..3, x ^ 2 * sin x := by
  have e1 : (∫ x in (0 : ℝ)..1, exp x) = exp 1 - 1 := by simp
  have p : (∫ x in (0 : ℝ)..1, x * exp x) = exp 1 - ∫ x in (0 : ℝ)..1, exp x := by
    have := integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1) (u := fun x => x)
      (u' := fun _ => 1) (v := exp) (v' := exp) (fun x _ => hasDerivAt_id' x)
      (fun x _ => hasDerivAt_exp x) (by simp) (continuous_exp.intervalIntegrable _ _)
    simpa using this
  have r25 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have r9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have q2 : (∫ t in (9 : ℝ)..25, 1 / (2 * √t)) = √25 - √9 := by
    have pos : ∀ t ∈ uIcc (9 : ℝ) 25, 0 < t := by
      rw [uIcc_of_le (by norm_num)]; exact fun t ht => by linarith [ht.1]
    have c : ContinuousOn (fun t : ℝ => 1 / (2 * √t)) (uIcc 9 25) := by
      exact ContinuousOn.div continuousOn_const (continuous_const.mul continuous_sqrt).continuousOn
        fun t ht => (mul_pos two_pos (sqrt_pos.mpr (pos t ht))).ne'
    exact integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_sqrt (pos t ht).ne')
      c.intervalIntegrable
  have q1 : (∫ x in (0 : ℝ)..4, x / √(x ^ 2 + 9)) = ∫ t in (9 : ℝ)..25, 1 / (2 * √t) := by
    have h : ∀ x ∈ uIcc (0 : ℝ) 4, HasDerivAt (fun x : ℝ => x ^ 2 + 9) (2 * x) x := fun x _ => by
      simpa using (hasDerivAt_pow 2 x).add_const 9
    have c : ContinuousOn (fun t : ℝ => 1 / (2 * √t)) ((fun x : ℝ => x ^ 2 + 9) '' uIcc 0 4) := by
      refine ContinuousOn.div continuousOn_const (continuous_const.mul continuous_sqrt).continuousOn ?_
      rintro _ ⟨x, _, rfl⟩
      exact (mul_pos two_pos (sqrt_pos.mpr (by positivity))).ne'
    have := integral_comp_mul_deriv' h (by fun_prop) c
    simp only [Function.comp_def] at this
    rw [show (0 : ℝ) ^ 2 + 9 = 9 by norm_num, show (4 : ℝ) ^ 2 + 9 = 25 by norm_num] at this
    rw [← this]
    refine integral_congr fun x _ => ?_
    field_simp
  have odd : ∀ x : ℝ, (-x) ^ 2 * sin (-x) = -(x ^ 2 * sin x) := fun x => by simp
  have half : (∫ x in (-3 : ℝ)..0, x ^ 2 * sin x) = -∫ x in (0 : ℝ)..3, x ^ 2 * sin x := by
    have := integral_comp_neg (a := (0 : ℝ)) (b := 3) fun x => x ^ 2 * sin x
    simp only [odd, neg_zero, integral_neg] at this
    exact this.symm
  have c : Continuous fun x : ℝ => x ^ 2 * sin x := by fun_prop
  refine ⟨⟨by rw [p, e1]; ring, by rw [q1, q2, r25, r9]; norm_num, ?_⟩, p, e1, q1, q2, odd, half⟩
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable (-3) 0) (c.intervalIntegrable 0 3),
    half]
  ring

/-- `under-the-bell/new-ends`: for every function `f` that is continuous on the numbers from `0` to
`4`, which are the values of `x²`, the integral becomes the one of `f` from `0` to `4`. Each of the
three other options is wrong already for the constant function `1`. -/
theorem new_ends :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 4) →
      (∫ x in (0 : ℝ)..2, f (x ^ 2) * (2 * x)) = ∫ t in (0 : ℝ)..4, f t) ∧
    (fun x : ℝ => x ^ 2) '' Icc 0 2 = Icc 0 4 ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x) ∧
    -- the other options for the constant function `1`
    ∀ f : ℝ → ℝ, (∀ t, f t = 1) → Continuous f ∧
      (∫ x in (0 : ℝ)..2, f (x ^ 2) * (2 * x)) ≠ ∫ t in (0 : ℝ)..2, f t ∧
      (∫ x in (0 : ℝ)..2, f (x ^ 2) * (2 * x)) ≠ ∫ t in (0 : ℝ)..4, 2 * t * f t ∧
      (∫ x in (0 : ℝ)..2, f (x ^ 2) * (2 * x)) ≠ ∫ t in (0 : ℝ)..√2, f t := by
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have im : (fun x : ℝ => x ^ 2) '' Icc 0 2 = Icc 0 4 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
    · intro ht
      refine ⟨√t, ⟨sqrt_nonneg t, ?_⟩, sq_sqrt ht.1⟩
      exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [ht.2]⟩
  have main : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 4) →
      (∫ x in (0 : ℝ)..2, f (x ^ 2) * (2 * x)) = ∫ t in (0 : ℝ)..4, f t := by
    intro f hf
    have := integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 2) (f := fun x => x ^ 2)
      (f' := fun x => 2 * x) (g := f) (fun x _ => d x) (by fun_prop)
      (by rwa [uIcc_of_le (by norm_num), im])
    norm_num at this
    exact this
  refine ⟨main, im, d, fun f hf => ?_⟩
  obtain rfl : f = fun _ => 1 := funext hf
  refine ⟨continuous_const, ?_⟩
  rw [main (fun _ => 1) continuousOn_const]
  have two : (∫ t in (0 : ℝ)..4, 2 * t * 1) = 16 := by
    simp only [mul_one]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have s : √(2 : ℝ) < 4 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [two]
  simp only [integral_const, smul_eq_mul, mul_one, sub_zero]
  exact ⟨by norm_num, by norm_num, s.ne'⟩

/-- The area under a rising continuous function and the area under its inverse fill the large box
without the small one. No slope of `f` is needed. -/
theorem boxes {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : MonotoneOn f (Icc a b)) (hg : ∀ x ∈ Icc a b, g (f x) = x) :
    (∫ x in a..b, f x) + ∫ y in f a..f b, g y = b * f b - a * f a := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  -- every height between two values of `f` is a value of `f` in between
  have surj {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) {t : ℝ}
      (ht : t ∈ Icc (f x) (f y)) : ∃ z ∈ Icc x y, f z = t :=
    intermediate_value_Icc hxy (hc.mono (Icc_subset_Icc hx.1 hy.2)) ht
  have gm : MonotoneOn g (Icc (f a) (f b)) := by
    intro s hs t ht hst
    obtain ⟨x, hx, rfl⟩ := surj ha hb hab hs
    obtain ⟨y, hy, rfl⟩ := surj ha hb hab ht
    rw [hg x hx, hg y hy]
    by_contra h
    push Not at h
    have := hst.antisymm (hm hy hx h.le)
    have := congrArg g this
    rw [hg x hx, hg y hy] at this
    exact h.ne' this
  have fi {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable f MeasureTheory.volume x y :=
    (hc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have fmem {x : ℝ} (hx : x ∈ Icc a b) : f x ∈ Icc (f a) (f b) :=
    ⟨hm ha hx hx.1, hm hx hb hx.2⟩
  have gi {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable g MeasureTheory.volume (f x) (f y) :=
    (gm.mono (uIcc_subset_Icc (fmem hx) (fmem hy))).intervalIntegrable
  let H : ℝ → ℝ := fun x => (∫ t in a..x, f t) + (∫ y in f a..f x, g y) - x * f x
  -- the change of `H` between `x` and `y` is at most the small box
  have step {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |H y - H x| ≤ (y - x) * (f y - f x) := by
    have e1 := integral_add_adjacent_intervals (fi ha hx) (fi hx hy)
    have e2 := integral_add_adjacent_intervals (gi ha hx) (gi hx hy)
    have fxy := hm hx hy hxy
    have sub : ∀ t ∈ Icc x y, t ∈ Icc a b := fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have f1 := integral_mono_on hxy (by simp) (fi hx hy) (f := fun _ => f x)
      fun t ht => hm hx (sub t ht) ht.1
    have f2 := integral_mono_on hxy (fi hx hy) (by simp) (g := fun _ => f y)
      fun t ht => hm (sub t ht) hy ht.2
    have gb : ∀ t ∈ Icc (f x) (f y), x ≤ g t ∧ g t ≤ y := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := surj hx hy hxy ht
      rw [hg z (sub z hz)]
      exact hz
    have g1 := integral_mono_on fxy (by simp) (gi hx hy) (f := fun _ => x) fun t ht => (gb t ht).1
    have g2 := integral_mono_on fxy (gi hx hy) (by simp) (g := fun _ => y) fun t ht => (gb t ht).2
    simp only [integral_const, smul_eq_mul] at f1 f2 g1 g2
    simp only [H]
    rw [← e1, ← e2, abs_le]
    constructor <;> nlinarith
  have step' {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      ‖H y - H x‖ ≤ ‖f y - f x‖ * ‖y - x‖ := by
    rw [Real.norm_eq_abs, ← norm_mul, Real.norm_eq_abs]
    rcases le_total x y with h | h
    · exact (step hx hy h).trans ((mul_comm _ _).trans_le (le_abs_self _))
    · rw [abs_sub_comm]
      refine (step hy hx h).trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  have der : ∀ x ∈ Icc a b, HasDerivWithinAt H 0 (Icc a b) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hcpos
    have lim : Tendsto (fun y => ‖f y - f x‖) (𝓝[Icc a b] x) (𝓝 0) := by
      have := ((hc x hx).sub_const (f x)).norm
      simpa [ContinuousWithinAt] using this
    filter_upwards [lim.eventually (gt_mem_nhds hcpos), self_mem_nhdsWithin] with y h1 hy
    simp only [smul_zero, sub_zero]
    exact (step' hx hy).trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
  have := constant_of_has_deriv_right_zero (fun x hx => (der x hx).continuousWithinAt)
    (fun x hx => (der x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) b hb
  simp only [H, integral_same] at this
  linarith

/-- `under-the-bell/inverse-area`: for every continuous `f` that rises from `f 1 = 2` to `f 3 = 7`
with the area `9`, and for its inverse `g`, the area under `g` from `2` to `7` is `10`: the box
`3 · 7` without the box `1 · 2` and without `9`. Such functions exist. The rule with the two boxes
holds for all numbers `a ≤ b` and every continuous `f` that rises between them. -/
theorem inverse_area :
    (∀ f g : ℝ → ℝ, ContinuousOn f (Icc 1 3) → StrictMonoOn f (Icc 1 3) → f 1 = 2 → f 3 = 7 →
      (∫ x in (1 : ℝ)..3, f x) = 9 → (∀ x ∈ Icc (1 : ℝ) 3, g (f x) = x) →
      (∫ y in (2 : ℝ)..7, g y) = 3 * 7 - 1 * 2 - 9 ∧ (∫ y in (2 : ℝ)..7, g y) = 10) ∧
    -- the area under the graph and the area to the left of it fill the large box without the small one
    (∀ (a b : ℝ) (f g : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) → StrictMonoOn f (Icc a b) →
      (∀ x ∈ Icc a b, g (f x) = x) →
      (∫ x in a..b, f x) + ∫ y in f a..f b, g y = b * f b - a * f a) ∧
    ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 1 3) ∧ StrictMonoOn f (Icc 1 3) ∧ f 1 = 2 ∧ f 3 = 7 ∧
      (∫ x in (1 : ℝ)..3, f x) = 9 ∧ ∀ x ∈ Icc (1 : ℝ) 3, g (f x) = x := by
  refine ⟨?_, fun a b f g hab hc hm hg => boxes hab hc hm.monotoneOn hg, ?_⟩
  · intro f g hc hm h1 h3 h9 hg
    have := boxes (by norm_num) hc hm.monotoneOn hg
    rw [h1, h3, h9] at this
    constructor <;> linarith
  · -- the line with the slope `5 / 2` has a trapezium of area `9` under it
    refine ⟨fun x => 5 / 2 * x - 1 / 2, fun y => (y + 1 / 2) * (2 / 5), by fun_prop, ?_,
      by norm_num, by norm_num, ?_, fun x _ => by ring⟩
    · intro x _ y _ h
      simp only
      linarith
    · rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num

/-! ### Slices and rings -/

/-- Two whole numbers `a`, `b` are determined by the value `a·e + b`, because `e` is not
a fraction. -/
theorem whole_unique {a b c d : ℤ} (h : (a : ℝ) * exp 1 + b = c * exp 1 + d) : a = c ∧ b = d := by
  have ac : a = c := by
    by_contra ne
    -- else `e` is a root of `(a - c) X - (d - b)`
    refine Complex.transcendental_e ⟨.C (a - c) * .X - .C (d - b), fun h0 => ?_, ?_⟩
    · have at0 := congrArg (Polynomial.eval 0) h0
      have at1 := congrArg (Polynomial.eval 1) h0
      simp at at0 at1
      exact ne (by linarith)
    · have : ((a : ℝ) - c) * exp 1 - (d - b) = 0 := by linarith
      have := congrArg (fun r : ℝ => (r : ℂ)) this
      push_cast at this
      simpa using this
  subst ac
  exact ⟨rfl, by exact_mod_cast add_left_cancel h⟩

/-- `under-the-bell/other-order`: the slice at `y` is `2e^y - 2`, the slice at `y = 1` is `2e - 2`
and the integral over the square is `2e - 4`, in either order. The whole numbers are determined by
these values. In the other order the slice at `x ≠ 0` is `2(e^x (x - 1) + 1)/x²`, and this *is* the
slope of a simple function, `2(e^x - 1)/x`. -/
theorem other_order :
    (∀ y : ℝ, (∫ x in (0 : ℝ)..1, 2 * y * exp (x * y)) = 2 * exp y - 2) ∧
    (∀ a b : ℤ, (∫ x in (0 : ℝ)..1, 2 * 1 * exp (x * 1)) = a * exp 1 + b ↔ a = 2 ∧ b = -2) ∧
    (∀ c d : ℤ, (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 2 * y * exp (x * y)) = c * exp 1 + d ↔
      c = 2 ∧ d = -4) ∧
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 2 * y * exp (x * y)) = 2 * exp 1 - 4 ∧
    (∀ x y : ℝ, HasDerivAt (fun x => 2 * exp (x * y)) (2 * y * exp (x * y)) x) ∧
    (∀ x : ℝ, x ≠ 0 →
      (∫ y in (0 : ℝ)..1, 2 * y * exp (x * y)) = 2 * (exp x * (x - 1) + 1) / x ^ 2 ∧
      HasDerivAt (fun x => 2 * (exp x - 1) / x) (2 * (exp x * (x - 1) + 1) / x ^ 2) x) := by
  have d (x y : ℝ) : HasDerivAt (fun x => 2 * exp (x * y)) (2 * y * exp (x * y)) x := by
    have := (((hasDerivAt_id' x).mul_const y).exp).const_mul 2
    convert this using 1
    ring
  have slice (y : ℝ) : (∫ x in (0 : ℝ)..1, 2 * y * exp (x * y)) = 2 * exp y - 2 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have sq : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 2 * y * exp (x * y)) = 2 * exp 1 - 4 := by
    simp only [slice]
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_const_mul, integral_exp]
    norm_num
    ring
  refine ⟨slice, fun a b => ?_, fun a b => ?_, ?_, d, fun x hx => ⟨?_, ?_⟩⟩
  · rw [slice 1]
    constructor
    · intro h
      exact whole_unique (by push_cast; linarith)
    · rintro ⟨rfl, rfl⟩
      push_cast; ring
  · rw [sq]
    constructor
    · intro h
      exact whole_unique (by push_cast; linarith)
    · rintro ⟨rfl, rfl⟩
      push_cast; ring
  · rw [← sq]
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    refine (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      (Continuous.continuousOn ?_)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    simp only [Function.uncurry_def]
    fun_prop
  · have dy (y : ℝ) : HasDerivAt (fun y => 2 * (exp (x * y) * (x * y - 1)) / x ^ 2)
        (2 * y * exp (x * y)) y := by
      have h := (hasDerivAt_id' y).const_mul x
      convert ((h.exp.mul (h.sub_const 1)).const_mul 2).div_const (x ^ 2) using 1
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => dy y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  · convert (((hasDerivAt_exp x).sub_const 1).const_mul 2).div (hasDerivAt_id' x) hx using 1
    ring

/-- The area under `e^(-(kx)²)` over the whole line is `√π / k`, for every `k > 0`. -/
theorem stretched {k : ℝ} (hk : 0 < k) : (∫ x : ℝ, exp (-(k ^ 2 * x ^ 2))) = √π / k := by
  have := integral_gaussian (k ^ 2)
  simp only [neg_mul] at this
  rw [this, sqrt_div pi_pos.le, sqrt_sq hk.le]

/-- `under-the-bell/stretched-bell`: the area under `6e^(-9x²)` over the whole line is `c√π` for
`c = 2` and for no other number `c`. Each area is the integral over the line and the limit of the
areas from `-R` to `R`. The bell `e^(-9x²)` has a third of the area of `e^(-x²)`. -/
theorem stretched_bell :
    (∀ c : ℝ, (∫ x : ℝ, 6 * exp (-(9 * x ^ 2))) = c * √π ↔ c = 2) ∧
    Tendsto (fun R : ℝ => ∫ x in -R..R, 6 * exp (-(9 * x ^ 2))) atTop (𝓝 (2 * √π)) ∧
    (∫ x : ℝ, exp (-x ^ 2)) = √π ∧
    Tendsto (fun R : ℝ => ∫ x in -R..R, exp (-x ^ 2)) atTop (𝓝 √π) ∧
    (∫ x : ℝ, exp (-(9 * x ^ 2))) = 1 / 3 * √π ∧
    ∀ R : ℝ, (∫ x in -R..R, exp (-(9 * x ^ 2))) =
      1 / 3 * ∫ t in -(3 * R)..3 * R, exp (-t ^ 2) := by
  have one : (∫ x : ℝ, exp (-x ^ 2)) = √π := by simpa using stretched one_pos
  have nine : (∫ x : ℝ, exp (-(9 * x ^ 2))) = 1 / 3 * √π := by
    have := stretched (k := 3) (by norm_num)
    norm_num at this
    rw [this]; ring
  have six : (∫ x : ℝ, 6 * exp (-(9 * x ^ 2))) = 2 * √π := by
    rw [MeasureTheory.integral_const_mul, nine]; ring
  have i1 : MeasureTheory.Integrable fun x : ℝ => exp (-x ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have i6 : MeasureTheory.Integrable fun x : ℝ => 6 * exp (-(9 * x ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 9) (by norm_num)).const_mul 6
  have sp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  refine ⟨fun c => ?_, ?_, one, ?_, nine, fun R => ?_⟩
  · rw [six]
    exact ⟨fun h => (mul_right_cancel₀ sp h).symm, fun h => by rw [h]⟩
  · rw [← six]
    exact MeasureTheory.intervalIntegral_tendsto_integral i6 tendsto_neg_atTop_atBot tendsto_id
  · have := MeasureTheory.intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
    rwa [one] at this
  · have := intervalIntegral.integral_comp_mul_left (a := -R) (b := R) (c := 3)
      (fun t => exp (-t ^ 2)) (by norm_num)
    rw [mul_neg, smul_eq_mul] at this
    rw [one_div, ← this]
    exact integral_congr fun x _ => by ring_nf

/-- The hill `h` has one height on every circle around the centre `(0, 0)`. -/
def Round (h : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y x' y' : ℝ, x ^ 2 + y ^ 2 = x' ^ 2 + y' ^ 2 → h x y = h x' y'

/-- `under-the-bell/what-makes-it-round`: the first and the third hill have one height on every
circle around the centre, the second and the fourth have not. The two points of the explanation have
the same distance `1` from the centre and the heights that it names. -/
theorem what_makes_it_round :
    Round (fun x y => exp (-x ^ 2) * exp (-y ^ 2)) ∧
    ¬ Round (fun x y => exp (-|x|) * exp (-|y|)) ∧
    Round (fun x y => 1 / (1 + x ^ 2 + y ^ 2) ^ 2) ∧
    ¬ Round (fun x y => 1 / (1 + x ^ 2) * (1 / (1 + y ^ 2))) ∧
    (∀ x y : ℝ, exp (-x ^ 2) * exp (-y ^ 2) = exp (-(x ^ 2 + y ^ 2))) ∧
    (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ∧ (1 / √2) ^ 2 + (1 / √2) ^ 2 = 1 ∧
    (exp (-|1|) * exp (-|0|) = exp (-1) ∧
      exp (-|1 / √2|) * exp (-|1 / √2|) = exp (-√2) ∧ exp (-√2) < exp (-1)) ∧
    1 / (1 + (1 : ℝ) ^ 2) * (1 / (1 + 0 ^ 2)) = 1 / 2 ∧
    1 / (1 + (1 / √2) ^ 2) * (1 / (1 + (1 / √2) ^ 2)) = 4 / 9 := by
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have m : ∀ x y : ℝ, exp (-x ^ 2) * exp (-y ^ 2) = exp (-(x ^ 2 + y ^ 2)) := fun x y => by
    rw [← exp_add]; ring_nf
  have circ : (1 : ℝ) ^ 2 + 0 ^ 2 = (1 / √2) ^ 2 + (1 / √2) ^ 2 := by rw [h2]; norm_num
  have a1 : exp (-|1|) * exp (-|0|) = exp (-1) := by simp
  have a2 : exp (-|1 / √2|) * exp (-|1 / √2|) = exp (-√2) := by
    rw [← exp_add, abs_of_pos (by positivity)]
    congr 1
    have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp
    linarith
  have a3 : exp (-√2) < exp (-1) := by
    rw [exp_lt_exp, neg_lt_neg_iff]
    exact (lt_sqrt (by norm_num)).mpr (by norm_num)
  have b1 : 1 / (1 + (1 : ℝ) ^ 2) * (1 / (1 + 0 ^ 2)) = 1 / 2 := by norm_num
  have b2 : 1 / (1 + (1 / √2) ^ 2) * (1 / (1 + (1 / √2) ^ 2)) = 4 / 9 := by rw [h2]; norm_num
  refine ⟨fun x y x' y' h => ?_, fun h => ?_, fun x y x' y' h => ?_, fun h => ?_, m, by norm_num,
    by rw [h2]; norm_num, ⟨a1, a2, a3⟩, b1, b2⟩
  · simp only [m, h]
  · have := h _ _ _ _ circ
    simp only at this
    rw [a1, a2] at this
    exact a3.ne' this
  · simp only [add_assoc, h]
  · have := h _ _ _ _ circ
    simp only at this
    rw [b1, b2] at this
    norm_num at this

/-! ### Sums and areas -/

/-- The slope of `ln (ln x)` for `x > 1`. -/
theorem slope_log_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x => log (log x)) (1 / (x * log x)) x := by
  have := (hasDerivAt_log (by linarith)).log (log_pos hx).ne'
  convert this using 1
  field_simp

/-- The slope of `-e^(-x²)/2`. -/
theorem slope_bell (x : ℝ) : HasDerivAt (fun x => -(1 / 2) * exp (-x ^ 2)) (x * exp (-x ^ 2)) x := by
  convert ((hasDerivAt_pow 2 x).neg.exp).const_mul (-(1 / 2)) using 1
  simp
  ring

/-- The area under `1/x²` from `a` to `b`. -/
theorem area_square {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / x ^ 2) = 1 / a - 1 / b := by
  have pos : ∀ t ∈ uIcc a b, 0 < t := by
    rw [uIcc_of_le hab]; exact fun t ht => by linarith [ht.1]
  have c : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (uIcc a b) :=
    ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
      fun t ht => pow_ne_zero 2 (pos t ht).ne'
  have d : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / x ^ 2) x := fun x hx => by
    have := (hasDerivAt_inv (pos x hx).ne').fun_neg
    simpa only [one_div, neg_neg] using this
  rw [integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  ring

/-- `c - 1/X` goes to `c`. -/
theorem less_and_less (c : ℝ) : Tendsto (fun X : ℝ => c - 1 / X) atTop (𝓝 c) := by
  have h : Tendsto (fun X : ℝ => 1 / X) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.congr fun X => (one_div X).symm
  simpa using tendsto_const_nhds.sub h

/-- The sum of `1/n²` from any place `k` on has a value. -/
theorem squares (k : ℕ) : Summable (fun n : ℕ => 1 / ((n + k : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) k).mpr
    (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))

/-- `1 / (x ln x)` falls from `2` on. -/
theorem falls_log : AntitoneOn (fun x : ℝ => 1 / (x * log x)) (Ici 2) := by
  intro x hx y hy hxy
  have hx' : (2 : ℝ) ≤ x := hx
  have l := log_pos (show 1 < x by linarith)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hxy (log_le_log (by linarith) hxy) l.le (by linarith))

/-- `x e^(-x²)` falls from `1` on. -/
theorem falls_bell : AntitoneOn (fun x : ℝ => x * exp (-x ^ 2)) (Ici 1) := by
  intro x hx y hy hxy
  have hx' : (1 : ℝ) ≤ x := hx
  have key : y / x ≤ exp (y ^ 2 - x ^ 2) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx')) (by linarith : 0 ≤ x + y)]
  have e : exp (-x ^ 2) = exp (y ^ 2 - x ^ 2) * exp (-y ^ 2) := by rw [← exp_add]; ring_nf
  simp only
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rwa [div_le_iff₀ (by linarith), mul_comm] at key

/-- `under-the-bell/which-sums`: of the four sums from `n = 2` on the first and the last have a
value and the two others have none. The areas are those of the explanation: under `1/x²` from `1` to
`X` it is `1 - 1/X`, with the limit `1`; under `1/√x` it is `2√X - 2`, which passes every bound; under
`1/(x ln x)` from `2` on it is a difference of `ln (ln x)` and passes every bound; under `x e^(-x²)`
it stays below `1/(2e)`. The four functions fall. -/
theorem which_sums :
    (Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) ∧
      ¬ Summable (fun n : ℕ => 1 / √((n + 2 : ℕ) : ℝ)) ∧
      ¬ Summable (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) * log ((n + 2 : ℕ) : ℝ))) ∧
      Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * exp (-((n + 2 : ℕ) : ℝ) ^ 2))) ∧
    ((∀ X : ℝ, 1 ≤ X → (∫ x in (1 : ℝ)..X, 1 / x ^ 2) = 1 - 1 / X) ∧
      Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, 1 / x ^ 2) atTop (𝓝 1)) ∧
    ((∀ X : ℝ, 1 ≤ X → (∫ x in (1 : ℝ)..X, 1 / √x) = 2 * √X - 2) ∧
      Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, 1 / √x) atTop atTop) ∧
    ((∀ x : ℝ, 1 < x → HasDerivAt (fun x => log (log x)) (1 / (x * log x)) x) ∧
      Tendsto (fun x : ℝ => log (log x)) atTop atTop ∧
      Tendsto (fun X : ℝ => ∫ x in (2 : ℝ)..X, 1 / (x * log x)) atTop atTop) ∧
    ((∀ x : ℝ, HasDerivAt (fun x => -(1 / 2) * exp (-x ^ 2)) (x * exp (-x ^ 2)) x) ∧
      ∀ X : ℝ, (∫ x in (1 : ℝ)..X, x * exp (-x ^ 2)) < 1 / 2 * exp (-1)) ∧
    AntitoneOn (fun x : ℝ => 1 / x ^ 2) (Ici 1) ∧ AntitoneOn (fun x : ℝ => 1 / √x) (Ici 1) ∧
    AntitoneOn (fun x : ℝ => 1 / (x * log x)) (Ici 2) ∧
    AntitoneOn (fun x : ℝ => x * exp (-x ^ 2)) (Ici 1) := by
  have A1 (X : ℝ) (hX : 1 ≤ X) : (∫ x in (1 : ℝ)..X, 1 / x ^ 2) = 1 - 1 / X := by
    rw [area_square one_pos hX, div_one]
  have A2 (X : ℝ) (hX : 1 ≤ X) : (∫ x in (1 : ℝ)..X, 1 / √x) = 2 * √X - 2 := by
    have pos : ∀ t ∈ uIcc (1 : ℝ) X, 0 < t := by
      rw [uIcc_of_le hX]; exact fun t ht => by linarith [ht.1]
    have c : ContinuousOn (fun x : ℝ => 1 / √x) (uIcc 1 X) :=
      ContinuousOn.div continuousOn_const continuous_sqrt.continuousOn
        fun t ht => (sqrt_pos.mpr (pos t ht)).ne'
    have d : ∀ x ∈ uIcc 1 X, HasDerivAt (fun x : ℝ => 2 * √x) (1 / √x) x := fun x hx => by
      convert (hasDerivAt_sqrt (pos x hx).ne').const_mul 2 using 1
      field_simp
    rw [integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
    simp
  have A3 (X : ℝ) (hX : 2 ≤ X) :
      (∫ x in (2 : ℝ)..X, 1 / (x * log x)) = log (log X) - log (log 2) := by
    have pos : ∀ t ∈ uIcc (2 : ℝ) X, 1 < t := by
      rw [uIcc_of_le hX]; exact fun t ht => by linarith [ht.1]
    refine integral_eq_sub_of_hasDerivAt (fun x hx => slope_log_log (pos x hx)) ?_
    refine (falls_log.mono ?_).intervalIntegrable
    rw [uIcc_of_le hX]
    exact fun t ht => ht.1
  have A4 (X : ℝ) : (∫ x in (1 : ℝ)..X, x * exp (-x ^ 2)) < 1 / 2 * exp (-1) := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => slope_bell x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have := exp_pos (-X ^ 2)
    norm_num
    linarith
  have ll : Tendsto (fun x : ℝ => log (log x)) atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  have T3 : Tendsto (fun X : ℝ => ∫ x in (2 : ℝ)..X, 1 / (x * log x)) atTop atTop := by
    refine (tendsto_atTop_add_const_right atTop (-log (log 2)) ll).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX
    rw [A3 X hX, sub_eq_add_neg]
  have F1 : AntitoneOn (fun x : ℝ => 1 / x ^ 2) (Ici 1) := by
    intro x hx y _ hxy
    have hx' : (1 : ℝ) ≤ x := hx
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hxy 2)
  have F2 : AntitoneOn (fun x : ℝ => 1 / √x) (Ici 1) := by
    intro x hx y _ hxy
    have hx' : (1 : ℝ) ≤ x := hx
    exact one_div_le_one_div_of_le (sqrt_pos.mpr (by linarith)) (sqrt_le_sqrt hxy)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨A1, ?_⟩, ⟨A2, ?_⟩, ⟨fun x hx => slope_log_log hx, ll, T3⟩,
    ⟨slope_bell, A4⟩, F1, F2, falls_log, falls_bell⟩
  · exact squares 2
  · intro h
    have h' := (summable_nat_add_iff (f := fun n : ℕ => 1 / √(n : ℝ)) 2).mp h
    simp only [sqrt_eq_rpow] at h'
    exact absurd (summable_one_div_nat_rpow.mp h') (by norm_num)
  · intro h
    -- a value of the sum would bound the areas
    obtain ⟨n, hn, hn2⟩ := ((T3.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) * log ((n + 2 : ℕ) : ℝ))) |>.and
        (eventually_ge_atTop 2)).exists
    have le := AntitoneOn.integral_le_sum_Ico (f := fun x : ℝ => 1 / (x * log x)) hn2
      (falls_log.mono fun t ht => by simpa using ht.1)
    rw [Finset.sum_Ico_eq_sum_range] at le
    have le2 := h.sum_le_tsum (Finset.range (n - 2)) fun i _ => by
      have : 0 < log ((i + 2 : ℕ) : ℝ) := log_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
      positivity
    simp only [Function.comp, add_comm 2, Nat.cast_ofNat] at hn le
    linarith
  · -- the areas bound the sum
    refine summable_of_sum_range_le (c := 1 / 2 * exp (-1)) (fun n => by positivity) fun n => ?_
    have := AntitoneOn.sum_le_integral (f := fun x : ℝ => x * exp (-x ^ 2)) (x₀ := 1) (a := n)
      (falls_bell.mono fun t ht => ht.1)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (A4 _).le)
    rw [show ((i + 2 : ℕ) : ℝ) = 1 + ((i + 1 : ℕ) : ℝ) by push_cast; ring]
  · refine (less_and_less 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    rw [A1 X hX]
  · refine (tendsto_atTop_add_const_right atTop (-2)
      (tendsto_sqrt_atTop.const_mul_atTop (two_pos (α := ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    rw [A2 X hX, sub_eq_add_neg]

/-- `under-the-bell/how-large-is-the-rest`: what is missing after the first `100` terms is the sum of
`1/n²` from `n = 101` on, and it is less than `1/100`. For `n ≥ 2` the box of the height `1/n²` over
`n - 1` to `n` lies under the graph and has less than the area there, and the area from `100` to `X`
goes to `1/100`. -/
theorem how_large_is_the_rest :
    Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ∧
    (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) - ∑ n ∈ Finset.range 100, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 =
      ∑' n : ℕ, 1 / ((n + 101 : ℕ) : ℝ) ^ 2 ∧
    (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) - ∑ n ∈ Finset.range 100, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 <
      1 / 100 ∧
    (∀ n : ℕ, 2 ≤ n → (∀ x ∈ Ioc ((n : ℝ) - 1) n, 1 / (n : ℝ) ^ 2 ≤ 1 / x ^ 2) ∧
      1 / (n : ℝ) ^ 2 < ∫ x in ((n : ℝ) - 1)..n, 1 / x ^ 2) ∧
    Tendsto (fun X : ℝ => ∫ x in (100 : ℝ)..X, 1 / x ^ 2) atTop (𝓝 (1 / 100)) := by
  have box (y : ℝ) (hy : 1 < y) : 1 / y ^ 2 < 1 / (y - 1) - 1 / y := by
    have : 0 < y - 1 := by linarith
    rw [div_sub_div _ _ this.ne' (by linarith), div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have s := squares 1
  have split := s.sum_add_tsum_nat_add 100
  have rest : (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) -
      ∑ n ∈ Finset.range 100, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 = ∑' n : ℕ, 1 / ((n + 101 : ℕ) : ℝ) ^ 2 := by
    rw [← split, add_sub_cancel_left]
  -- the areas of the pieces of the curve make exactly `1/100`
  have tel : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 100) - 1 / ((n : ℝ) + 101)) (1 / 100) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have e (n : ℕ) : ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 100) - 1 / ((i : ℝ) + 101)) =
          1 / 100 - 1 / ((n : ℝ) + 100) := by
        have := Finset.sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 100)) n
        simp only [Nat.cast_zero, zero_add] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      simp only [e]
      have : Tendsto (fun n : ℕ => 1 / 100 - 1 / ((n : ℝ) + 100)) atTop (𝓝 (1 / 100 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (100 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using this
    · intro n
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have lt (n : ℕ) : 1 / ((n + 101 : ℕ) : ℝ) ^ 2 < 1 / ((n : ℝ) + 100) - 1 / ((n : ℝ) + 101) := by
    have := box ((n : ℝ) + 101) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show (n : ℝ) + 101 - 1 = n + 100 by ring] at this
    exact_mod_cast this
  have small : ∑' n : ℕ, 1 / ((n + 101 : ℕ) : ℝ) ^ 2 < 1 / 100 := by
    rw [← tel.tsum_eq]
    exact Summable.tsum_lt_tsum (fun n => (lt n).le) (lt 0) (squares 101) tel.summable
  refine ⟨s, rest, by rw [rest]; exact small, fun n hn => ?_, ?_⟩
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨fun x hx => ?_, ?_⟩
    · have : 0 < x := by linarith [hx.1]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ this.le hx.2 2)
    · rw [area_square (by linarith) (by linarith)]
      exact box n (by linarith)
  · refine (less_and_less (1 / 100)).congr' ?_
    filter_upwards [eventually_ge_atTop 100] with X hX
    rw [area_square (by norm_num) hX]

/-- The functions of `growing-gap`: `f ≥ 0` never rises for `x ≥ 1`, `f 1 = 5`, and the area from `1`
to `10` is `20`. -/
def Falling (f : ℝ → ℝ) : Prop :=
  (∀ x, 1 ≤ x → 0 ≤ f x) ∧ AntitoneOn f (Ici 1) ∧ f 1 = 5 ∧ (∫ x in (1 : ℝ)..10, f x) = 20

/-- `f(1) + f(2) + ⋯ + f(10)`. -/
def ten (f : ℝ → ℝ) : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) 10, f n

/-- `under-the-bell/growing-gap`: among all functions of the drill the smallest sum is `20` and the
largest is `25`. The terms `1` to `9` make at least `20` and the terms `2` to `10` at most `20`. The
function that is `5` before `5` and `0` from there on reaches `20`, and the one that is `5` up to and
with `5` and `0` after it reaches `25`. -/
theorem growing_gap :
    IsLeast {s | ∃ f, Falling f ∧ s = ten f} 20 ∧
    IsGreatest {s | ∃ f, Falling f ∧ s = ten f} 25 ∧
    (∀ f, Falling f → 20 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 9, f n ∧ ∑ n ∈ Finset.Icc (2 : ℕ) 10, f n ≤ 20) ∧
    (Falling (fun x => if x < 5 then 5 else 0) ∧ ten (fun x => if x < 5 then 5 else 0) = 20) ∧
    Falling (fun x => if x ≤ 5 then 5 else 0) ∧ ten (fun x => if x ≤ 5 then 5 else 0) = 25 := by
  have bounds (f : ℝ → ℝ) (hf : Falling f) :
      20 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 9, f n ∧ ∑ n ∈ Finset.Icc (2 : ℕ) 10, f n ≤ 20 := by
    obtain ⟨_, anti, _, area⟩ := hf
    have anti' : AntitoneOn f (Icc ((1 : ℕ) : ℝ) ((10 : ℕ) : ℝ)) :=
      anti.mono fun t ht => by simpa using ht.1
    have h1 := AntitoneOn.integral_le_sum_Ico (by norm_num) anti'
    have h2 := AntitoneOn.sum_le_integral_Ico (by norm_num) anti'
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h2
    rw [area] at h1 h2
    refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
    exact (Finset.sum_Ico_add' (fun n : ℕ => f n) 1 10 1).symm
  have low (f : ℝ → ℝ) (hf : Falling f) : 20 ≤ ten f := by
    have := (bounds f hf).1
    have p := hf.1 10 (by norm_num)
    rw [ten, Finset.sum_Icc_succ_top (by norm_num)]
    norm_num at p ⊢
    linarith
  have high (f : ℝ → ℝ) (hf : Falling f) : ten f ≤ 25 := by
    have := (bounds f hf).2
    have e : ten f = f 1 + ∑ n ∈ Finset.Icc (2 : ℕ) 10, f n := by
      rw [ten, ← Finset.add_sum_Ioc_eq_sum_Icc (by norm_num)]
      norm_num
      rfl
    rw [e, hf.2.2.1]
    linarith
  -- a function that is `5` before the place `5` and `0` after it has the area `20`
  have area (f : ℝ → ℝ) (h1 : ∀ x ∈ Ioo (1 : ℝ) 5, f x = 5) (h2 : ∀ x ∈ Ioo (5 : ℝ) 10, f x = 0)
      (anti : AntitoneOn f (Ici 1)) : (∫ x in (1 : ℝ)..10, f x) = 20 := by
    have i (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : IntervalIntegrable f MeasureTheory.volume a b :=
      (anti.mono fun t (ht : t ∈ uIcc a b) => (le_min ha hb).trans ht.1).intervalIntegrable
    rw [← integral_add_adjacent_intervals (i 1 5 le_rfl (by norm_num))
      (i 5 10 (by norm_num) (by norm_num)),
      integral_congr_uIoo (g := fun _ => 5) (by rwa [uIoo_of_le (by norm_num)]),
      integral_congr_uIoo (a := 5) (g := fun _ => 0) (by rwa [uIoo_of_le (by norm_num)])]
    norm_num
  have F1 : Falling (fun x => if x < 5 then 5 else 0) := by
    have anti : AntitoneOn (fun x : ℝ => if x < 5 then (5 : ℝ) else 0) (Ici 1) := by
      intro x _ y _ h
      simp only
      split_ifs <;> linarith
    refine ⟨fun x _ => by simp only; split_ifs <;> norm_num, anti, by norm_num, area _ ?_ ?_ anti⟩
    · exact fun x hx => ite_eq_left hx.2
    · exact fun x hx => ite_eq_right hx.1.le.not_gt
  have F2 : Falling (fun x => if x ≤ 5 then 5 else 0) := by
    have anti : AntitoneOn (fun x : ℝ => if x ≤ 5 then (5 : ℝ) else 0) (Ici 1) := by
      intro x _ y _ h
      simp only
      split_ifs <;> linarith
    refine ⟨fun x _ => by simp only; split_ifs <;> norm_num, anti, by norm_num, area _ ?_ ?_ anti⟩
    · exact fun x hx => ite_eq_left hx.2.le
    · exact fun x hx => ite_eq_right hx.1.not_ge
  have S1 : ten (fun x => if x < 5 then 5 else 0) = 20 := by
    simp only [ten, Finset.sum_Icc_succ_top, Nat.reduceLeDiff, Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
  have S2 : ten (fun x => if x ≤ 5 then 5 else 0) = 25 := by
    simp only [ten, Finset.sum_Icc_succ_top, Nat.reduceLeDiff, Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
  exact ⟨⟨⟨_, F1, S1.symm⟩, by rintro _ ⟨f, hf, rfl⟩; exact low f hf⟩,
    ⟨⟨_, F2, S2.symm⟩, by rintro _ ⟨f, hf, rfl⟩; exact high f hf⟩, bounds, ⟨F1, S1⟩, F2, S2⟩

end Arche.Drills.Items.UnderTheBell
