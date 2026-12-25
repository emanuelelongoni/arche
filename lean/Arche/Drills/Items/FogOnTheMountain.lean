import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FogOnTheMountain

/-!
Certificates for the drills of
`library/drills/dev.ana.linearise.partials.fog-on-the-mountain.yaml`.

The plane is `ℝ × ℝ` with Mathlib's norm, the larger of the two lengths; every other norm on the plane
gives the same derivatives and the same limits. Derivatives are Mathlib's `HasFDerivAt f L a`: `L` is a
continuous linear map, and the error `f (a + h) - f a - L h` is small in comparison with `h`.
-/

open Filter Topology

/-! ### Slopes -/

section Slopes

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `f` on the plane has at `a` the slope `s` in the direction `v`: the quotient
`(f (a + tv) - f a) / t` tends to `s` as `t ≠ 0` tends to `0`. -/
def HasSlope (f : ℝ × ℝ → W) (a v : ℝ × ℝ) (s : W) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (a + t • v) - f a)) (𝓝[≠] 0) (𝓝 s)

/-- There is at most one slope in a direction. -/
theorem HasSlope.unique {f : ℝ × ℝ → W} {a v : ℝ × ℝ} {s s' : W} (h : HasSlope f a v s)
    (h' : HasSlope f a v s') : s = s' := tendsto_nhds_unique h h'

/-- If `s` is a slope, it is the only one. -/
theorem HasSlope.iff_eq {f : ℝ × ℝ → W} {a v : ℝ × ℝ} {s : W} (h : HasSlope f a v s) (s' : W) :
    HasSlope f a v s' ↔ s' = s := ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- The slope in the direction `v` is the value of the derivative at `v`. -/
theorem hasSlope_of_hasFDerivAt {f : ℝ × ℝ → W} {a : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] W}
    (h : HasFDerivAt f L a) (v : ℝ × ℝ) : HasSlope f a v (L v) :=
  (h.hasLineDerivAt v).tendsto_slope_zero

/-- The slope in the direction `(1, 0)` is the derivative in `x`, with `y` fixed. -/
theorem slope_x {f : ℝ × ℝ → W} {a b : ℝ} {s : W} :
    HasSlope f (a, b) (1, 0) s ↔ HasDerivAt (fun x => f (x, b)) s a := by
  simp [hasDerivAt_iff_tendsto_slope_zero, HasSlope]

/-- The slope in the direction `(0, 1)` is the derivative in `y`, with `x` fixed. -/
theorem slope_y {f : ℝ × ℝ → W} {a b : ℝ} {s : W} :
    HasSlope f (a, b) (0, 1) s ↔ HasDerivAt (fun y => f (a, y)) s b := by
  simp [hasDerivAt_iff_tendsto_slope_zero, HasSlope]

/-- If there is a derivative, the slopes along the axes give the slope in every direction. -/
theorem slope_of_two {f : ℝ × ℝ → W} {a : ℝ × ℝ} {p q : W} (hf : DifferentiableAt ℝ f a)
    (hp : HasSlope f a (1, 0) p) (hq : HasSlope f a (0, 1) q) (h k : ℝ) :
    HasSlope f a (h, k) (h • p + k • q) := by
  obtain ⟨L, hL⟩ := hf
  have e : L (h, k) = h • p + k • q := by
    rw [show ((h, k) : ℝ × ℝ) = h • (1, 0) + k • (0, 1) by simp, map_add, map_smul, map_smul,
      hp.unique (hasSlope_of_hasFDerivAt hL _), hq.unique (hasSlope_of_hasFDerivAt hL _)]
  exact e ▸ hasSlope_of_hasFDerivAt hL _

end Slopes

/-! ### Two slopes -/

/-- Drill `dev.ana.linearise.partials.fog-on-the-mountain/two-slopes`. The function `x²y + 3y` is
differentiable everywhere, with the slopes `2xy` and `x² + 3` along the axes. At `(2, 1)` the slopes
along `(1, 0)`, `(0, 1)` and `(1, -1)` are `4`, `7` and `-3`, and no other numbers are. The last is the
limit written in the question. For every function that is differentiable at a point, the slope along
`(1, -1)` is the difference of the slopes along the axes. -/
theorem two_slopes :
    let f : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * p.2 + 3 * p.2
    Differentiable ℝ f ∧
    (∀ x y : ℝ, HasSlope f (x, y) (1, 0) (2 * x * y) ∧ HasSlope f (x, y) (0, 1) (x ^ 2 + 3)) ∧
    (∀ s, HasSlope f (2, 1) (1, 0) s ↔ s = 4) ∧ (∀ s, HasSlope f (2, 1) (0, 1) s ↔ s = 7) ∧
    (∀ s, HasSlope f (2, 1) (1, -1) s ↔ s = -3) ∧
    Tendsto (fun t : ℝ => (f (2 + t, 1 - t) - f (2, 1)) / t) (𝓝[≠] 0) (𝓝 (-3)) ∧
    (∀ (g : ℝ × ℝ → ℝ) (a : ℝ × ℝ) (p q : ℝ), DifferentiableAt ℝ g a → HasSlope g a (1, 0) p →
      HasSlope g a (0, 1) q → HasSlope g a (1, -1) (p - q)) := by
  intro f
  have hf : Differentiable ℝ f := by fun_prop
  have hs (x y : ℝ) :
      HasSlope f (x, y) (1, 0) (2 * x * y) ∧ HasSlope f (x, y) (0, 1) (x ^ 2 + 3) := by
    constructor
    · refine slope_x.2 ?_
      simpa [f] using ((hasDerivAt_pow 2 x).mul_const y).add_const (3 * y)
    · refine slope_y.2 ?_
      simpa [f] using ((hasDerivAt_id y).const_mul (x ^ 2)).fun_add ((hasDerivAt_id y).const_mul 3)
  have diff (g : ℝ × ℝ → ℝ) (a : ℝ × ℝ) (p q : ℝ) (hg : DifferentiableAt ℝ g a)
      (hp : HasSlope g a (1, 0) p) (hq : HasSlope g a (0, 1) q) : HasSlope g a (1, -1) (p - q) := by
    convert slope_of_two hg hp hq 1 (-1) using 1
    simp [sub_eq_add_neg]
  have h1 : HasSlope f (2, 1) (1, 0) 4 := by convert (hs 2 1).1 using 1; norm_num
  have h2 : HasSlope f (2, 1) (0, 1) 7 := by convert (hs 2 1).2 using 1; norm_num
  have h3 : HasSlope f (2, 1) (1, -1) (-3) := by
    convert diff f _ _ _ (hf _) h1 h2 using 1; norm_num
  refine ⟨hf, hs, h1.iff_eq, h2.iff_eq, h3.iff_eq, h3.congr fun t => ?_, diff⟩
  simp [div_eq_inv_mul, sub_eq_add_neg]

open Classical in
/-- The function that is `1` at all points with `xy ≠ 0` and `0` on the axes. -/
noncomputable def offAxes (p : ℝ × ℝ) : ℝ := if p.1 * p.2 ≠ 0 then 1 else 0

/-- Drill `dev.ana.linearise.partials.fog-on-the-mountain/what-follows`. Option 2 holds for every
function with the slope `0` along both axes: if it is differentiable at `0`, its derivative is `0`, and
so is its slope in every direction, in particular along `(1, 1)`. The function `offAxes` has both slopes
`0`, is not continuous at `0` (option 0) and has no slope along `(1, 1)` (option 1). The function `x²`
has both slopes `0` and is not constant near `0` (option 3). -/
theorem what_follows :
    let Level : (ℝ × ℝ → ℝ) → Prop := fun f => HasSlope f 0 (1, 0) 0 ∧ HasSlope f 0 (0, 1) 0
    (∀ f, Level f → DifferentiableAt ℝ f 0 →
      HasSlope f 0 (1, 1) 0 ∧ (∀ v, HasSlope f 0 v 0) ∧ HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) 0) ∧
    (Level offAxes ∧ ¬ ContinuousAt offAxes 0 ∧ ¬ ∃ s, HasSlope offAxes 0 (1, 1) s) ∧
    (Level (fun p => p.1 ^ 2) ∧ ¬ ∃ c : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 0, p.1 ^ 2 = c) := by
  intro Level
  have diag {t : ℝ} (ht : t ≠ 0) : offAxes (t, t) = 1 := by simp [offAxes, ht]
  have o0 : offAxes 0 = 0 := by simp [offAxes]
  have path : Tendsto (fun t : ℝ => ((t, t) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
  refine ⟨fun f hf hd => ?_, ⟨⟨?_, ?_⟩, fun h => ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have all (v : ℝ × ℝ) : HasSlope f 0 v 0 := by
      simpa using slope_of_two hd hf.1 hf.2 v.1 v.2
    refine ⟨all _, all, ?_⟩
    obtain ⟨L, hL⟩ := hd
    rwa [show L = 0 from ContinuousLinearMap.ext fun v =>
      (hasSlope_of_hasFDerivAt hL v).unique (all v)] at hL
  · simp [HasSlope, offAxes]
  · simp [HasSlope, offAxes]
  · have h1 := h.tendsto.comp path
    rw [o0] at h1
    have h2 : Tendsto (offAxes ∘ fun t : ℝ => (t, t)) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => (diag ht).symm)
    exact zero_ne_one (tendsto_nhds_unique h1 h2)
  · rintro ⟨s, hs⟩
    -- `t` times the quotient is `1`, and it would tend to `0`.
    have h1 := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
      (s := {0}ᶜ)).mul hs
    have h2 : Tendsto (fun t : ℝ => id t * t⁻¹ • (offAxes (0 + t • (1, 1)) - offAxes 0))
        (𝓝[≠] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => by
        have ht : t ≠ 0 := ht
        simp [diag ht, o0, ht])
    simpa using tendsto_nhds_unique h1 h2
  · refine slope_x.2 ?_
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  · exact slope_y.2 (hasDerivAt_const _ _)
  · rintro ⟨c, hc⟩
    have h0 : (0 : ℝ) = c := by simpa using hc.self_of_nhds
    obtain ⟨t, h1, ht⟩ := ((path.eventually hc).and eventually_mem_nhdsWithin).exists
    exact ht (by simpa [← h0] using h1)

/-! ### Is there a derivative? -/

/-- Drill `dev.ana.linearise.partials.fog-on-the-mountain/the-table`. The map `(xy, x + y²)` has the
slopes `(y, 1)` and `(x, 2y)` along the axes, and they are continuous. It is differentiable everywhere.
Its derivative at `(3, 2)` takes `(1, 0)` to `(2, 1)` and `(0, 1)` to `(3, 4)`, and it takes `(h, k)` to
`(ph + qk, rh + sk)` exactly if `p = 2`, `q = 3`, `r = 1` and `s = 4`. -/
theorem the_table :
    let f : ℝ × ℝ → ℝ × ℝ := fun v => (v.1 * v.2, v.1 + v.2 ^ 2)
    (∀ x y : ℝ, HasSlope f (x, y) (1, 0) (y, 1) ∧ HasSlope f (x, y) (0, 1) (x, 2 * y)) ∧
    Continuous (fun v : ℝ × ℝ => (v.2, (1 : ℝ))) ∧ Continuous (fun v : ℝ × ℝ => (v.1, 2 * v.2)) ∧
    Differentiable ℝ f ∧
    ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt f L (3, 2) →
      L (1, 0) = (2, 1) ∧ L (0, 1) = (3, 4) ∧
      ∀ p q r s : ℝ, (∀ h k, L (h, k) = (p * h + q * k, r * h + s * k)) ↔
        p = 2 ∧ q = 3 ∧ r = 1 ∧ s = 4 := by
  intro f
  have hs (x y : ℝ) :
      HasSlope f (x, y) (1, 0) (y, 1) ∧ HasSlope f (x, y) (0, 1) (x, 2 * y) := by
    constructor
    · refine slope_x.2 ?_
      simpa using ((hasDerivAt_id x).mul_const y).prodMk ((hasDerivAt_id x).add_const (y ^ 2))
    · refine slope_y.2 ?_
      simpa using ((hasDerivAt_id y).const_mul x).prodMk ((hasDerivAt_pow 2 y).const_add x)
  refine ⟨hs, by fun_prop, by fun_prop, by fun_prop, fun L hL => ?_⟩
  have e1 : L (1, 0) = (2, 1) := (hasSlope_of_hasFDerivAt hL _).unique (hs 3 2).1
  have e2 : L (0, 1) = (3, 4) := by
    rw [(hasSlope_of_hasFDerivAt hL _).unique (hs 3 2).2]; norm_num
  refine ⟨e1, e2, fun p q r s => ⟨fun h => ?_, ?_⟩⟩
  · have h1 := (h 1 0).symm.trans e1
    have h2 := (h 0 1).symm.trans e2
    simp only [mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at h1 h2
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ h k
    rw [show ((h, k) : ℝ × ℝ) = h • (1, 0) + k • (0, 1) by simp, map_add, map_smul, map_smul, e1, e2]
    ext <;> simp <;> ring

/-- At every point the slope of `f` in the direction `(1, 0)` exists and lies between `-1` and `1`, and
the slope in the direction `(0, 1)` exists and lies between `-2` and `2`, the ends included. -/
def GentleSlopes (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ a, (∃ s, HasSlope f a (1, 0) s ∧ -1 ≤ s ∧ s ≤ 1) ∧ ∃ s, HasSlope f a (0, 1) s ∧ -2 ≤ s ∧ s ≤ 2

/-- A function of one variable whose slopes have at most the size `C`. -/
theorem change_le {g : ℝ → ℝ} {C : ℝ} (hg : ∀ x, ∃ s, HasDerivAt g s x ∧ -C ≤ s ∧ s ≤ C) (x y : ℝ) :
    |g y - g x| ≤ C * |y - x| := by
  choose g' h1 h2 using hg
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun z _ => (h1 z).hasDerivWithinAt) (fun z _ => abs_le.2 (h2 z)) convex_univ trivial trivial

/-- Drill `dev.ana.linearise.partials.fog-on-the-mountain/along-the-edges`. The largest distance between
`f (0, 0)` and `f (3, 4)`, for all functions with such slopes, is `11`. On the first edge the value
changes by at most `3`, on the second by at most `8`, and `x + 2y` is such a function and reaches
`11`. -/
theorem along_the_edges :
    IsGreatest {d : ℝ | ∃ f, GentleSlopes f ∧ d = |f (3, 4) - f (0, 0)|} 11 ∧
    (∀ f, GentleSlopes f → |f (3, 0) - f (0, 0)| ≤ 3 * 1 ∧ |f (3, 4) - f (3, 0)| ≤ 4 * 2) ∧
    GentleSlopes (fun p => p.1 + 2 * p.2) ∧
    |((3 : ℝ) + 2 * 4) - (0 + 2 * 0)| = 11 := by
  have edges (f : ℝ × ℝ → ℝ) (hf : GentleSlopes f) :
      |f (3, 0) - f (0, 0)| ≤ 3 * 1 ∧ |f (3, 4) - f (3, 0)| ≤ 4 * 2 := by
    have h1 := change_le (g := fun x => f (x, 0)) (C := 1)
      (fun x => (hf (x, 0)).1.imp fun s h => ⟨slope_x.1 h.1, h.2⟩) 0 3
    have h2 := change_le (g := fun y => f (3, y)) (C := 2)
      (fun y => (hf (3, y)).2.imp fun s h => ⟨slope_y.1 h.1, h.2⟩) 0 4
    norm_num at h1 h2 ⊢
    exact ⟨h1, h2⟩
  have ex : GentleSlopes (fun p => p.1 + 2 * p.2) := by
    rintro ⟨x, y⟩
    refine ⟨⟨1, slope_x.2 ?_, by norm_num, le_rfl⟩, ⟨2, slope_y.2 ?_, by norm_num, le_rfl⟩⟩
    · simpa using (hasDerivAt_id x).add_const (2 * y)
    · simpa using ((hasDerivAt_id y).const_mul 2).const_add x
  refine ⟨⟨⟨_, ex, by norm_num⟩, ?_⟩, edges, ex, by norm_num⟩
  rintro d ⟨f, hf, rfl⟩
  obtain ⟨h1, h2⟩ := edges f hf
  have := abs_sub_le (f (3, 4)) (f (3, 0)) (f (0, 0))
  linarith

/-- The test of the drill: the slopes in the directions of both axes exist at every point near `0`, and
they are continuous at `0`. -/
def Passes (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ p q : ℝ × ℝ → ℝ, (∀ᶠ a in 𝓝 0, HasSlope f a (1, 0) (p a) ∧ HasSlope f a (0, 1) (q a)) ∧
    ContinuousAt p 0 ∧ ContinuousAt q 0

open Classical in
/-- The function `xy / (x² + y²)` with the value `0` at `(0, 0)`. -/
noncomputable def tent (p : ℝ × ℝ) : ℝ := if p = 0 then 0 else p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

/-- The points `(0, y)` with `y ≠ 0` come as near to `0` as one likes. -/
theorem up_the_axis : Tendsto (fun y : ℝ => ((0, y) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
  (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds

/-- `|x| y` has no slope in the direction `(1, 0)` at `(0, y)` with `y ≠ 0`. -/
theorem no_slope {y : ℝ} (hy : y ≠ 0) : ¬ ∃ s, HasSlope (fun p => |p.1| * p.2) (0, y) (1, 0) s := by
  rintro ⟨s, hs⟩
  have h := (slope_x.1 hs).mul_const y⁻¹
  simp only [mul_inv_cancel_right₀ hy] at h
  exact not_differentiableAt_abs_zero h.differentiableAt

/-- `|x| y` does not pass the test. -/
theorem not_passes_abs : ¬ Passes (fun p => |p.1| * p.2) := by
  rintro ⟨p, q, h, -, -⟩
  obtain ⟨y, h1, hy⟩ := ((up_the_axis.eventually h).and eventually_mem_nhdsWithin).exists
  exact no_slope hy ⟨_, h1.1⟩

/-- Drill `dev.ana.linearise.partials.fog-on-the-mountain/who-passes`. `xe^y` and `x³y - y` pass the
test, `|x| y` and `xy / (x² + y²)` do not. The slopes are those in the explanation: `e^y` and `xe^y`,
`3x²y` and `x³ - 1`, all continuous; none for `|x| y` in the direction `(1, 0)` at `(0, y)` with
`y ≠ 0`; and for the quotient `1 / y` at `(0, y)` with `y ≠ 0` and `0` at `(0, 0)`. -/
theorem who_passes :
    (Passes (fun p => p.1 * Real.exp p.2) ∧ ¬ Passes (fun p => |p.1| * p.2) ∧ ¬ Passes tent ∧
      Passes (fun p => p.1 ^ 3 * p.2 - p.2)) ∧
    (∀ x y : ℝ, HasSlope (fun p => p.1 * Real.exp p.2) (x, y) (1, 0) (Real.exp y) ∧
      HasSlope (fun p => p.1 * Real.exp p.2) (x, y) (0, 1) (x * Real.exp y)) ∧
    (∀ x y : ℝ, HasSlope (fun p => p.1 ^ 3 * p.2 - p.2) (x, y) (1, 0) (3 * x ^ 2 * y) ∧
      HasSlope (fun p => p.1 ^ 3 * p.2 - p.2) (x, y) (0, 1) (x ^ 3 - 1)) ∧
    (Continuous (fun p : ℝ × ℝ => Real.exp p.2) ∧
      Continuous (fun p : ℝ × ℝ => p.1 * Real.exp p.2) ∧
      Continuous (fun p : ℝ × ℝ => 3 * p.1 ^ 2 * p.2) ∧ Continuous (fun p : ℝ × ℝ => p.1 ^ 3 - 1)) ∧
    (∀ y : ℝ, y ≠ 0 → ¬ ∃ s, HasSlope (fun p => |p.1| * p.2) (0, y) (1, 0) s) ∧
    (∀ y : ℝ, y ≠ 0 → HasSlope tent (0, y) (1, 0) (1 / y)) ∧ HasSlope tent 0 (1, 0) 0 := by
  have h0 (x y : ℝ) : HasSlope (fun p => p.1 * Real.exp p.2) (x, y) (1, 0) (Real.exp y) ∧
      HasSlope (fun p => p.1 * Real.exp p.2) (x, y) (0, 1) (x * Real.exp y) := by
    constructor
    · refine slope_x.2 ?_
      simpa using (hasDerivAt_id x).mul_const (Real.exp y)
    · exact slope_y.2 ((Real.hasDerivAt_exp y).const_mul x)
  have h3 (x y : ℝ) : HasSlope (fun p => p.1 ^ 3 * p.2 - p.2) (x, y) (1, 0) (3 * x ^ 2 * y) ∧
      HasSlope (fun p => p.1 ^ 3 * p.2 - p.2) (x, y) (0, 1) (x ^ 3 - 1) := by
    constructor
    · refine slope_x.2 ?_
      simpa using ((hasDerivAt_pow 3 x).mul_const y).sub_const y
    · refine slope_y.2 ?_
      simpa using ((hasDerivAt_id y).const_mul (x ^ 3)).fun_sub (hasDerivAt_id y)
  have ht (y : ℝ) (hy : y ≠ 0) : HasSlope tent (0, y) (1, 0) (1 / y) := by
    refine slope_x.2 ?_
    have e : (fun x => tent (x, y)) = fun x => x * y / (x ^ 2 + y ^ 2) := by
      funext x
      simp [tent, hy]
    rw [e]
    refine (((hasDerivAt_id (0 : ℝ)).mul_const y).fun_div
      ((hasDerivAt_pow 2 (0 : ℝ)).add_const (y ^ 2)) (by simpa using hy)).congr_deriv ?_
    simp
    field_simp
  refine ⟨⟨?_, not_passes_abs, ?_, ?_⟩, h0, h3, ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩,
    fun y => no_slope, ht, by simp [HasSlope, tent]⟩
  · exact ⟨fun p => Real.exp p.2, fun p => p.1 * Real.exp p.2, .of_forall fun a => h0 a.1 a.2,
      by fun_prop, by fun_prop⟩
  · rintro ⟨p, q, h, hp, -⟩
    -- `y ∂ₓf(0, y)` is `1`, and it would tend to `0`.
    have h1 := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
      (s := {0}ᶜ)).mul (hp.tendsto.comp up_the_axis)
    have h2 : Tendsto (fun y : ℝ => id y * (p ∘ fun y => (0, y)) y) (𝓝[≠] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [up_the_axis.eventually h, eventually_mem_nhdsWithin] with y hy y0
      have y0 : y ≠ 0 := y0
      simp [hy.1.unique (ht y y0), y0]
    simpa using tendsto_nhds_unique h1 h2
  · exact ⟨fun p => 3 * p.1 ^ 2 * p.2, fun p => p.1 ^ 3 - 1, .of_forall fun a => h3 a.1 a.2,
      by fun_prop, by fun_prop⟩

/-- Drill `dev.ana.linearise.partials.fog-on-the-mountain/test-fails`. The function `|x| y` is
differentiable at `(0, 0)` with the derivative `0`, although it has no slope in the direction `(1, 0)`
at the points `(0, y)` with `y ≠ 0`. Its value at `(h, k)` has the size `|h| |k| ≤ r²`, where `r` is the
length of the step, and `r²` is small in comparison with `r`. It does not pass the test by partial
derivatives, so the test is not necessary. -/
theorem test_fails :
    let f : ℝ × ℝ → ℝ := fun p => |p.1| * p.2
    let r : ℝ × ℝ → ℝ := fun s => √(s.1 ^ 2 + s.2 ^ 2)
    DifferentiableAt ℝ f 0 ∧ HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) 0 ∧
    (∀ y : ℝ, y ≠ 0 → ¬ ∃ s, HasSlope f (0, y) (1, 0) s) ∧
    (∀ h k : ℝ, |f (h, k)| = |h| * |k| ∧ |h| * |k| ≤ r (h, k) ^ 2) ∧
    (fun s => r s ^ 2) =o[𝓝 0] r ∧ ¬ Passes f := by
  intro f r
  have bound (h k : ℝ) : |f (h, k)| = |h| * |k| ∧ |h| * |k| ≤ r (h, k) ^ 2 := by
    refine ⟨by simp [f, abs_mul], ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (|h| - |k|), sq_abs h, sq_abs k, sq_nonneg h, sq_nonneg k]
  have small : (fun s => r s ^ 2) =o[𝓝 0] r := by
    have r0 : Tendsto r (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp [r])
    simpa [pow_two] using ((Asymptotics.isLittleO_one_iff ℝ).2 r0).mul_isBigO
      (Asymptotics.isBigO_refl r (𝓝 0))
  have r_le : r =O[𝓝 0] fun s : ℝ × ℝ => s := by
    refine Asymptotics.IsBigO.of_bound 2 (.of_forall fun s => ?_)
    have h1 : |s.1| ≤ ‖s‖ := norm_fst_le s
    have h2 : |s.2| ≤ ‖s‖ := norm_snd_le s
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs s.1, sq_abs s.2, abs_nonneg s.1, abs_nonneg s.2]
  have main : HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (small.trans_isBigO r_le)
    refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun s => ?_)
    have h := (bound s.1 s.2).1.trans_le (bound s.1 s.2).2
    have e : f (0 + s) - f 0 - (0 : ℝ × ℝ →L[ℝ] ℝ) s = f s := by simp [f]
    rw [e, one_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact h
  exact ⟨main.differentiableAt, main, fun y => no_slope, bound, small, not_passes_abs⟩

end Arche.Drills.Items.FogOnTheMountain
