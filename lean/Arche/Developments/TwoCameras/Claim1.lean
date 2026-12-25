import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-!
Certificate for the claim `m1` of `dev.ana.deriv.mean-value.two-cameras`, stated in the section
"The best line". Functions live on an interval `I`, so only steps `h` with `x + h ∈ I` count.
-/

set_option autoImplicit false

namespace Arche.Developments.TwoCameras.Claim1

open Filter Topology Set

/-- The steps `h ≠ 0` that lead from `x` to a point of `I`. -/
def steps (I : Set ℝ) (x : ℝ) : Set ℝ := {h | h ≠ 0 ∧ x + h ∈ I}

/-- The error `r(h)` is small compared with the step: `r(h)/h → 0` if `h → 0`. -/
def Small (I : Set ℝ) (x : ℝ) (r : ℝ → ℝ) : Prop :=
  Tendsto (fun h => r h / h) (𝓝[steps I x] 0) (𝓝 0)

/-- `f` has the slope `c` at `x`, as the reading defines it: `f(x + h) = f(x) + c h + r(h)` with an
error `r(h)` that is small compared with the step. -/
def HasSlope (I : Set ℝ) (f : ℝ → ℝ) (x c : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, (∀ h ∈ steps I x, f (x + h) = f x + c * h + r h) ∧ Small I x r

/-- From a point of an interval with more than one point there are steps as small as one likes. -/
theorem steps_neBot {I : Set ℝ} {x : ℝ} (hI : I.OrdConnected) (nt : I.Nontrivial) (hx : x ∈ I) :
    (𝓝[steps I x] 0).NeBot := by
  obtain ⟨y, hy, ne⟩ := nt.exists_ne x
  have d : y - x ≠ 0 := sub_ne_zero.2 ne
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  have pa : 0 < |y - x| := abs_pos.2 d
  let t := min 1 (ε / (2 * |y - x|))
  have t0 : 0 < t := lt_min one_pos (by positivity)
  have t1 : t ≤ 1 := min_le_left _ _
  refine ⟨t * (y - x), ⟨mul_ne_zero t0.ne' d, ?_⟩, ?_⟩
  · have := hI.convex.add_smul_sub_mem hx hy ⟨t0.le, t1⟩
    simpa using this
  · rw [dist_zero_left, Real.norm_eq_abs, abs_mul, abs_of_pos t0]
    calc t * |y - x| ≤ ε / (2 * |y - x|) * |y - x| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) pa.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- The average speeds go to the slope: `(f(x + h) - f(x))/h = c + r(h)/h`. -/
theorem average {I : Set ℝ} {f : ℝ → ℝ} {x c : ℝ} (H : HasSlope I f x c) :
    Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[steps I x] 0) (𝓝 c) := by
  obtain ⟨r, e, hr⟩ := H
  have := hr.const_add c
  rw [add_zero] at this
  refine this.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
  have h0 : h ≠ 0 := hh.1
  simp only []
  rw [e h hh]
  field_simp
  ring

/-- The slope of the reading is the derivative of Mathlib within the interval. -/
theorem hasSlope_iff {I : Set ℝ} {f : ℝ → ℝ} {x c : ℝ} :
    HasSlope I f x c ↔ HasDerivWithinAt f c I x := by
  have shift : Tendsto (fun y => y - x) (𝓝[I \ {x}] x) (𝓝[steps I x] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy =>
      ⟨sub_ne_zero.2 hy.2, by simpa using hy.1⟩⟩
    have : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 (x - x)) := Continuous.tendsto (by fun_prop) x
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have back : Tendsto (fun h => x + h) (𝓝[steps I x] 0) (𝓝[I \ {x}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h hh =>
      ⟨hh.2, by simpa using hh.1⟩⟩
    have : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 (x + 0)) := Continuous.tendsto (by fun_prop) 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [hasDerivWithinAt_iff_tendsto_slope]
  constructor
  · intro H
    refine ((average H).comp shift).congr fun y => ?_
    simp [slope_def_field]
  · intro H
    refine ⟨fun h => f (x + h) - f x - c * h, fun h _ => by ring, ?_⟩
    have := (H.comp back).sub_const c
    rw [sub_self] at this
    refine this.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
    have h0 : h ≠ 0 := hh.1
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    field_simp

/-- The claim `m1`. -/
theorem certificate :
    -- two such numbers are equal: `(c - d) h` is the difference of two small errors
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (x c d : ℝ) (r s : ℝ → ℝ), I.OrdConnected → I.Nontrivial → x ∈ I →
      (∀ h ∈ steps I x, f (x + h) = f x + c * h + r h) →
      (∀ h ∈ steps I x, f (x + h) = f x + d * h + s h) → Small I x r → Small I x s →
      (∀ h ∈ steps I x, (c - d) * h = s h - r h) ∧ Small I x (fun h => (c - d) * h) ∧ c = d) ∧
    -- the average speed is `c + r(h)/h`, and it goes to `c`
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (x c : ℝ) (r : ℝ → ℝ),
      (∀ h ∈ steps I x, f (x + h) = f x + c * h + r h) → Small I x r →
      (∀ h ∈ steps I x, (f (x + h) - f x) / h = c + r h / h) ∧
      Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[steps I x] 0) (𝓝 c)) ∧
    -- `|x|` has no slope at 0
    (¬ ∃ c, HasSlope univ (fun x => |x|) 0 c) ∧
    -- if `f` is continuous at `x`, every `c` gives an error that goes to 0
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ), ContinuousWithinAt f I x → ∀ c : ℝ,
      Tendsto (fun h => f (x + h) - f x - c * h) (𝓝[{h | x + h ∈ I}] 0) (𝓝 0)) ∧
    -- the slope of the reading is the usual derivative
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (x c : ℝ), HasSlope I f x c ↔ HasDerivWithinAt f c I x) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ => hasSlope_iff⟩
  · intro I f x c d r s hI nt hx hc hd hr hs
    have e : ∀ h ∈ steps I x, (c - d) * h = s h - r h := fun h hh => by
      linarith [hc h hh, hd h hh]
    have small : Small I x fun h => (c - d) * h := by
      have := hs.sub hr
      rw [sub_zero] at this
      refine this.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
      simp only []
      rw [e h hh, sub_div]
    refine ⟨e, small, ?_⟩
    have := steps_neBot hI nt hx
    have l : Tendsto (fun _ : ℝ => c - d) (𝓝[steps I x] 0) (𝓝 0) :=
      small.congr' (eventually_mem_nhdsWithin.mono fun h hh => mul_div_cancel_right₀ _ hh.1)
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds l)
  · intro I f x c r e hr
    refine ⟨fun h hh => ?_, average ⟨r, e, hr⟩⟩
    have h0 : h ≠ 0 := hh.1
    rw [e h hh]
    field_simp
    ring
  · rintro ⟨c, H⟩
    exact not_differentiableAt_abs_zero
      (hasDerivWithinAt_univ.1 (hasSlope_iff.1 H)).differentiableAt
  · intro I f x hf c
    have step : Tendsto (fun h => x + h) (𝓝[{h | x + h ∈ I}] 0) (𝓝[I] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin⟩
      have : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 (x + 0)) := Continuous.tendsto (by fun_prop) 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have a := (hf.tendsto.comp step).sub_const (f x)
    have b : Tendsto (fun h : ℝ => c * h) (𝓝[{h | x + h ∈ I}] 0) (𝓝 (c * 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    simpa using a.sub b

end Arche.Developments.TwoCameras.Claim1
