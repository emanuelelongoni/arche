import Arche.Lessons.Derivatives.Convex
import Arche.Lessons.Derivatives.Darboux
import Arche.Lessons.Derivatives.MeanValue
import Arche.Lessons.Derivatives.Sign
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ana.deriv.sign.under-your-feet`. That a function `f`
has the slope `c` at `x` is `HasDerivAt f c x`, and `HasDerivWithinAt f c S x` if only the points of
a set `S` count, on which the function is defined. -/

set_option autoImplicit false

namespace Arche.Drills.Items.UnderYourFeet

open Filter Topology Set
open Arche.Lessons.Derivatives

/-! ### On the whole interval -/

/-- Every function that has the slope 0 at each point of `S`, as a function on `S`, is constant on
`S`. -/
def LevelIsConstant (S : Set ℝ) : Prop :=
  ∀ f : ℝ → ℝ, (∀ x ∈ S, HasDerivWithinAt f 0 S x) → ∀ x ∈ S, ∀ y ∈ S, f x = f y

/-- The fractions between 5 and 6, as a set of real numbers. -/
def fractions : Set ℝ := {x | 5 < x ∧ x < 6 ∧ ∃ q : ℚ, (q : ℝ) = x}

open Classical in
/-- The function that is 0 on the left of 0 and 1 on the right. -/
noncomputable def twoSides (x : ℝ) : ℝ := if x < 0 then 0 else 1

open Classical in
/-- The function that is 0 if `x² < 30`, and 1 if not. -/
noncomputable def step (x : ℝ) : ℝ := if x ^ 2 < 30 then 0 else 1

/-- On every interval, with or without its ends, bounded or not, the slope 0 means constant. -/
theorem level_interval (S : Set ℝ) (hS : S.OrdConnected) : LevelIsConstant S := by
  intro f hf
  refine (Sign.sign hS (fun x hx => (hf x hx).continuousWithinAt) fun t ht => ?_).1 fun t ht => ?_
  · exact ((hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).differentiableAt
  · exact ((hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv

/-- `must-be-constant`: it follows for the whole line and for `5 < x < 6`, and not for the numbers
different from 0, nor for the fractions between 5 and 6. The functions of the explanation show
this, and no fraction has the square 30. -/
theorem must_be_constant :
    ¬ LevelIsConstant {x | x ≠ 0} ∧
    LevelIsConstant univ ∧
    ¬ LevelIsConstant fractions ∧
    LevelIsConstant {x | 5 < x ∧ x < 6} ∧
    -- on every interval it follows
    (∀ S : Set ℝ, S.OrdConnected → LevelIsConstant S) ∧
    -- the example on the numbers different from 0
    ((∀ x ∈ {x : ℝ | x ≠ 0}, HasDerivWithinAt twoSides 0 {x | x ≠ 0} x) ∧
      (∀ x < 0, twoSides x = 0) ∧ ∀ x > 0, twoSides x = 1) ∧
    -- the example on the fractions
    ((∀ x ∈ fractions, HasDerivWithinAt step 0 fractions x) ∧
      (∀ q : ℚ, (q : ℝ) ^ 2 ≠ 30) ∧
      (∀ x ∈ fractions, x ^ 2 < 30 ∧ step x = 0 ∨ x ^ 2 > 30 ∧ step x = 1) ∧
      26 / 5 ∈ fractions ∧ step (26 / 5) = 0 ∧ 29 / 5 ∈ fractions ∧ step (29 / 5) = 1) := by
  have two : (∀ x ∈ {x : ℝ | x ≠ 0}, HasDerivWithinAt twoSides 0 {x | x ≠ 0} x) ∧
      (∀ x < 0, twoSides x = 0) ∧ ∀ x > 0, twoSides x = 1 := by
    have l : ∀ x < 0, twoSides x = 0 := fun x hx => by simp [twoSides, hx]
    have r : ∀ x > 0, twoSides x = 1 := fun x hx => by simp [twoSides, (le_of_lt hx).not_gt]
    refine ⟨fun x hx => HasDerivAt.hasDerivWithinAt ?_, l, r⟩
    rcases (show x ≠ 0 from hx).lt_or_gt with h | h
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds h).mono fun y hy => l y hy)
    · exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun y hy => r y hy)
  have no : ∀ q : ℚ, (q : ℝ) ^ 2 ≠ 30 := by
    intro q h
    have irr : Irrational √(30 : ℝ) := by norm_num
    refine irr ⟨|q|, ?_⟩
    rw [← h, Real.sqrt_sq_eq_abs, Rat.cast_abs]
  have cases : ∀ x ∈ fractions, x ^ 2 < 30 ∧ step x = 0 ∨ x ^ 2 > 30 ∧ step x = 1 := by
    rintro x ⟨-, -, q, rfl⟩
    rcases (no q).lt_or_gt with h | h
    · exact .inl ⟨h, by simp [step, h]⟩
    · exact .inr ⟨h, by simp [step, h.not_gt]⟩
  have level : ∀ x ∈ fractions, HasDerivWithinAt step 0 fractions x := by
    intro x hx
    have c : ContinuousAt (fun y : ℝ => y ^ 2) x := by fun_prop
    refine HasDerivAt.hasDerivWithinAt ?_
    rcases cases x hx with ⟨h, -⟩ | ⟨h, -⟩
    · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [c.eventually (gt_mem_nhds h)] with y hy
      simp [step, hy]
    · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [c.eventually (lt_mem_nhds h)] with y hy
      simp [step, hy.not_gt]
  have low : (26 / 5 : ℝ) ∈ fractions := ⟨by norm_num, by norm_num, 26 / 5, by norm_num⟩
  have high : (29 / 5 : ℝ) ∈ fractions := ⟨by norm_num, by norm_num, 29 / 5, by norm_num⟩
  have s1 : step (26 / 5) = 0 := by norm_num [step]
  have s2 : step (29 / 5) = 1 := by norm_num [step]
  refine ⟨fun H => ?_, level_interval _ ordConnected_univ, fun H => ?_,
    level_interval _ ordConnected_Ioo, level_interval, two, level, no, cases, low, s1, high, s2⟩
  · have := H twoSides two.1 (-1) (by norm_num) 1 (by norm_num)
    rw [two.2.1 _ (by norm_num), two.2.2 _ (by norm_num)] at this
    norm_num at this
  · have := H step level (26 / 5) low (29 / 5) high
    rw [s1, s2] at this
    norm_num at this

/-- The difference `x - ln x`. -/
noncomputable def gap (x : ℝ) : ℝ := x - Real.log x

/-- `largest-gap`: among all `x > 0` the difference `x - ln x` is smallest at 1 and only there, and
its value there is 1. Then the slope, its sign, where the function falls and rises, and
`ln x ≤ x - 1`. -/
theorem largest_gap :
    {x | 0 < x ∧ IsMinOn gap (Ioi 0) x} = {1} ∧ gap 1 = 1 ∧
    (∀ x > 0, HasDerivAt Real.log (1 / x) x) ∧
    (∀ x > 0, HasDerivAt gap (1 - 1 / x) x) ∧
    (∀ x : ℝ, 0 < x → (x < 1 → 1 - 1 / x < 0) ∧ (1 < x → 0 < 1 - 1 / x)) ∧
    StrictAntiOn gap (Ioc 0 1) ∧ StrictMonoOn gap (Ici 1) ∧
    ∀ x > 0, Real.log x ≤ x - 1 := by
  have dl : ∀ x > 0, HasDerivAt Real.log (1 / x) x := fun x hx => by
    simpa using Real.hasDerivAt_log (ne_of_gt hx)
  have d : ∀ x > 0, HasDerivAt gap (1 - 1 / x) x := fun x hx => (hasDerivAt_id' x).sub (dl x hx)
  have s : ∀ x : ℝ, 0 < x → (x < 1 → 1 - 1 / x < 0) ∧ (1 < x → 0 < 1 - 1 / x) := fun x hx =>
    ⟨fun h => sub_neg.2 ((lt_div_iff₀ hx).2 (by linarith)),
      fun h => sub_pos.2 ((div_lt_iff₀ hx).2 (by linarith))⟩
  have g1 : gap 1 = 1 := by simp [gap]
  have fall : StrictAntiOn gap (Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (fun x hx => (d x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(d x hx.1).deriv]
    exact (s x hx.1).1 hx.2
  have rise : StrictMonoOn gap (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x hx => (d x (one_pos.trans_le hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have p : 0 < x := one_pos.trans hx
    rw [(d x p).deriv]
    exact (s x p).2 hx
  have least : ∀ x > 0, x ≠ 1 → gap 1 < gap x := by
    intro x hx h
    rcases h.lt_or_gt with h | h
    · exact fall ⟨hx, h.le⟩ ⟨one_pos, le_rfl⟩ h
    · exact rise self_mem_Ici h.le h
  have le : ∀ x > 0, gap 1 ≤ gap x := fun x hx => by
    by_cases h : x = 1
    · rw [h]
    · exact (least x hx h).le
  refine ⟨?_, g1, dl, d, s, fall, rise, fun x hx => ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, m⟩ => ?_, ?_⟩
    · by_contra h
      exact (least x hx h).not_ge (m (mem_Ioi.2 (one_pos : (0 : ℝ) < 1)))
    · rintro rfl
      exact ⟨one_pos, fun x hx => le x hx⟩
  · have := le x hx
    rw [g1, gap] at this
    linarith

/-- `which-bend-upwards`: `x⁴` and `x² + sin x` are convex on the whole line, `x³` and `sin x` are
not. `Chords univ f` says that no chord of `f` lies below the graph between its ends. Then the slopes
that the explanation names, and how they behave. -/
theorem which_bend_upwards :
    Convex.Chords univ (fun x => x ^ 4) ∧
    ¬ Convex.Chords univ (fun x => x ^ 3) ∧
    Convex.Chords univ (fun x => x ^ 2 + Real.sin x) ∧
    ¬ Convex.Chords univ Real.sin ∧
    ((∀ x : ℝ, HasDerivAt (fun x => x ^ 4) (4 * x ^ 3) x) ∧ Monotone fun x : ℝ => 4 * x ^ 3) ∧
    ((∀ x : ℝ, HasDerivAt (fun x => x ^ 2 + Real.sin x) (2 * x + Real.cos x) x) ∧
      (∀ x : ℝ, HasDerivAt (fun x => 2 * x + Real.cos x) (2 - Real.sin x) x) ∧
      ∀ x : ℝ, 0 < 2 - Real.sin x) ∧
    ((∀ x : ℝ, HasDerivAt (fun x => x ^ 3) (3 * x ^ 2) x) ∧
      StrictAntiOn (fun x : ℝ => 3 * x ^ 2) (Iic 0)) ∧
    ((∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x) ∧ ¬ Monotone Real.cos ∧ ¬ Antitone Real.cos) := by
  have d4 : ∀ x : ℝ, HasDerivAt (fun x => x ^ 4) (4 * x ^ 3) x := fun x => by
    simpa using hasDerivAt_pow 4 x
  have m4 : Monotone fun x : ℝ => 4 * x ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)).monotone.const_mul (by norm_num)
  have ds : ∀ x : ℝ, HasDerivAt (fun x => x ^ 2 + Real.sin x) (2 * x + Real.cos x) x := fun x => by
    simpa using! (hasDerivAt_pow 2 x).add (Real.hasDerivAt_sin x)
  have dds : ∀ x : ℝ, HasDerivAt (fun x => 2 * x + Real.cos x) (2 - Real.sin x) x := fun x => by
    simpa [sub_eq_add_neg] using! ((hasDerivAt_id' x).const_mul 2).add (Real.hasDerivAt_cos x)
  have pos : ∀ x : ℝ, 0 < 2 - Real.sin x := fun x => by linarith [Real.sin_le_one x]
  have chords : ∀ f d : ℝ → ℝ, (∀ x, HasDerivAt f (d x) x) → Monotone d →
      Convex.Chords univ f := by
    intro f d h m
    have c := Convex.criteria (f := f) isOpen_univ convex_univ fun x _ => (h x).differentiableAt
    refine c.1.2 (c.2.1.2 ?_)
    rw [show deriv f = d from funext fun x => (h x).deriv]
    exact m.monotoneOn _
  refine ⟨chords _ _ d4 m4, fun H => ?_, chords _ _ ds ?_, fun H => ?_, ⟨d4, m4⟩, ⟨ds, dds, pos⟩,
    ⟨fun x => by simpa using hasDerivAt_pow 3 x, ?_⟩, Real.hasDerivAt_sin, fun H => ?_, fun H => ?_⟩
  · have := H (-1) trivial 0 trivial (1 / 2) (by norm_num)
    norm_num at this
  · exact monotone_of_deriv_nonneg (fun x => (dds x).differentiableAt) fun x => by
      rw [(dds x).deriv]; exact (pos x).le
  · have := H 0 trivial Real.pi trivial (1 / 2) (by norm_num)
    rw [show (1 - 1 / 2) * 0 + 1 / 2 * Real.pi = Real.pi / 2 by ring] at this
    norm_num at this
  · intro x hx y hy h
    have hy : y ≤ 0 := hy
    show 3 * y ^ 2 < 3 * x ^ 2
    nlinarith
  · have := H Real.pi_pos.le
    norm_num at this
  · have := H (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos])
    norm_num at this

/-! ### At one point -/

/-- As close to 0 on the right as one likes the function `x + 2x² sin(1/x)` has the slope -1. -/
theorem falls_near (δ : ℝ) (hδ : 0 < δ) : ∃ x ∈ Ioo 0 δ, deriv Sign.ripple x = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * (2 * Real.pi)))
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have big := (div_lt_iff₀ (by positivity)).mp hn
  exact ⟨1 / (2 * Real.pi * n), ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,
    Sign.ripples.2.2.1 n (by exact_mod_cast np)⟩

/-- `positive-at-zero`: the first and the last are certain for every such function, the second and
the third are not. The function `x + 2x² sin(1/x)` refutes both: it rises on no interval
`0 < x < δ`, not even weakly, and so on no interval `0 ≤ x < δ`, and it has the slope -1 at points of
each. -/
theorem positive_at_zero :
    (∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      ∃ δ > 0, ∀ x, 0 < x → x < δ → 0 < f x) ∧
    (¬ ∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      ∃ δ > 0, StrictMonoOn f (Ico 0 δ)) ∧
    (¬ ∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      ∃ δ > 0, ∀ x, 0 < x → x < δ → 0 < deriv f x) ∧
    (∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      ∃ δ > 0, ∀ x, 0 < x → x < δ → x / 2 < f x) ∧
    -- the quotient of the explanation
    (∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      Tendsto (fun x => f x / x) (𝓝[≠] 0) (𝓝 1)) ∧
    -- the example of the explanation
    ((∀ x, Sign.ripple x = x + 2 * x ^ 2 * Real.sin (1 / x)) ∧
      Differentiable ℝ Sign.ripple ∧ Sign.ripple 0 = 0 ∧ deriv Sign.ripple 0 = 1 ∧
      (∀ δ > 0, ¬ MonotoneOn Sign.ripple (Ioo 0 δ)) ∧
      ∀ δ > 0, ∃ x ∈ Ioo 0 δ, deriv Sign.ripple x = -1) := by
  have quot : ∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      Tendsto (fun x => f x / x) (𝓝[≠] 0) (𝓝 1) := by
    intro f hf f0 d0
    have := hasDerivAt_iff_tendsto_slope.1 (d0 ▸ (hf 0).hasDerivAt)
    refine this.congr fun x => ?_
    rw [slope_def_field, f0, sub_zero, sub_zero]
  have half : ∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → deriv f 0 = 1 →
      ∃ δ > 0, ∀ x, 0 < x → x < δ → x / 2 < f x := by
    intro f hf f0 d0
    obtain ⟨δ, pos, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((quot f hf f0 d0).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
    refine ⟨δ, pos, fun x hx hδ => ?_⟩
    have := H (y := x) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx]) hx.ne'
    rw [lt_div_iff₀ hx] at this
    linarith
  have r0 : Sign.ripple 0 = 0 := by simp [Sign.ripple]
  have rd : deriv Sign.ripple 0 = 1 := Sign.ripples.2.1.deriv
  have no : ∀ δ > 0, ¬ MonotoneOn Sign.ripple (Ioo 0 δ) := by
    intro δ hδ hm
    obtain ⟨x, hx, e⟩ := falls_near δ hδ
    have := Sign.slopeSign hm (by rwa [isOpen_Ioo.interior_eq]) (Sign.ripples.1 x)
    rw [e] at this
    norm_num at this
  refine ⟨fun f hf f0 d0 => ?_, fun H => ?_, fun H => ?_, half, quot, fun _ => rfl, Sign.ripples.1,
    r0, rd, no, falls_near⟩
  · obtain ⟨δ, pos, H⟩ := half f hf f0 d0
    exact ⟨δ, pos, fun x hx hδ => (half_pos hx).trans (H x hx hδ)⟩
  · obtain ⟨δ, pos, h⟩ := H _ Sign.ripples.1 r0 rd
    exact no δ pos (h.monotoneOn.mono Ioo_subset_Ico_self)
  · obtain ⟨δ, pos, h⟩ := H _ Sign.ripples.1 r0 rd
    obtain ⟨x, hx, e⟩ := falls_near δ pos
    have := h x hx.1 hx.2
    rw [e] at this
    norm_num at this

/-- `d` is the slope of some function at every point of the line. -/
def IsSlope (d : ℝ → ℝ) : Prop := ∃ F : ℝ → ℝ, ∀ x, HasDerivAt F (d x) x

open Classical in
/-- `0` for `x < 0`, and `1` for `x ≥ 0`. -/
noncomputable def jump (x : ℝ) : ℝ := if x < 0 then 0 else 1

open Classical in
/-- `2x sin(1/x) - cos(1/x)` for `x ≠ 0`, and `0` at `0`. -/
noncomputable def swing (x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * Real.sin (1 / x) - Real.cos (1 / x)

open Classical in
/-- `1` at `0`, and `0` elsewhere. -/
noncomputable def spike (x : ℝ) : ℝ := if x = 0 then 1 else 0

/-- `x² sin(1/x)` has the slope `swing`. In Lean `1/0 = 0`, so its value at 0 is 0. -/
theorem swing_slope (x : ℝ) : HasDerivAt (fun x => x ^ 2 * Real.sin (1 / x)) (swing x) x := by
  have e : (fun x => x ^ 2 * Real.sin (1 / x)) = fun x => (Sign.ripple x - x) / 2 := by
    funext x
    simp only [Sign.ripple]
    ring
  rw [e]
  by_cases h : x = 0
  · subst h
    simpa [swing] using (Sign.ripples.2.1.sub (hasDerivAt_id' 0)).div_const 2
  · convert ((Sign.rippleAway h).sub (hasDerivAt_id' x)).div_const 2 using 1
    rw [swing, ite_eq_right h]
    ring

/-- The slope `swing` is not continuous at 0: as near to 0 as one likes it is -1. -/
theorem swing_jumps : ¬ ContinuousAt swing 0 := by
  intro hc
  have near : ∀ᶠ x in 𝓝 0, -1 < swing x :=
    hc.eventually (lt_mem_nhds (by norm_num [swing]))
  obtain ⟨δ, pos, H⟩ := Metric.eventually_nhds_iff.1 near
  obtain ⟨x, hx, e⟩ := falls_near δ pos
  have := H (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
  rw [(Sign.rippleAway hx.1.ne').deriv] at e
  rw [swing, ite_eq_right hx.1.ne'] at this
  linarith

/-- `which-can-be-slopes`: `|x|` and the third function are slopes, the first and the last are not.
Then the reasons: a slope skips no value on an interval, the first and the last skip all values
between 0 and 1, `|x|` is the slope of `x|x|/2`, and the third function is the slope of
`x² sin(1/x)`, with the value 0 at 0, and is not continuous. -/
theorem which_can_be_slopes :
    ¬ IsSlope jump ∧ IsSlope (fun x => |x|) ∧ IsSlope swing ∧ ¬ IsSlope spike ∧
    (∀ d : ℝ → ℝ, IsSlope d → ∀ a b c : ℝ, a < b → c ∈ uIcc (d a) (d b) →
      ∃ x ∈ Icc a b, d x = c) ∧
    (jump (-1) = 0 ∧ jump 0 = 1 ∧ ∀ c, 0 < c → c < 1 → ∀ x, jump x ≠ c) ∧
    (spike 0 = 1 ∧ spike 1 = 0 ∧ ∀ c, 0 < c → c < 1 → ∀ x, spike x ≠ c) ∧
    (Continuous (fun x : ℝ => |x|) ∧ ∀ x : ℝ, HasDerivAt (fun x => 1 / 2 * x * |x|) |x| x) ∧
    ((∀ x, HasDerivAt (fun x => x ^ 2 * Real.sin (1 / x)) (swing x) x) ∧
      (0 : ℝ) ^ 2 * Real.sin (1 / 0) = 0 ∧ ¬ ContinuousAt swing 0) := by
  have skip : ∀ d : ℝ → ℝ, IsSlope d → ∀ a b c : ℝ, a < b → c ∈ uIcc (d a) (d b) →
      ∃ x ∈ Icc a b, d x = c := fun d ⟨F, hF⟩ a b c ab hc =>
    Darboux.minimum ab (fun t _ => (hF t).hasDerivWithinAt) hc
  have j0 : jump (-1) = 0 := by norm_num [jump]
  have j1 : jump 0 = 1 := by norm_num [jump]
  have jc : ∀ c, 0 < c → c < 1 → ∀ x, jump x ≠ c := by
    intro c h0 h1 x
    unfold jump
    split_ifs
    · exact h0.ne
    · exact h1.ne'
  have s1 : spike 0 = 1 := by norm_num [spike]
  have s0 : spike 1 = 0 := by norm_num [spike]
  have sc : ∀ c, 0 < c → c < 1 → ∀ x, spike x ≠ c := by
    intro c h0 h1 x
    unfold spike
    split_ifs
    · exact h1.ne'
    · exact h0.ne
  have da : ∀ x : ℝ, HasDerivAt (fun x => 1 / 2 * x * |x|) |x| x := by
    have off : ∀ y : ℝ, y ≠ 0 → HasDerivAt (fun x => 1 / 2 * x * |x|) |y| y := by
      intro y hy
      rcases hy.lt_or_gt with h | h
      · convert ((hasDerivAt_id' y).const_mul (1 / 2)).mul (hasDerivAt_abs_neg h) using 1
        rw [abs_of_neg h]; ring
      · convert ((hasDerivAt_id' y).const_mul (1 / 2)).mul (hasDerivAt_abs_pos h) using 1
        rw [abs_of_pos h]; ring
    exact hasDerivAt_of_hasDerivAt_of_ne' (g := fun x => |x|) off
      (by fun_prop) (by fun_prop)
  refine ⟨fun H => ?_, ⟨_, da⟩, ⟨_, swing_slope⟩, fun H => ?_, skip, ⟨j0, j1, jc⟩, ⟨s1, s0, sc⟩,
    ⟨continuous_abs, da⟩, swing_slope, by simp, swing_jumps⟩
  · obtain ⟨x, -, e⟩ := skip _ H (-1) 0 (1 / 2) (by norm_num) (by
      rw [j0, j1]; exact mem_uIcc.2 (.inl (by norm_num)))
    exact jc _ (by norm_num) (by norm_num) x e
  · obtain ⟨x, -, e⟩ := skip _ H 0 1 (1 / 2) (by norm_num) (by
      rw [s0, s1]; exact mem_uIcc.2 (.inr (by norm_num)))
    exact sc _ (by norm_num) (by norm_num) x e

/-- `never-zero`: yes. `I` is any interval, with or without its ends, bounded or not, and `d t` is
the slope at the point `t`, one-sided at an end that belongs to `I`. The second part is the argument:
the slope has one sign everywhere. The third shows that the slope need not be continuous:
`4x + x² sin(1/x)` has a slope that is always positive and not continuous at 0. -/
theorem never_zero :
    (∀ (I : Set ℝ) (f d : ℝ → ℝ), I.OrdConnected → (∀ t ∈ I, HasDerivWithinAt f (d t) I t) →
      (∀ t ∈ I, d t ≠ 0) →
      (StrictMonoOn f I ∨ StrictAntiOn f I) ∧ ((∀ t ∈ I, 0 < d t) ∨ ∀ t ∈ I, d t < 0)) ∧
    (∀ (I : Set ℝ) (f d : ℝ → ℝ), I.OrdConnected → (∀ t ∈ I, HasDerivWithinAt f (d t) I t) →
      ∀ u ∈ I, ∀ v ∈ I, 0 < d u → d v < 0 → ∃ t ∈ uIcc u v, d t = 0) ∧
    ∃ f d : ℝ → ℝ, (∀ x, HasDerivAt f (d x) x) ∧ (∀ x, 0 < d x) ∧ ¬ ContinuousAt d 0 := by
  have mid : ∀ (I : Set ℝ) (f d : ℝ → ℝ), I.OrdConnected →
      (∀ t ∈ I, HasDerivWithinAt f (d t) I t) →
      ∀ u ∈ I, ∀ v ∈ I, 0 < d u → d v < 0 → ∃ t ∈ uIcc u v, d t = 0 := by
    intro I f d hI hf u hu v hv pu nv
    have ne : u ≠ v := by rintro rfl; exact lt_asymm pu nv
    rcases ne.lt_or_gt with l | l
    · have sub := hI.out hu hv
      rw [uIcc_of_lt l]
      exact Darboux.minimum l (fun t ht => (hf t (sub ht)).mono sub)
        (mem_uIcc.2 (.inr ⟨nv.le, pu.le⟩))
    · have sub := hI.out hv hu
      rw [uIcc_of_gt l]
      exact Darboux.minimum l (fun t ht => (hf t (sub ht)).mono sub)
        (mem_uIcc.2 (.inl ⟨nv.le, pu.le⟩))
  refine ⟨fun I f d hI hf hd => ?_, mid, ?_⟩
  · have sign : (∀ t ∈ I, 0 < d t) ∨ ∀ t ∈ I, d t < 0 := by
      by_contra! H
      obtain ⟨⟨v, hv, nv⟩, u, hu, pu⟩ := H
      obtain ⟨t, ht, e⟩ := mid I f d hI hf u hu v hv (pu.lt_of_ne (hd u hu).symm)
        (nv.lt_of_ne (hd v hv))
      exact hd t (hI.uIcc_subset hu hv ht) e
    have inner : ∀ t ∈ interior I, HasDerivAt f (d t) t := fun t ht =>
      (hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
    have cont : ContinuousOn f I := fun t ht => (hf t ht).continuousWithinAt
    refine ⟨sign.imp (fun h => ?_) fun h => ?_, sign⟩
    · exact strictMonoOn_of_deriv_pos hI.convex cont fun t ht => by
        rw [(inner t ht).deriv]; exact h t (interior_subset ht)
    · exact strictAntiOn_of_deriv_neg hI.convex cont fun t ht => by
        rw [(inner t ht).deriv]; exact h t (interior_subset ht)
  · refine ⟨fun x => 4 * x + x ^ 2 * Real.sin (1 / x), fun x => 4 + swing x, fun x => ?_,
      fun x => ?_, fun hc => swing_jumps ?_⟩
    · simpa using! ((hasDerivAt_id' x).const_mul 4).add (swing_slope x)
    · by_cases h : x = 0
      · simp [swing, h]
      · have a : |x * Real.sin (1 / x)| ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := 1 / x)) (abs_nonneg x)
          rwa [← abs_mul, ← abs_mul, mul_one_div_cancel h, abs_one] at this
        have b := Real.cos_le_one (1 / x)
        simp only [swing, ite_eq_right h]
        linarith [(abs_le.1 a).1]
    · have := hc.sub (continuousAt_const (y := (4 : ℝ)))
      refine this.congr (.of_forall fun x => ?_)
      simp

/-! ### Bounds for the way -/

/-- The space in which the drone flies. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A flight of the drone: `x t` is its place after `t` seconds. It has a velocity at every moment
between 0 and 10 and between 10 and 14, of length at most 3 and at most 5. At the time 10 itself the
velocity may change at once. -/
def Flight (x : ℝ → Space) : Prop :=
  ContinuousOn x (Icc 0 14) ∧
    (∀ t ∈ Ioo (0 : ℝ) 10, DifferentiableAt ℝ x t ∧ ‖deriv x t‖ ≤ 3) ∧
    ∀ t ∈ Ioo (10 : ℝ) 14, DifferentiableAt ℝ x t ∧ ‖deriv x t‖ ≤ 5

/-- A flight without a sudden change: the drone starts at rest, has a velocity at every moment, and
the velocity changes continuously. -/
def SmoothFlight (x : ℝ → Space) : Prop :=
  ∃ v : ℝ → Space, Continuous v ∧ (∀ t, HasDerivAt x (v t) t) ∧ v 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 10, ‖v t‖ ≤ 3) ∧ ∀ t ∈ Icc (10 : ℝ) 14, ‖v t‖ ≤ 5

theorem SmoothFlight.flight {x : ℝ → Space} (h : SmoothFlight x) : Flight x := by
  obtain ⟨v, -, d, -, h3, h5⟩ := h
  refine ⟨fun t _ => (d t).continuousAt.continuousWithinAt, fun t ht => ⟨(d t).differentiableAt, ?_⟩,
    fun t ht => ⟨(d t).differentiableAt, ?_⟩⟩
  · rw [(d t).deriv]; exact h3 t (Ioo_subset_Icc_self ht)
  · rw [(d t).deriv]; exact h5 t (Ioo_subset_Icc_self ht)

/-- The bounds: 30 after 10 seconds, at most 20 more in the next 4, and so 50 after 14. -/
theorem flight_bounds {x : ℝ → Space} (h : Flight x) :
    ‖x 10 - x 0‖ ≤ 30 ∧ ‖x 14 - x 10‖ ≤ 20 ∧ ‖x 14 - x 0‖ ≤ 50 := by
  obtain ⟨c, h3, h5⟩ := h
  have a := MeanValue.bound (by norm_num) (c.mono (Icc_subset_Icc le_rfl (by norm_num)))
    (fun t ht => (h3 t ht).1) (fun t ht => (h3 t ht).2)
  have b := MeanValue.bound (by norm_num) (c.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (fun t ht => (h5 t ht).1) (fun t ht => (h5 t ht).2)
  norm_num at a b
  have := norm_add_le (x 14 - x 10) (x 10 - x 0)
  rw [sub_add_sub_cancel] at this
  exact ⟨a, b, by linarith⟩

/-- A direction, an arrow of length 1. -/
noncomputable def ahead : Space := EuclideanSpace.single 0 1

theorem norm_ahead : ‖ahead‖ = 1 := by simp [ahead]

/-- The speed at the time `t` of a start from rest: it grows evenly from 0 to 1 in the time `η`, and
then stays 1. -/
noncomputable def speed (η t : ℝ) : ℝ := (max t 0 - max (t - η) 0) / η

/-- The way made in such a start up to the time `t`. -/
noncomputable def way (η t : ℝ) : ℝ := (max t 0 ^ 2 - max (t - η) 0 ^ 2) / (2 * η)

theorem square_slope (t : ℝ) : HasDerivAt (fun t => max t 0 ^ 2) (2 * max t 0) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun t => 2 * max t 0) (fun y hy => ?_)
    (by fun_prop) (by fun_prop) t
  rcases hy.lt_or_gt with h | h
  · rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun z hz => by simp [max_eq_right (le_of_lt hz)])
  · rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 y
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact this.congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun z hz => by simp [max_eq_left (le_of_lt hz)])

theorem way_slope {η : ℝ} (hη : 0 < η) (t : ℝ) : HasDerivAt (way η) (speed η t) t := by
  convert ((square_slope t).sub ((square_slope (t - η)).comp_sub_const t η)).div_const (2 * η) using 1
  · rfl
  · rw [speed]
    field_simp

theorem speed_early {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) : speed η t = 0 := by
  simp [speed, max_eq_right ht, max_eq_right (show t - η ≤ 0 by linarith)]

theorem speed_late {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) : speed η t = 1 := by
  rw [speed, max_eq_left (hη.le.trans ht), max_eq_left (sub_nonneg.2 ht), sub_sub_cancel,
    div_self hη.ne']

theorem speed_bounds {η : ℝ} (hη : 0 < η) (t : ℝ) : 0 ≤ speed η t ∧ speed η t ≤ 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.2 (max_le_max (by linarith) le_rfl)) hη.le
  · rw [speed, div_le_one hη]
    have : max t 0 ≤ max (t - η) 0 + η :=
      max_le (by linarith [le_max_left (t - η) 0]) (by linarith [le_max_right (t - η) 0])
    linarith

theorem way_early {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) : way η t = 0 := by
  simp [way, max_eq_right ht, max_eq_right (show t - η ≤ 0 by linarith)]

/-- In a start only the way `η/2` is lost. -/
theorem way_late {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) : way η t = t - η / 2 := by
  rw [way, max_eq_left (hη.le.trans ht), max_eq_left (sub_nonneg.2 ht)]
  field_simp
  ring

/-- A smooth flight straight on that has the largest speed allowed, except for a time shorter than
`ε` at the beginning and after 10 seconds. It misses the numbers 30 and 50 by less than `ε`. -/
theorem nearly (ε : ℝ) (hε : 0 < ε) :
    ∃ (x : ℝ → Space) (s : ℝ → ℝ), SmoothFlight x ∧
      (∀ t, HasDerivAt x (s t • ahead) t ∧ 0 ≤ s t) ∧
      (∀ t ∈ Icc ε 10, s t = 3) ∧ (∀ t ∈ Icc (10 + ε) 14, s t = 5) ∧
      30 - ε < ‖x 10 - x 0‖ ∧ 50 - ε < ‖x 14 - x 0‖ := by
  obtain ⟨η, hη, h1, h3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 3 * η ≤ ε :=
    ⟨min 1 (ε / 3), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 3)]⟩
  let p : ℝ → ℝ := fun t => 3 * way η t + 2 * way η (t - 10)
  let s : ℝ → ℝ := fun t => 3 * speed η t + 2 * speed η (t - 10)
  have hs : Continuous s := by unfold s speed; fun_prop
  have dp : ∀ t, HasDerivAt p (s t) t := fun t =>
    ((way_slope hη t).const_mul 3).add
      (((way_slope hη (t - 10)).comp_sub_const t 10).const_mul 2)
  have dx : ∀ t, HasDerivAt (fun t => p t • ahead) (s t • ahead) t := fun t =>
    (dp t).smul_const ahead
  have b := speed_bounds hη
  have pos : ∀ t, 0 ≤ s t := fun t => by
    have := (b t).1
    have := (b (t - 10)).1
    positivity
  have p0 : p 0 = 0 := by
    simp only [p, way_early hη le_rfl, way_early hη (show (0 : ℝ) - 10 ≤ 0 by norm_num)]
    norm_num
  have nrm : ∀ r : ℝ, ‖r • ahead‖ = |r| := fun r => by
    rw [norm_smul, norm_ahead, mul_one, Real.norm_eq_abs]
  refine ⟨fun t => p t • ahead, s, ⟨fun t => s t • ahead, by fun_prop, dx, ?_, fun t ht => ?_,
    fun t _ => ?_⟩, fun t => ⟨dx t, pos t⟩, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · simp only [s, speed_early hη le_rfl, speed_early hη (show (0 : ℝ) - 10 ≤ 0 by norm_num),
      mul_zero, add_zero, zero_smul]
  · rw [nrm, abs_of_nonneg (pos t)]
    simp only [s, speed_early hη (show t - 10 ≤ 0 by linarith [ht.2])]
    linarith [(b t).2]
  · rw [nrm, abs_of_nonneg (pos t)]
    simp only [s]
    linarith [(b t).2, (b (t - 10)).2]
  · simp only [s, speed_early hη (show t - 10 ≤ 0 by linarith [ht.2]),
      speed_late hη (show η ≤ t by linarith [ht.1])]
    norm_num
  · simp only [s, speed_late hη (show η ≤ t by linarith [ht.1]),
      speed_late hη (show η ≤ t - 10 by linarith [ht.1])]
    norm_num
  · simp only [p0, zero_smul, sub_zero, nrm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    simp only [p, way_early hη (show (10 : ℝ) - 10 ≤ 0 by norm_num),
      way_late hη (show η ≤ 10 by linarith)]
    linarith
  · simp only [p0, zero_smul, sub_zero, nrm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    simp only [p, way_late hη (show η ≤ 14 by linarith),
      way_late hη (show η ≤ 14 - 10 by linarith)]
    linarith

/-- `how-far-from-home`: 30 is the smallest `d` such that no flight is farther than `d` metres from
its start after 10 seconds, and 50 is the smallest such `d` after 14 seconds. The same two numbers
are the smallest if only drones count that start at rest and change their velocity continuously. In
the last 4 seconds at most 20 metres are added. A drone that flies straight on, with the largest speed
allowed except for a time as short as one likes, comes as close to 30 and 50 as one likes. If the
speed may change at once, one straight flight reaches both. -/
theorem how_far_from_home :
    IsLeast {d | ∀ x, Flight x → ‖x 10 - x 0‖ ≤ d} 30 ∧
    IsLeast {d | ∀ x, Flight x → ‖x 14 - x 0‖ ≤ d} 50 ∧
    IsLeast {d | ∀ x, SmoothFlight x → ‖x 10 - x 0‖ ≤ d} 30 ∧
    IsLeast {d | ∀ x, SmoothFlight x → ‖x 14 - x 0‖ ≤ d} 50 ∧
    (∀ x, Flight x → ‖x 14 - x 10‖ ≤ 20) ∧
    (∀ ε > 0, ∃ (x : ℝ → Space) (s : ℝ → ℝ), SmoothFlight x ∧
      (∀ t, HasDerivAt x (s t • ahead) t ∧ 0 ≤ s t) ∧
      (∀ t ∈ Icc ε 10, s t = 3) ∧ (∀ t ∈ Icc (10 + ε) 14, s t = 5) ∧
      30 - ε < ‖x 10 - x 0‖ ∧ 50 - ε < ‖x 14 - x 0‖) ∧
    ∃ x, Flight x ∧ (∀ t ∈ Icc (0 : ℝ) 10, x t = (3 * t) • ahead) ∧
      (∀ t ∈ Icc (10 : ℝ) 14, x t = (30 + 5 * (t - 10)) • ahead) ∧
      ‖x 10 - x 0‖ = 30 ∧ ‖x 14 - x 0‖ = 50 := by
  have straight : ∃ x, Flight x ∧ (∀ t ∈ Icc (0 : ℝ) 10, x t = (3 * t) • ahead) ∧
      (∀ t ∈ Icc (10 : ℝ) 14, x t = (30 + 5 * (t - 10)) • ahead) ∧
      ‖x 10 - x 0‖ = 30 ∧ ‖x 14 - x 0‖ = 50 := by
    let p : ℝ → ℝ := fun t => 3 * t + 2 * max (t - 10) 0
    have l : ∀ t ≤ 10, p t = 3 * t := fun t ht => by simp [p, ht]
    have r : ∀ t ≥ 10, p t = 30 + 5 * (t - 10) := fun t ht => by
      simp only [p, max_eq_left (sub_nonneg.2 ht)]; ring
    have dl : ∀ t < 10, HasDerivAt (fun t => p t • ahead) ((3 : ℝ) • ahead) t := fun t ht => by
      refine HasDerivAt.smul_const ?_ ahead
      have := (hasDerivAt_id' t).const_mul 3
      rw [mul_one] at this
      exact this.congr_of_eventuallyEq ((gt_mem_nhds ht).mono fun z hz => l z (le_of_lt hz))
    have dr : ∀ t > 10, HasDerivAt (fun t => p t • ahead) ((5 : ℝ) • ahead) t := fun t ht => by
      refine HasDerivAt.smul_const ?_ ahead
      have := (((hasDerivAt_id' t).sub_const 10).const_mul 5).const_add 30
      rw [mul_one] at this
      exact this.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun z hz => r z (le_of_lt hz))
    refine ⟨fun t => p t • ahead, ⟨by fun_prop, fun t ht => ⟨(dl t ht.2).differentiableAt, ?_⟩,
      fun t ht => ⟨(dr t ht.1).differentiableAt, ?_⟩⟩, fun t ht => by simp only [l t ht.2],
      fun t ht => by simp only [r t ht.1], ?_, ?_⟩
    · rw [(dl t ht.2).deriv, norm_smul, norm_ahead]; norm_num
    · rw [(dr t ht.1).deriv, norm_smul, norm_ahead]; norm_num
    · simp only [l 10 le_rfl, l 0 (by norm_num)]
      rw [← sub_smul, norm_smul, norm_ahead]; norm_num
    · simp only [r 14 (by norm_num), l 0 (by norm_num)]
      rw [← sub_smul, norm_smul, norm_ahead]; norm_num
  have least10 : ∀ d, (∀ x, SmoothFlight x → ‖x 10 - x 0‖ ≤ d) → 30 ≤ d := fun d hd =>
    le_of_forall_pos_lt_add fun ε hε => by
      obtain ⟨x, -, hx, -, -, -, h, -⟩ := nearly ε hε
      linarith [hd x hx]
  have least14 : ∀ d, (∀ x, SmoothFlight x → ‖x 14 - x 0‖ ≤ d) → 50 ≤ d := fun d hd =>
    le_of_forall_pos_lt_add fun ε hε => by
      obtain ⟨x, -, hx, -, -, -, -, h⟩ := nearly ε hε
      linarith [hd x hx]
  exact ⟨⟨fun x hx => (flight_bounds hx).1, fun d hd => least10 d fun x hx => hd x hx.flight⟩,
    ⟨fun x hx => (flight_bounds hx).2.2, fun d hd => least14 d fun x hx => hd x hx.flight⟩,
    ⟨fun x hx => (flight_bounds hx.flight).1, fun d hd => least10 d hd⟩,
    ⟨fun x hx => (flight_bounds hx.flight).2.2, fun d hd => least14 d hd⟩,
    fun x hx => (flight_bounds hx).2.1, nearly, straight⟩

/-- Once round the circle, in the plane `ℂ`. -/
noncomputable def round (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- For every direction `u` a motion in the plane that comes back to its start has a moment between
at which its velocity is a multiple of `u`. The velocity is asked for only between `a` and `b`. -/
theorem some_moment (a b : ℝ) (x v : ℝ → ℂ) (ab : a < b) (hc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t) (e : x b = x a) (u : ℂ) (hu : u ≠ 0) :
    ∃ t ∈ Ioo a b, ∃ c : ℝ, v t = c • u := by
  -- the coordinate across the direction `u`
  have d : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (x t / u).im) (v t / u).im t := fun t ht =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hx t ht).div_const u)
  obtain ⟨t, ht, h⟩ := MeanValue.rolle (f := fun t => (x t / u).im) ab
    (Complex.continuous_im.comp_continuousOn (hc.div_const u))
    (fun t ht => (d t ht).differentiableAt) (by simp only [e])
  rw [(d t ht).deriv] at h
  refine ⟨t, ht, (v t / u).re, ?_⟩
  have r : (((v t / u).re : ℝ) : ℂ) = v t / u := Complex.ext (by simp) (by simp [h])
  rw [Complex.real_smul, r, div_mul_cancel₀ _ hu]

/-- `back-home`: yes. The plane is `ℂ`, with the coordinates `re` and `im`. Between the start and the
return the second coordinate of the velocity is 0 at some moment, that is, the velocity is a multiple
of the first axis: horizontal, or 0. The same holds for every direction `u`. But once round the
circle the speed is always 1: the two coordinates `cos t` and `sin t` each have a moment between at
which their slope is 0, and at no moment both slopes are 0. -/
theorem back_home :
    (∀ (a b : ℝ) (x v : ℝ → ℂ), a < b → ContinuousOn x (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt x (v t) t) → x b = x a →
      (∃ t ∈ Ioo a b, (v t).im = 0 ∧ HasDerivAt (fun t => (x t).im) 0 t ∧ ∃ c : ℝ, v t = c • 1) ∧
      ∀ u : ℂ, u ≠ 0 → ∃ t ∈ Ioo a b, ∃ c : ℝ, v t = c • u) ∧
    (round (2 * Real.pi) = round 0 ∧
      ∀ t, HasDerivAt round (Complex.I * round t) t ∧ ‖Complex.I * round t‖ = 1 ∧ ‖round t‖ = 1) ∧
    (∀ t, (round t).re = Real.cos t ∧ (round t).im = Real.sin t) ∧
    (∃ t ∈ Ioo 0 (2 * Real.pi), HasDerivAt (fun t => (round t).re) 0 t) ∧
    (∃ t ∈ Ioo 0 (2 * Real.pi), HasDerivAt (fun t => (round t).im) 0 t) ∧
    ¬ ∃ t, HasDerivAt (fun t => (round t).re) 0 t ∧ HasDerivAt (fun t => (round t).im) 0 t := by
  obtain ⟨-, ends, C, -⟩ := MeanValue.circle
  have ends : round (2 * Real.pi) = round 0 := sub_eq_zero.1 ends
  have d : ∀ t, HasDerivAt round (Complex.I * round t) t := fun t => (C t).1
  have n1 : ∀ t, ‖round t‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have n : ∀ t, ‖Complex.I * round t‖ = 1 := fun t => by rw [norm_mul, Complex.norm_I, one_mul, n1]
  have re : ∀ t, (round t).re = Real.cos t := Complex.exp_ofReal_mul_I_re
  have im : ∀ t, (round t).im = Real.sin t := Complex.exp_ofReal_mul_I_im
  have fre : (fun t => (round t).re) = Real.cos := funext re
  have fim : (fun t => (round t).im) = Real.sin := funext im
  refine ⟨fun a b x v ab hc hx e => ⟨?_, some_moment a b x v ab hc hx e⟩,
    ⟨ends, fun t => ⟨d t, n t, n1 t⟩⟩, fun t => ⟨re t, im t⟩, ?_, ?_, ?_⟩
  · obtain ⟨t, ht, c, h⟩ := some_moment a b x v ab hc hx e 1 one_ne_zero
    have i : (v t).im = 0 := by rw [h]; simp
    have dt : HasDerivAt (fun t => (x t).im) (v t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hx t ht)
    exact ⟨t, ht, i, i ▸ dt, c, h⟩
  · refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [fre]
    simpa using Real.hasDerivAt_cos Real.pi
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [fim]
    simpa using Real.hasDerivAt_sin (Real.pi / 2)
  · rintro ⟨t, hr, hi⟩
    rw [fre] at hr
    rw [fim] at hi
    have a := hr.unique (Real.hasDerivAt_cos t)
    have b := hi.unique (Real.hasDerivAt_sin t)
    have := Real.sin_sq_add_cos_sq t
    rw [← b, neg_eq_zero.1 a.symm] at this
    norm_num at this

end Arche.Drills.Items.UnderYourFeet
