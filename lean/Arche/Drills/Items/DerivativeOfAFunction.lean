import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Filter Topology

namespace Arche.Drills.Items.DerivativeOfAFunction

/-!
Certificates for the drills of `library/drills/ana.deriv.derivative.yaml`.

`HasDerivAt f c x` is Mathlib's "`f` has the derivative `c` at `x`" for functions on the whole line, and
`HasDerivWithinAt f c s x` the same for a function on the set `s`, where only steps that stay in `s`
count. That the first is the definition by an error small compared with the step is `which_says_it`.
-/

/-- The condition `P h` holds for all small `h`. -/
def ForSmall (P : ℝ → Prop) : Prop := ∃ δ > 0, ∀ h, |h| < δ → P h

theorem forSmall_iff {P : ℝ → Prop} : ForSmall P ↔ ∀ᶠ h in 𝓝 0, P h := by
  simp [ForSmall, Metric.eventually_nhds_iff]

/-- A derivative at `0` of a function with the value `0` there is the limit of `f h / h`. -/
theorem deriv_zero_iff {f : ℝ → ℝ} (h0 : f 0 = 0) (c : ℝ) :
    HasDerivAt f c 0 ↔ Tendsto (fun h => f h / h) (𝓝[≠] 0) (𝓝 c) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp [h0, div_eq_inv_mul]

/-- Steps `h > 0` below any bound with `sin (1/h) = 1`, and others with `sin (1/h) = -1`, and others
with `sin (1/h) = 0`. -/
theorem sine_steps (δ : ℝ) (hδ : 0 < δ) :
    (∃ h, 0 < h ∧ h < δ ∧ Real.sin (1 / h) = 1) ∧
    (∃ h, 0 < h ∧ h < δ ∧ Real.sin (1 / h) = -1) ∧
    (∃ h, 0 < h ∧ h < δ ∧ Real.sin (1 / h) = 0) := by
  have key : ∀ a : ℝ, 0 < a → ∃ h, 0 < h ∧ h < δ ∧ Real.sin (1 / h) = Real.sin a := by
    intro a ha
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hpi := Real.two_le_pi
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hlt : 1 / δ < a + n * (2 * Real.pi) := by nlinarith
    have hpos : 0 < a + n * (2 * Real.pi) := by positivity
    refine ⟨1 / (a + n * (2 * Real.pi)), by positivity, ?_, ?_⟩
    · exact (one_div_lt hpos hδ).2 hlt
    · rw [one_div_one_div, Real.sin_add_nat_mul_two_pi]
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · simpa using key (Real.pi / 2) (by positivity)
  · have h := key (Real.pi / 2 + Real.pi) (by positivity)
    rwa [Real.sin_add_pi, Real.sin_pi_div_two] at h
  · simpa using key Real.pi hpi

/-- There is no derivative at `0` for `|x|`. -/
theorem abs_no_deriv (c : ℝ) : ¬ HasDerivAt (fun x : ℝ => |x|) c 0 := fun h =>
  not_differentiableAt_abs_zero h.differentiableAt

/-! ### Is there a speed now? -/

/-- The place of the car with the steady speed `b` that is level with you, at `3²` metres, at the
moment `3`. -/
def car (b t : ℝ) : ℝ := 3 ^ 2 + b * (t - 3)

/-- The car is behind you at all moments `t ≥ 0` shortly before `3`, and ahead of you at all moments
shortly after. -/
def Overtakes (b : ℝ) : Prop :=
  ∃ δ > 0, (∀ t, 0 ≤ t → 3 - δ < t → t < 3 → car b t < t ^ 2) ∧
    ∀ t, 3 < t → t < 3 + δ → t ^ 2 < car b t

/-- Drill `ana.deriv.derivative/overtake`. The car overtakes exactly for `b > 6`, and this is none of
the other three conditions. The lead of the car after a further time `h` is `h(b - 6 - h)`. With `b = 6`
the car is behind at every other moment. With `b = 4`, more than your average speed `3` in the first
three seconds, you overtake the car. Your speed at the moment `3` is `6`. -/
theorem overtake :
    (∀ b, Overtakes b ↔ b > 6) ∧
    ¬ (∀ b, Overtakes b ↔ b ≥ 6) ∧ ¬ (∀ b, Overtakes b ↔ b > 3) ∧ ¬ (∀ b, Overtakes b ↔ b > 9) ∧
    (∀ b h, (3 + h) ^ 2 = 9 + 6 * h + h ^ 2 ∧ car b (3 + h) = 9 + b * h ∧
      car b (3 + h) - (3 + h) ^ 2 = h * (b - 6 - h)) ∧
    (∀ t, t ≠ 3 → car 6 t < t ^ 2) ∧
    (((3 : ℝ) ^ 2 - 0 ^ 2) / 3 = 3 ∧
      ∃ δ > 0, (∀ t, 3 - δ < t → t < 3 → t ^ 2 < car 4 t) ∧
        ∀ t, 3 < t → t < 3 + δ → car 4 t < t ^ 2) ∧
    HasDerivAt (fun t : ℝ => t ^ 2) 6 3 := by
  have main : ∀ b, Overtakes b ↔ b > 6 := by
    intro b
    constructor
    · rintro ⟨δ, hδ, -, h⟩
      have := h (3 + δ / 2) (by linarith) (by linarith)
      unfold car at this
      by_contra hb
      nlinarith
    · intro hb
      refine ⟨b - 6, by linarith, fun t _ _ h2 => ?_, fun t h1 h2 => ?_⟩ <;> unfold car <;> nlinarith
  refine ⟨main, fun h => ?_, fun h => ?_, fun h => ?_, fun b h => ?_, fun t ht => ?_, ?_, ?_⟩
  · have := (main 6).1 ((h 6).2 le_rfl); linarith
  · have := (main 4).1 ((h 4).2 (by norm_num)); linarith
  · have := (h 7).1 ((main 7).2 (by norm_num)); linarith
  · unfold car; refine ⟨by ring, by ring, by ring⟩
  · unfold car; have := sq_pos_of_ne_zero (sub_ne_zero.2 ht); nlinarith
  · refine ⟨by norm_num, 1, one_pos, fun t _ _ => ?_, fun t _ _ => ?_⟩ <;> unfold car <;> nlinarith
  · have := hasDerivAt_pow 2 (3 : ℝ)
    norm_num at this
    exact this

/-- Drill `ana.deriv.derivative/at-zero`. `x|x|` and `x² sin(1/x)` have a derivative at `0`, namely
`0`; `|x|` and `x sin(1/x)` have none. (The functions with a sine have the value `0` at `0`; in Lean
this is so because `1/0 = 0` there.) Also the quotients of the notes and of the explanation: `|h|`, then
`1` and `-1`, then `sin(1/h)`, which is `1` and `-1` for steps as small as one likes, then `h sin(1/h)`,
which is at most `|h|` in absolute value. -/
theorem at_zero :
    (HasDerivAt (fun x : ℝ => x * |x|) 0 0 ∧
      (¬ ∃ c, HasDerivAt (fun x : ℝ => |x|) c 0) ∧
      (¬ ∃ c, HasDerivAt (fun x : ℝ => x * Real.sin (1 / x)) c 0) ∧
      HasDerivAt (fun x : ℝ => x ^ 2 * Real.sin (1 / x)) 0 0) ∧
    ((0 : ℝ) * Real.sin (1 / 0) = 0 ∧ (0 : ℝ) ^ 2 * Real.sin (1 / 0) = 0) ∧
    (∀ h : ℝ, h ≠ 0 → h * |h| / h = |h|) ∧
    ((∀ h : ℝ, 0 < h → |h| / h = 1) ∧ ∀ h : ℝ, h < 0 → |h| / h = -1) ∧
    ((∀ h : ℝ, h ≠ 0 → h * Real.sin (1 / h) / h = Real.sin (1 / h)) ∧
      ∀ δ > 0, (∃ h, 0 < h ∧ h < δ ∧ Real.sin (1 / h) = 1) ∧
        ∃ h, 0 < h ∧ h < δ ∧ Real.sin (1 / h) = -1) ∧
    (∀ h : ℝ, h ≠ 0 → h ^ 2 * Real.sin (1 / h) / h = h * Real.sin (1 / h) ∧
      |h * Real.sin (1 / h)| ≤ |h|) := by
  have q1 : ∀ h : ℝ, h ≠ 0 → h * |h| / h = |h| := fun h hh => by field_simp
  have q3 : ∀ h : ℝ, h ≠ 0 → h * Real.sin (1 / h) / h = Real.sin (1 / h) := fun h hh =>
    mul_div_cancel_left₀ _ hh
  have q4 : ∀ h : ℝ, h ≠ 0 → h ^ 2 * Real.sin (1 / h) / h = h * Real.sin (1 / h) := fun h hh => by
    rw [pow_two, mul_assoc, mul_div_cancel_left₀ _ hh]
  have b4 : ∀ h : ℝ, |h * Real.sin (1 / h)| ≤ |h| := fun h => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg h) (Real.abs_sin_le_one _)
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ⟨⟨?_, fun ⟨c, hc⟩ => abs_no_deriv c hc, ?_, ?_⟩, by simp, q1,
    ⟨fun h hh => by rw [abs_of_pos hh, div_self hh.ne'],
      fun h hh => by rw [abs_of_neg hh, neg_div, div_self hh.ne]⟩,
    ⟨q3, fun δ hδ => ⟨(sine_steps δ hδ).1, (sine_steps δ hδ).2.1⟩⟩, fun h hh => ⟨q4 h hh, b4 h⟩⟩
  · rw [deriv_zero_iff (by simp)]
    exact habs.congr' (eventually_mem_nhdsWithin.mono fun h hh => (q1 h hh).symm)
  · rintro ⟨c, hc⟩
    rw [deriv_zero_iff (by simp), Metric.tendsto_nhdsWithin_nhds] at hc
    obtain ⟨δ, hδ, h⟩ := hc 1 one_pos
    obtain ⟨⟨u, u0, u1, u2⟩, ⟨v, v0, v1, v2⟩, -⟩ := sine_steps δ hδ
    have hu := h (x := u) u0.ne' (by simpa [abs_of_pos u0] using u1)
    have hv := h (x := v) v0.ne' (by simpa [abs_of_pos v0] using v1)
    rw [q3 u u0.ne', u2, Real.dist_eq, abs_lt] at hu
    rw [q3 v v0.ne', v2, Real.dist_eq, abs_lt] at hv
    linarith [hu.2, hv.1]
  · rw [deriv_zero_iff (by simp)]
    refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun h hh => (q4 h hh).symm) ?_
    exact squeeze_zero_norm (fun h => b4 h) habs

/-! ### Calculate with the line -/

/-- On an interval with more than one point, a function has at most one derivative at a point. -/
theorem unique_on_interval {s : Set ℝ} (hs : s.OrdConnected) (hn : s.Nontrivial) {x : ℝ}
    (hx : x ∈ s) {f : ℝ → ℝ} {c d : ℝ} (hc : HasDerivWithinAt f c s x)
    (hd : HasDerivWithinAt f d s x) : c = d := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
  have hi : (interior s).Nonempty := (Set.nonempty_Ioo.2 hab).mono
    (interior_maximal (Set.Ioo_subset_Icc_self.trans (hs.out ha hb)) isOpen_Ioo)
  exact (uniqueDiffWithinAt_convex hs.convex hi (subset_closure hx)).eq_deriv s hc hd

/-- Drill `ana.deriv.derivative/product-numbers`. For all functions on an interval `s` that contains
`5`, with the values `2`, `4` and the derivatives `3`, `-1` at `5`, the three derivatives at `5` are
`10`, `17`, `12`, and no other numbers. There are such functions, and the three products of the
explanation are right. -/
theorem product_numbers :
    (∀ (s : Set ℝ) (f g : ℝ → ℝ), s.OrdConnected → s.Nontrivial → 5 ∈ s →
      f 5 = 2 → g 5 = 4 → HasDerivWithinAt f 3 s 5 → HasDerivWithinAt g (-1) s 5 →
      (∀ c, HasDerivWithinAt (fun x => f x * g x) c s 5 ↔ c = 10) ∧
      (∀ c, HasDerivWithinAt (fun x => x * f x) c s 5 ↔ c = 17) ∧
      (∀ c, HasDerivWithinAt (fun x => f x ^ 2) c s 5 ↔ c = 12)) ∧
    (∃ f g : ℝ → ℝ, f 5 = 2 ∧ g 5 = 4 ∧ HasDerivAt f 3 5 ∧ HasDerivAt g (-1) 5) ∧
    (∀ h : ℝ, (2 + 3 * h) * (4 - h) = 8 + 10 * h - 3 * h ^ 2 ∧
      (5 + h) * (2 + 3 * h) = 10 + 17 * h + 3 * h ^ 2 ∧
      (2 + 3 * h) ^ 2 = 4 + 12 * h + 9 * h ^ 2) := by
  refine ⟨fun s f g hs hn h5 hf hg hf' hg' => ?_, ?_, fun h => ⟨by ring, by ring, by ring⟩⟩
  · have e : ∀ {F : ℝ → ℝ} {d : ℝ}, HasDerivWithinAt F d s 5 →
        ∀ c, HasDerivWithinAt F c s 5 ↔ c = d := fun hF c =>
      ⟨fun hc => unique_on_interval hs hn h5 hc hF, fun hc => hc ▸ hF⟩
    refine ⟨e ?_, e ?_, e ?_⟩
    · exact (hf'.fun_mul hg').congr_deriv (by rw [hf, hg]; norm_num)
    · exact ((hasDerivWithinAt_id (5 : ℝ) s).fun_mul hf').congr_deriv (by simp [hf]; norm_num)
    · exact (hf'.fun_pow 2).congr_deriv (by simp [hf]; norm_num)
  · refine ⟨fun x => 3 * (x - 5) + 2, fun x => -1 * (x - 5) + 4, by norm_num, by norm_num, ?_, ?_⟩
    · simpa using (((hasDerivAt_id (5 : ℝ)).sub_const 5).const_mul 3).add_const 2
    · simpa using (((hasDerivAt_id (5 : ℝ)).sub_const 5).const_mul (-1)).add_const 4

/-- Drill `ana.deriv.derivative/smallest-at-end`. It need not be `0`: the function `x` on the numbers
from `0` to `1` has its smallest value at `0` and the derivative `1` there, and no other. One learns
exactly that the derivative is `≥ 0`: it is never negative, and each `c ≥ 0` occurs. For a function on
any set `s` that contains all points near `x` on both sides, the derivative at a smallest value is
`0`. -/
theorem smallest_at_end :
    (¬ ∀ (f : ℝ → ℝ) (c : ℝ), (∀ x ∈ Set.Icc (0 : ℝ) 1, f 0 ≤ f x) →
      HasDerivWithinAt f c (Set.Icc 0 1) 0 → c = 0) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ x) ∧
      ∀ c, HasDerivWithinAt (fun x : ℝ => x) c (Set.Icc 0 1) 0 ↔ c = 1) ∧
    (∀ c : ℝ, 0 ≤ c ↔ ∃ f : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, f 0 ≤ f x) ∧
      HasDerivWithinAt f c (Set.Icc 0 1) 0) ∧
    (∀ (s : Set ℝ) (f : ℝ → ℝ) (x c : ℝ), (∃ δ > 0, ∀ h, |h| < δ → x + h ∈ s) →
      (∀ y ∈ s, f x ≤ f y) → HasDerivWithinAt f c s x → c = 0) := by
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Set.Icc 0 1) 0 := hasDerivWithinAt_id 0 _
  refine ⟨fun h => one_ne_zero (h (fun x => x) 1 (fun x hx => hx.1) hid),
    ⟨fun x hx => hx.1, fun c => ⟨fun hc => ?_, fun hc => hc ▸ hid⟩⟩,
    fun c => ⟨fun hc => ⟨fun x => c * x, fun x hx => ?_, ?_⟩, ?_⟩, ?_⟩
  · exact unique_on_interval Set.ordConnected_Icc
      ⟨0, by simp, 1, by simp, zero_ne_one⟩ (by simp) hc hid
  · simpa using mul_nonneg hc hx.1
  · simpa using hid.const_mul c
  · rintro ⟨f, hf, hc⟩
    have h1 := (hc.mono Set.Ioc_subset_Icc_self)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
    have : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT one_pos]; infer_instance
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun y hy => ?_)
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.2 (hf y ⟨hy.1.le, hy.2⟩)) hy.1.le
  · rintro s f x c ⟨δ, hδ, hs⟩ hf hc
    have hn : s ∈ 𝓝 x := Metric.mem_nhds_iff.2 ⟨δ, hδ, fun y hy => by
      simpa using hs (y - x) (by simpa [Real.dist_eq] using hy)⟩
    have hm : IsLocalMin f x := Filter.mem_of_superset hn hf
    exact hm.hasDerivAt_eq_zero (hc.hasDerivAt hn)

/-- Drill `ana.deriv.derivative/chain-gap`. Here `k(h) = g(x + h) - g(x)`.
First, line 0 is right: `k → 0`. Second, line 1 is right for a step with `k ≠ 0`, but the
quotient that it uses need not exist: it is false that `k ≠ 0` for all small `h ≠ 0`. With a constant `g`
all `k` are `0`, and for `x² sin(1/x)` at `0`, which is not constant near `0`, there are such steps below
any bound. Third, lines 2 and 3 do follow if `k ≠ 0` for all small `h ≠ 0`. Fourth, the rule is right
without that assumption, and the repair works: `r(k)` is small compared with `h`, where
`r(k) = f(y + k) - f(y) - f'(y) k`. -/
theorem chain_gap :
    (∀ (g : ℝ → ℝ) (x b : ℝ), HasDerivAt g b x →
      Tendsto (fun h => g (x + h) - g x) (𝓝[≠] 0) (𝓝 0)) ∧
    ((∀ (f g : ℝ → ℝ) (x h : ℝ), g (x + h) - g x ≠ 0 →
        (f (g (x + h)) - f (g x)) / h =
          (f (g x + (g (x + h) - g x)) - f (g x)) / (g (x + h) - g x) * ((g (x + h) - g x) / h)) ∧
      (¬ ∀ (g : ℝ → ℝ) (x b : ℝ), HasDerivAt g b x →
        ForSmall fun h => h ≠ 0 → g (x + h) - g x ≠ 0) ∧
      (∀ a x : ℝ, HasDerivAt (fun _ : ℝ => a) 0 x ∧
        ∀ h, (fun _ : ℝ => a) (x + h) - (fun _ : ℝ => a) x = 0) ∧
      (∃ g : ℝ → ℝ, HasDerivAt g 0 0 ∧ ∀ δ > 0,
        (∃ h, 0 < h ∧ h < δ ∧ g (0 + h) - g 0 = 0) ∧ ∃ h, 0 < h ∧ h < δ ∧ g (0 + h) - g 0 ≠ 0)) ∧
    (∀ (f g : ℝ → ℝ) (x a b : ℝ), HasDerivAt g b x → HasDerivAt f a (g x) →
      (ForSmall fun h => h ≠ 0 → g (x + h) - g x ≠ 0) →
      Tendsto (fun h => (f (g x + (g (x + h) - g x)) - f (g x)) / (g (x + h) - g x))
        (𝓝[≠] 0) (𝓝 a) ∧
      Tendsto (fun h => (g (x + h) - g x) / h) (𝓝[≠] 0) (𝓝 b) ∧
      Tendsto (fun h => (f (g x + (g (x + h) - g x)) - f (g x)) / (g (x + h) - g x) *
        ((g (x + h) - g x) / h)) (𝓝[≠] 0) (𝓝 (a * b))) ∧
    (∀ (f g : ℝ → ℝ) (x a b : ℝ), HasDerivAt g b x → HasDerivAt f a (g x) →
      HasDerivAt (fun t => f (g t)) (a * b) x ∧
      Tendsto (fun h => (f (g x + (g (x + h) - g x)) - f (g x) - a * (g (x + h) - g x)) / h)
        (𝓝[≠] 0) (𝓝 0)) := by
  have quot : ∀ {g : ℝ → ℝ} {x b : ℝ}, HasDerivAt g b x →
      Tendsto (fun h => (g (x + h) - g x) / h) (𝓝[≠] 0) (𝓝 b) := fun hg => by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hg
  have line0 : ∀ (g : ℝ → ℝ) (x b : ℝ), HasDerivAt g b x →
      Tendsto (fun h => g (x + h) - g x) (𝓝[≠] 0) (𝓝 0) := fun g x b hg => by
    have h1 : Tendsto (fun h => x + h) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      simpa using ((continuous_const_add x).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hg.continuousAt.tendsto.comp h1).sub_const (g x)
  refine ⟨line0, ⟨fun f g x h hk => ?_, fun H => ?_, fun a x => ⟨hasDerivAt_const x a, by simp⟩,
    fun x => x ^ 2 * Real.sin (1 / x), at_zero.1.2.2.2, fun δ hδ => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [add_sub_cancel, div_mul_div_cancel₀ hk]
  · obtain ⟨δ, hδ, h⟩ := H (fun _ => 0) 0 0 (hasDerivAt_const 0 0)
    exact h (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith) (by linarith) (by simp)
  · obtain ⟨h, h0, h1, h2⟩ := (sine_steps δ hδ).2.2
    exact ⟨h, h0, h1, by simp only [zero_add, h2]; simp⟩
  · obtain ⟨h, h0, h1, h2⟩ := (sine_steps δ hδ).1
    exact ⟨h, h0, h1, by simp only [zero_add, h2]; simp [h0.ne']⟩
  · intro f g x a b hg hf hk
    have hk' : ∀ᶠ h in 𝓝[≠] (0 : ℝ), g (x + h) - g x ∈ ({0}ᶜ : Set ℝ) := by
      filter_upwards [(forSmall_iff.1 hk).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
        with h h1 h2 using h1 h2
    have first := (quot hf).comp (tendsto_nhdsWithin_iff.2 ⟨line0 g x b hg, hk'⟩)
    exact ⟨first, quot hg, first.mul (quot hg)⟩
  · intro f g x a b hg hf
    have hcomp : HasDerivAt (fun t => f (g t)) (a * b) x := hf.comp x hg
    refine ⟨hcomp, ?_⟩
    have := (quot hcomp).sub ((quot hg).const_mul a)
    rw [sub_self] at this
    refine this.congr fun h => ?_
    rw [add_sub_cancel]; ring

/-! ### Small, and small compared with the step -/

/-- For a function on the line, the error `f(x + h) - f(x) - c h` tends to `0` exactly if `f` is
continuous at `x`, whatever `c` is. -/
theorem error_iff_continuous (f : ℝ → ℝ) (x c : ℝ) :
    Tendsto (fun h => f (x + h) - f x - c * h) (𝓝[≠] 0) (𝓝 0) ↔ ContinuousAt f x := by
  have hc : Tendsto (fun h : ℝ => f x + c * h) (𝓝[≠] 0) (𝓝 (f x)) := by
    have : Continuous fun h : ℝ => f x + c * h := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun h => f (x + h) - f x - c * h) (𝓝[≠] 0) (𝓝 0) ↔
      Tendsto (fun h => f (x + h)) (𝓝[≠] 0) (𝓝 (f x)) := by
    constructor <;> intro h
    · simpa using h.add hc
    · simpa [sub_sub] using h.sub hc
  have h2 : ContinuousAt (fun h => f (x + h)) 0 ↔ ContinuousAt f x := by
    constructor <;> intro h
    · have h3 : ContinuousAt (fun y => f (x + (y - x))) x :=
        ContinuousAt.comp (g := fun h => f (x + h)) (f := fun y : ℝ => y - x)
          (by simpa using h) (by fun_prop)
      simpa using h3
    · exact ContinuousAt.comp (g := f) (f := fun h : ℝ => x + h) (by simpa using h) (by fun_prop)
  rw [h1, ← h2, continuousAt_iff_punctured_nhds, add_zero]

/-- Drill `ana.deriv.derivative/error-goes`. It need not be so: for `f(x) = x` and `c = 7`, at every
point `x`, the error is `-6h` and tends to `0`, divided by `h` it is `-6`, and `7` is not the derivative.
For every `f`, `x` and `c` the condition says exactly that `f` is continuous at `x`; and `c` is the
derivative exactly if the error divided by `h` tends to `0`. -/
theorem error_goes :
    (¬ ∀ (f : ℝ → ℝ) (x c : ℝ), Tendsto (fun h => f (x + h) - f x - c * h) (𝓝[≠] 0) (𝓝 0) →
      HasDerivAt f c x) ∧
    (∀ x : ℝ, (∀ h : ℝ, (x + h) - x - 7 * h = -6 * h) ∧
      Tendsto (fun h : ℝ => (x + h) - x - 7 * h) (𝓝[≠] 0) (𝓝 0) ∧
      (∀ h : ℝ, h ≠ 0 → ((x + h) - x - 7 * h) / h = -6) ∧ ¬ HasDerivAt (fun y : ℝ => y) 7 x) ∧
    (∀ (f : ℝ → ℝ) (x c : ℝ),
      Tendsto (fun h => f (x + h) - f x - c * h) (𝓝[≠] 0) (𝓝 0) ↔ ContinuousAt f x) ∧
    (∀ (f : ℝ → ℝ) (x c : ℝ),
      HasDerivAt f c x ↔ Tendsto (fun h => (f (x + h) - f x - c * h) / h) (𝓝[≠] 0) (𝓝 0)) := by
  have ex : ∀ x : ℝ, Tendsto (fun h : ℝ => (x + h) - x - 7 * h) (𝓝[≠] 0) (𝓝 0) := fun x =>
    (error_iff_continuous (fun y => y) x 7).2 continuousAt_id
  have no : ∀ x : ℝ, ¬ HasDerivAt (fun y : ℝ => y) 7 x := fun x h => by
    have := h.unique (hasDerivAt_id' x); norm_num at this
  refine ⟨fun H => no 0 (H _ 0 7 (ex 0)), fun x => ⟨fun h => by ring, ex x, fun h hh => ?_, no x⟩,
    error_iff_continuous, fun f x c => ?_⟩
  · field_simp; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
    refine tendsto_congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
    have : h ≠ 0 := hh
    simp only [smul_eq_mul]; field_simp

/-- The error `r(h) = f(x + h) - f(x) - c h`. -/
def err (f : ℝ → ℝ) (x c h : ℝ) : ℝ := f (x + h) - f x - c * h

/-- Drill `ana.deriv.derivative/which-says-it`. Option 2 is necessary and sufficient for `f'(x) = c`,
for all `f`, `x` and `c`. Option 0 is necessary but not sufficient: for `f(x) = x` it holds for every
`c`. Options 1 and 3 are sufficient but not necessary: both fail for `2x²` at `0` with the derivative
`0`. Option 3 says that the graph near `x` is a piece of a line. For `h ≠ 0` the quotient is
`c + r(h)/h`, and it tends to `c` exactly if `r(h)/h` tends to `0`. -/
theorem which_says_it :
    (∀ f x c, HasDerivAt f c x ↔ ∀ ε > 0, ForSmall fun h => |err f x c h| ≤ ε * |h|) ∧
    ((∀ f x c, HasDerivAt f c x → Tendsto (err f x c) (𝓝[≠] 0) (𝓝 0)) ∧
      (∀ x c, Tendsto (err (fun y => y) x c) (𝓝[≠] 0) (𝓝 0)) ∧
      ¬ ∀ f x c, Tendsto (err f x c) (𝓝[≠] 0) (𝓝 0) → HasDerivAt f c x) ∧
    ((∀ f x c, (ForSmall fun h => |err f x c h| ≤ h ^ 2) → HasDerivAt f c x) ∧
      HasDerivAt (fun y : ℝ => 2 * y ^ 2) 0 0 ∧
      ¬ ForSmall fun h => |err (fun y => 2 * y ^ 2) 0 0 h| ≤ h ^ 2) ∧
    ((∀ f x c, (ForSmall fun h => err f x c h = 0) → HasDerivAt f c x) ∧
      (¬ ForSmall fun h => err (fun y => 2 * y ^ 2) 0 0 h = 0) ∧
      ∀ f x c, (ForSmall fun h => err f x c h = 0) ↔ ForSmall fun h => f (x + h) = f x + c * h) ∧
    ((∀ f x c h, h ≠ 0 → (f (x + h) - f x) / h = c + err f x c h / h) ∧
      ∀ f x c, Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 c) ↔
        Tendsto (fun h => err f x c h / h) (𝓝[≠] 0) (𝓝 0)) := by
  have key : ∀ f x c, HasDerivAt f c x ↔ ∀ ε > 0, ForSmall fun h => |err f x c h| ≤ ε * |h| := by
    intro f x c
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    simp only [forSmall_iff, err, Real.norm_eq_abs, smul_eq_mul, mul_comm c, gt_iff_lt]
  have sq : ∀ f x c, (ForSmall fun h => |err f x c h| ≤ h ^ 2) → HasDerivAt f c x := by
    rintro f x c ⟨δ, hδ, h⟩
    refine (key f x c).2 fun ε hε => ⟨min δ ε, lt_min hδ hε, fun t ht => ?_⟩
    refine (h t (ht.trans_le (min_le_left _ _))).trans ?_
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (ht.le.trans (min_le_right _ _)) (abs_nonneg t)
  have e2 : ∀ h : ℝ, err (fun y => 2 * y ^ 2) 0 0 h = 2 * h ^ 2 := fun h => by simp [err]
  have no1 : ¬ ForSmall fun h => |err (fun y => 2 * y ^ 2) 0 0 h| ≤ h ^ 2 := by
    rintro ⟨δ, hδ, h⟩
    have := h (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    simp only [e2] at this
    rw [abs_of_nonneg (by positivity)] at this
    nlinarith
  have idc : ∀ x c, Tendsto (err (fun y => y) x c) (𝓝[≠] 0) (𝓝 0) := fun x c =>
    (error_iff_continuous (fun y => y) x c).2 continuousAt_id
  have quo : ∀ f x c h, h ≠ 0 → (f (x + h) - f x) / h = c + err f x c h / h := fun f x c h hh => by
    unfold err; field_simp; ring
  refine ⟨key, ⟨fun f x c h => (error_iff_continuous f x c).2 h.continuousAt, idc, fun H => ?_⟩,
    ⟨sq, ?_, no1⟩, ⟨?_, ?_, ?_⟩, quo, fun f x c => ?_⟩
  · have := (H _ 0 7 (idc 0 7)).unique (hasDerivAt_id' 0); norm_num at this
  · simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 2
  · rintro f x c ⟨δ, hδ, h⟩
    exact sq f x c ⟨δ, hδ, fun t ht => by simp only [h t ht, abs_zero]; positivity⟩
  · rintro ⟨δ, hδ, h⟩
    exact no1 ⟨δ, hδ, fun t ht => by simp only [h t ht, abs_zero]; positivity⟩
  · intro f x c
    have : ∀ h, err f x c h = 0 ↔ f (x + h) = f x + c * h := fun h => by
      unfold err; constructor <;> intro e <;> linarith
    simp only [this]
  · rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
    simp only [quo f x c h hh, add_sub_cancel_left]

/-- Drill `ana.deriv.derivative/symmetric`. It need not: `|x|` is continuous, its symmetric quotient at
`0` is `0` for every step, and it has no derivative at `0`. The quotient never looks at `f(0)`: two
functions that agree at every other point have the same one. -/
theorem symmetric :
    (¬ ∀ f : ℝ → ℝ, Continuous f →
      (∃ c, Tendsto (fun h => (f h - f (-h)) / (2 * h)) (𝓝[≠] 0) (𝓝 c)) →
      ∃ c, HasDerivAt f c 0) ∧
    (Continuous (fun x : ℝ => |x|) ∧ (∀ h : ℝ, (|h| - |-h|) / (2 * h) = 0) ∧
      ¬ ∃ c, HasDerivAt (fun x : ℝ => |x|) c 0) ∧
    (∀ f g : ℝ → ℝ, (∀ x, x ≠ 0 → f x = g x) →
      ∀ h, h ≠ 0 → (f h - f (-h)) / (2 * h) = (g h - g (-h)) / (2 * h)) := by
  have q : ∀ h : ℝ, (|h| - |-h|) / (2 * h) = 0 := fun h => by simp
  have no : ¬ ∃ c, HasDerivAt (fun x : ℝ => |x|) c 0 := fun ⟨c, hc⟩ => abs_no_deriv c hc
  refine ⟨fun H => no (H _ continuous_abs ⟨0, ?_⟩), ⟨continuous_abs, q, no⟩, fun f g hfg h hh => ?_⟩
  · simp only [q]; exact tendsto_const_nhds
  · rw [hfg h hh, hfg (-h) (neg_ne_zero.2 hh)]

end Arche.Drills.Items.DerivativeOfAFunction
