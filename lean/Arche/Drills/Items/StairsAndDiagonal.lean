import Arche.Lessons.Derivatives.Sign
import Arche.Lessons.First.W5Exchange.Derivative
import Arche.Lessons.First.W5Exchange.Parameter
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.StairsAndDiagonal

/-!
Certificates for the drills of
`library/drills/dev.ana.exchange.derivative.stairs-and-diagonal.yaml`.

A slope is a derivative. On an interval it is taken within the interval, so it is one-sided at an
end point. Sequences and series of the drills begin with the number `1`.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange

/-! ### Heights and slopes -/

/-- The four sequences of the drill `which-waves`. -/
noncomputable def wave : Fin 4 → ℕ → ℝ → ℝ :=
  ![fun n x => 1 / n * Real.sin (n * x), fun n x => 1 / n ^ 2 * Real.sin (n * x),
    fun n x => 1 / n * Real.sin (n ^ 2 * x), fun n x => 1 / n * Real.sin x]

/-- The slope of `c sin(ax)` is `ca cos(ax)`. -/
theorem slope_sin (c a x : ℝ) :
    HasDerivAt (fun x => c * Real.sin (a * x)) (c * a * Real.cos (a * x)) x := by
  have h := (((hasDerivAt_id' x).const_mul a).sin).const_mul c
  exact h.congr_deriv (by ring)

/-- Heights of size at most `1/n` go to `0` uniformly. -/
theorem uniform_of_le {f : ℕ → ℝ → ℝ} (h : ∀ n x, |f n x| ≤ 1 / n) :
    TendstoUniformly f (fun _ => 0) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds he)]
    with n hn x
  rw [dist_comm, Real.dist_eq, sub_zero]
  exact (h n x).trans_lt hn

/-- Drill `which-waves`. All four sequences converge to `0` uniformly on the line. The slopes go to
`0` at every point for the second and the fourth and for no other. The slopes are those of the
explanation. At `0` the first is `1` and the third is `n`; the second and the fourth have at most the
size `1/n`. -/
theorem which_waves :
    (∀ i, TendstoUniformly (wave i) (fun _ => 0) atTop) ∧
    {i | ∀ x, Tendsto (fun n => deriv (wave i n) x) atTop (𝓝 0)} = {1, 3} ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x,
      HasDerivAt (wave 0 n) (Real.cos (n * x)) x ∧
      HasDerivAt (wave 1 n) (1 / n * Real.cos (n * x)) x ∧
      HasDerivAt (wave 2 n) (n * Real.cos (n ^ 2 * x)) x ∧
      HasDerivAt (wave 3 n) (1 / n * Real.cos x) x) ∧
    (∀ n : ℕ, 1 ≤ n → deriv (wave 0 n) 0 = 1 ∧ deriv (wave 2 n) 0 = n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x, |deriv (wave 1 n) x| ≤ 1 / n ∧ |deriv (wave 3 n) x| ≤ 1 / n) := by
  have size (c a : ℝ) (hc : 0 ≤ c) : |c * Real.sin a| ≤ c ∧ |c * Real.cos a| ≤ c := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact ⟨mul_le_of_le_one_right hc (Real.abs_sin_le_one _),
      mul_le_of_le_one_right hc (Real.abs_cos_le_one _)⟩
  have d : ∀ n : ℕ, 1 ≤ n → ∀ x,
      HasDerivAt (wave 0 n) (Real.cos (n * x)) x ∧
      HasDerivAt (wave 1 n) (1 / n * Real.cos (n * x)) x ∧
      HasDerivAt (wave 2 n) (n * Real.cos (n ^ 2 * x)) x ∧
      HasDerivAt (wave 3 n) (1 / n * Real.cos x) x := by
    intro n hn x
    have h0 : (n : ℝ) ≠ 0 := by positivity
    refine ⟨(slope_sin (1 / n) n x).congr_deriv ?_, (slope_sin (1 / n ^ 2) n x).congr_deriv ?_,
      (slope_sin (1 / n) (n ^ 2) x).congr_deriv ?_, (Real.hasDerivAt_sin x).const_mul _⟩ <;>
    field_simp
  have at0 : ∀ n : ℕ, 1 ≤ n → deriv (wave 0 n) 0 = 1 ∧ deriv (wave 2 n) 0 = n := fun n hn =>
    ⟨by rw [(d n hn 0).1.deriv]; simp, by rw [(d n hn 0).2.2.1.deriv]; simp⟩
  have small : ∀ n : ℕ, 1 ≤ n → ∀ x,
      |deriv (wave 1 n) x| ≤ 1 / n ∧ |deriv (wave 3 n) x| ≤ 1 / n := fun n hn x => by
    rw [(d n hn x).2.1.deriv, (d n hn x).2.2.2.deriv]
    exact ⟨(size _ _ (by positivity)).2, (size _ _ (by positivity)).2⟩
  have zero {u : ℕ → ℝ} (h : ∀ n : ℕ, 1 ≤ n → |u n| ≤ 1 / n) : Tendsto u atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 1).mono h) (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine ⟨fun i => uniform_of_le fun n x => ?_, ?_, d, at0, small⟩
  · have h2 : (1 : ℝ) / n ^ 2 ≤ 1 / n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    fin_cases i
    · exact (size _ _ (by positivity)).1
    · exact ((size _ _ (by positivity)).1).trans h2
    · exact (size _ _ (by positivity)).1
    · exact (size _ _ (by positivity)).1
  · have no0 : ¬ ∀ x, Tendsto (fun n => deriv (wave 0 n) x) atTop (𝓝 0) := fun H =>
      one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr'
        ((eventually_ge_atTop 1).mono fun n hn => (at0 n hn).1.symm)) (H 0))
    have no2 : ¬ ∀ x, Tendsto (fun n => deriv (wave 2 n) x) atTop (𝓝 0) := fun H =>
      not_tendsto_nhds_of_tendsto_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).congr'
        ((eventually_ge_atTop 1).mono fun n hn => (at0 n hn).2.symm)) 0 (H 0)
    ext i
    fin_cases i
    · simpa using no0
    · simpa using fun x => zero fun n hn => (small n hn x).1
    · simpa using no2
    · simpa using fun x => zero fun n hn => (small n hn x).2

/-- The hypotheses of the drill `how-far-apart`: `f` and `g` have slopes at every point from `0` to
`10` that differ by at most `2`, and `f 4` and `g 4` differ by at most `3`. -/
def Close {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f g : ℝ → V) : Prop :=
  (∃ f' g' : ℝ → V, ∀ x ∈ Icc (0 : ℝ) 10,
    HasDerivWithinAt f (f' x) (Icc 0 10) x ∧ HasDerivWithinAt g (g' x) (Icc 0 10) x ∧
    ‖f' x - g' x‖ ≤ 2) ∧ ‖f 4 - g 4‖ ≤ 3

/-- The difference changes from `4` to `x` by at most `2|x - 4|`. -/
theorem change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}
    (h : Close f g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    ‖(f x - g x) - (f 4 - g 4)‖ ≤ 2 * |x - 4| := by
  obtain ⟨⟨f', g', d⟩, -⟩ := h
  exact (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => f x - g x) (fun y hy => (d y hy).1.sub (d y hy).2.1)
    (fun y hy => (d y hy).2.2) ⟨by norm_num, by norm_num⟩ hx

/-- The bounds of the drill `how-far-apart`, for values in any normed space. -/
theorem bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}
    (h : Close f g) :
    ‖(f 0 - g 0) - (f 4 - g 4)‖ ≤ 8 ∧ ‖(f 10 - g 10) - (f 4 - g 4)‖ ≤ 12 ∧
      ‖f 0 - g 0‖ ≤ 11 ∧ ‖f 10 - g 10‖ ≤ 15 := by
  have h0 := change h (x := 0) ⟨by norm_num, by norm_num⟩
  have h1 := change h (x := 10) ⟨by norm_num, by norm_num⟩
  norm_num at h0 h1
  have t0 := norm_add_le (f 4 - g 4) ((f 0 - g 0) - (f 4 - g 4))
  have t1 := norm_add_le (f 4 - g 4) ((f 10 - g 10) - (f 4 - g 4))
  rw [add_sub_cancel] at t0 t1
  exact ⟨h0, h1, by linarith [h.2], by linarith [h.2]⟩

/-- Drill `how-far-apart`. The greatest possible difference of the values is `11` at `0` and `15` at
`10`, each taken for itself. The difference changes from `4` to `0` by at most `8` and from `4` to
`10` by at most `12`; this and the bounds hold for vectors, too. The functions `0` and `3 + 2(x - 4)`
reach `15`, and `0` and `3 - 2(x - 4)` reach `11`. -/
theorem how_far_apart :
    IsGreatest {r : ℝ | ∃ f g : ℝ → ℝ, Close f g ∧ |f 0 - g 0| = r} 11 ∧
    IsGreatest {r : ℝ | ∃ f g : ℝ → ℝ, Close f g ∧ |f 10 - g 10| = r} 15 ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f g : ℝ → V), Close f g →
      ‖(f 0 - g 0) - (f 4 - g 4)‖ ≤ 8 ∧ ‖(f 10 - g 10) - (f 4 - g 4)‖ ≤ 12 ∧
      ‖f 0 - g 0‖ ≤ 11 ∧ ‖f 10 - g 10‖ ≤ 15) ∧
    (Close (fun _ => (0 : ℝ)) (fun x => 3 + 2 * (x - 4)) ∧
      |(0 : ℝ) - (3 + 2 * (10 - 4))| = 15) ∧
    (Close (fun _ => (0 : ℝ)) (fun x => 3 - 2 * (x - 4)) ∧
      |(0 : ℝ) - (3 - 2 * (0 - 4))| = 11) := by
  have line (a : ℝ) (ha : |a| ≤ 2) : Close (fun _ => (0 : ℝ)) (fun x => 3 + a * (x - 4)) := by
    refine ⟨⟨fun _ => 0, fun _ => a, fun x _ => ⟨hasDerivWithinAt_const _ _ _, ?_, by simpa⟩⟩,
      by norm_num⟩
    simpa using ((((hasDerivAt_id' x).sub_const 4).const_mul a).const_add 3).hasDerivWithinAt
  have up := line 2 (by norm_num)
  have down : Close (fun _ => (0 : ℝ)) (fun x => 3 - 2 * (x - 4)) := by
    simpa [sub_eq_add_neg] using line (-2) (by norm_num)
  refine ⟨⟨⟨_, _, down, by norm_num⟩, ?_⟩, ⟨⟨_, _, up, by norm_num⟩, ?_⟩,
    fun V _ _ f g h => bounds h, ⟨up, by norm_num⟩, ⟨down, by norm_num⟩⟩
  · rintro _ ⟨f, g, h, rfl⟩
    exact (bounds h).2.2.1
  · rintro _ ⟨f, g, h, rfl⟩
    exact (bounds h).2.2.2

/-! ### Term by term -/

/-- The hypotheses of the drill `what-follows`: at every point of `0 ≤ x ≤ 1` the function `f n` has
the slope `f' n x`, and these slopes converge uniformly to `g`. -/
def SlopesConverge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f f' : ℕ → ℝ → V)
    (g : ℝ → V) : Prop :=
  (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Icc 0 1) x) ∧
    TendstoUniformlyOn f' g atTop (Icc 0 1)

/-- If the slopes converge uniformly and the values at `0` converge, there is a limit function, and
its slope is `g`. -/
theorem limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f f' : ℕ → ℝ → V} {g : ℝ → V} {v : V} (h : SlopesConverge f f' g)
    (hv : Tendsto (fun n => f n 0) atTop (𝓝 v)) :
    ∃ F : ℝ → V, ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (F x)) ∧
      HasDerivWithinAt F (g x) (Icc 0 1) x := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨F, hF, dF⟩ := Derivative.exchange_derivative ordConnected_Icc
    ⟨0, z, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩ (Metric.isBounded_Icc 0 1) h.1 h.2 ⟨0, z, v, hv⟩
  exact ⟨F, fun x hx => ⟨hF.tendsto_at hx, dF x hx⟩⟩

/-- Drill `what-follows`. The second statement and the third follow, for values in every complete
normed space; the third for every limit at `0`, so also for `5`. The differences `f n x - f n 0` have
the same slopes as `f n`. The first statement does not follow: the functions with the constant value
`n` have the slope `0` and converge at no point. The fourth does not follow: all `f n` may be one
function whose slope is not continuous. The general theorem that the explanation quotes, for every
bounded interval and convergence at any one point, is `Derivative.exchange_derivative`; here it is
applied to `0 ≤ x ≤ 1` and the point `0`. -/
theorem what_follows :
    (¬ ∀ (f f' : ℕ → ℝ → ℝ) (g : ℝ → ℝ), SlopesConverge f f' g →
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ v, Tendsto (fun n => f n x) atTop (𝓝 v)) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f f' : ℕ → ℝ → V) (g : ℝ → V), SlopesConverge f f' g →
      SlopesConverge (fun n x => f n x - f n 0) f' g ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ v, Tendsto (fun n => f n x - f n 0) atTop (𝓝 v)) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f f' : ℕ → ℝ → V) (g : ℝ → V) (v : V), SlopesConverge f f' g →
      Tendsto (fun n => f n 0) atTop (𝓝 v) →
      ∃ F : ℝ → V, ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (F x)) ∧
        HasDerivWithinAt F (g x) (Icc 0 1) x) ∧
    (¬ ∀ (f f' : ℕ → ℝ → ℝ) (g : ℝ → ℝ), SlopesConverge f f' g →
      ∀ n, ContinuousOn (f' n) (Icc 0 1)) ∧
    (SlopesConverge (fun n _ => (n : ℝ)) (fun _ _ => 0) (fun _ => 0) ∧
      ¬ ∃ v : ℝ, Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 v)) ∧
    (∃ h h' : ℝ → ℝ, SlopesConverge (fun _ => h) (fun _ => h') h' ∧
      ¬ ContinuousOn h' (Icc 0 1)) := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have const (h : ℝ → ℝ) : TendstoUniformlyOn (fun _ : ℕ => h) h atTop (Icc 0 1) :=
    fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  have up : SlopesConverge (fun n _ => (n : ℝ)) (fun _ _ => 0) (fun _ => 0) :=
    ⟨fun n x _ => hasDerivWithinAt_const _ _ _, const _⟩
  have never : ¬ ∃ v : ℝ, Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 v) := fun ⟨v, hv⟩ =>
    not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop v hv
  -- The function `x + 2x² sin(1/x)`, with the value `0` at `0`: its slope is not continuous at `0`.
  have jump : ∃ h h' : ℝ → ℝ, SlopesConverge (fun _ => h) (fun _ => h') h' ∧
      ¬ ContinuousOn h' (Icc 0 1) := by
    obtain ⟨diff, d0, dn, -⟩ := Arche.Lessons.Derivatives.Sign.ripples
    refine ⟨_, deriv Arche.Lessons.Derivatives.Sign.ripple,
      ⟨fun _ x _ => (diff x).hasDerivAt.hasDerivWithinAt, const _⟩, fun H => ?_⟩
    have t : Tendsto (fun n : ℕ => 1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))) atTop
        (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨by positivity, ?_⟩⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (2 * Real.pi))
        rw [mul_zero] at this
        refine this.congr fun n => ?_
        push_cast
        field_simp
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast n.succ_pos
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three]
    have c := (H 0 z).tendsto.comp t
    rw [d0.deriv] at c
    have e := tendsto_nhds_unique c
      (tendsto_const_nhds.congr fun n : ℕ => (dn (n + 1) n.succ_pos).symm)
    norm_num at e
  refine ⟨fun H => never (H _ _ _ up 0 z), fun V _ _ _ f f' g h => ?_,
    fun V _ _ _ f f' g v h hv => limit h hv, fun H => ?_, ⟨up, never⟩, jump⟩
  · have s : SlopesConverge (fun n x => f n x - f n 0) f' g :=
      ⟨fun n x hx => (h.1 n x hx).sub_const _, h.2⟩
    obtain ⟨F, hF⟩ := limit (v := 0) s (by simp)
    exact ⟨s, fun x hx => ⟨F x, (hF x hx).1⟩⟩
  · obtain ⟨h, h', s, c⟩ := jump
    exact c (H _ _ _ s 0)

/-- Drill `is-it-needed`. Yes: on `0 ≤ x < 1` the functions `xⁿ⁺¹/(n + 1)` with `n ≥ 1` converge to
`0`, their slopes `xⁿ` converge to `0` at every point but not uniformly, since each `xⁿ` comes as
close to `1` as one likes near `1`, and the slope of the limit is `0`. The last clause says that
uniform convergence of the slopes is enough. -/
theorem is_it_needed :
    (∃ (f f' : ℕ → ℝ → ℝ) (F g : ℝ → ℝ),
      (∀ n, ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Ico 0 1) x) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (F x))) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n => f' n x) atTop (𝓝 (g x))) ∧
      ¬ TendstoUniformlyOn f' g atTop (Ico 0 1) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt F (g x) (Ico 0 1) x) ∧
    ((∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)) (x ^ n) x) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 0)) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) ∧
      ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) atTop (Ico 0 1) ∧
      ∀ n : ℕ, Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1)) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f f' : ℕ → ℝ → V) (F g : ℝ → V),
      (∀ n, ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Ico 0 1) x) →
      (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (F x))) →
      TendstoUniformlyOn f' g atTop (Ico 0 1) →
      ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt F (g x) (Ico 0 1) x) := by
  have d (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)) (x ^ n) x := by
    have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
    refine ((hasDerivAt_pow (n + 1) x).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  have p : ∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) := fun x hx =>
    tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2
  have h : ∀ x ∈ Ico (0 : ℝ) 1,
      Tendsto (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := fun x hx => by
    refine squeeze_zero (fun n => by have := hx.1; positivity) (fun n => ?_) (p x hx)
    have h1 : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx.1 hx.2.le n.le_succ
    have h2 : 0 ≤ x ^ n := pow_nonneg hx.1 n
    have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have near (n : ℕ) : Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_pow n).tendsto (1 : ℝ)
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have nu : ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) atTop (Ico 0 1) := by
    intro H
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 H (1 / 2) (by norm_num)).exists
    obtain ⟨x, hx, h0⟩ := (((near n).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (Ico_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have := hn x h0
    rw [dist_comm, Real.dist_eq, sub_zero] at this
    linarith [le_abs_self (x ^ n)]
  refine ⟨⟨_, _, fun _ => 0, fun _ => 0, fun n x _ => (d n x).hasDerivWithinAt, h, p, nu,
    fun x _ => hasDerivWithinAt_const _ _ _⟩, ⟨d, h, p, nu, near⟩, ?_⟩
  intro V _ _ _ f f' F g hd hF hg x hx
  have z : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨G, hG, dG⟩ := Derivative.exchange_derivative ordConnected_Ico
    ⟨0, z, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩ (Metric.isBounded_Ico 0 1) hd hg
    ⟨0, z, _, hF 0 z⟩
  have e : ∀ y ∈ Ico (0 : ℝ) 1, F y = G y := fun y hy =>
    tendsto_nhds_unique (hF y hy) (hG.tendsto_at hy)
  exact (dG x hx).congr e (e x hx)

/-- The terms of the four series of the drill `which-series`. -/
noncomputable def term : Fin 4 → ℕ → ℝ → ℝ :=
  ![fun k x => Real.sin (k * x) / k ^ 2, fun k x => Real.sin (k * x) / k ^ 3,
    fun k x => Real.sin (2 ^ k * x) / 3 ^ k, fun k x => Real.sin (2 ^ k * x) / 2 ^ k]

/-- The sizes of the slopes at `0` that the explanation names. -/
noncomputable def size : Fin 4 → ℕ → ℝ :=
  ![fun k => 1 / k, fun k => 1 / k ^ 2, fun k => (2 / 3) ^ k, fun _ => 1]

/-- Drill `which-series`. For the second series and the third, and for no other, there are numbers
`M 1, M 2, …` with a finite sum such that `M k` bounds the slope of the term `k` on the whole line.
The slopes are those of the explanation. Their sizes are largest at `0`, where they are `1/k`, `1/k²`,
`(2/3)ᵏ` and `1`, and only the second and the third of these have a finite sum. -/
theorem which_series :
    {i | ∃ M : ℕ → ℝ, Summable (fun k => M (k + 1)) ∧
      ∀ k ≥ 1, ∀ x, |deriv (term i k) x| ≤ M k} = {1, 2} ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x,
      HasDerivAt (term 0 k) (Real.cos (k * x) / k) x ∧
      HasDerivAt (term 1 k) (Real.cos (k * x) / k ^ 2) x ∧
      HasDerivAt (term 2 k) ((2 / 3) ^ k * Real.cos (2 ^ k * x)) x ∧
      HasDerivAt (term 3 k) (Real.cos (2 ^ k * x)) x) ∧
    (∀ i, ∀ k ≥ 1, |deriv (term i k) 0| = size i k ∧ ∀ x, |deriv (term i k) x| ≤ size i k) ∧
    {i | Summable fun k => size i (k + 1)} = {1, 2} := by
  have d : ∀ k : ℕ, 1 ≤ k → ∀ x,
      HasDerivAt (term 0 k) (Real.cos (k * x) / k) x ∧
      HasDerivAt (term 1 k) (Real.cos (k * x) / k ^ 2) x ∧
      HasDerivAt (term 2 k) ((2 / 3) ^ k * Real.cos (2 ^ k * x)) x ∧
      HasDerivAt (term 3 k) (Real.cos (2 ^ k * x)) x := by
    intro k hk x
    have h0 : (k : ℝ) ≠ 0 := by positivity
    have s (a c : ℝ) : HasDerivAt (fun x => Real.sin (a * x) / c) (a * Real.cos (a * x) / c) x := by
      have := (((hasDerivAt_id' x).const_mul a).sin).div_const c
      exact this.congr_deriv (by ring)
    refine ⟨(s k (k ^ 2)).congr_deriv ?_, (s k (k ^ 3)).congr_deriv ?_,
      (s (2 ^ k) (3 ^ k)).congr_deriv ?_, (s (2 ^ k) (2 ^ k)).congr_deriv ?_⟩
    · field_simp
    · field_simp
    · rw [div_pow]; ring
    · field_simp
  -- Each slope is its size times a cosine.
  have form (i : Fin 4) (k : ℕ) (hk : 1 ≤ k) : 0 ≤ size i k ∧
      ∃ a : ℝ, ∀ x, deriv (term i k) x = size i k * Real.cos (a * x) := by
    fin_cases i
    · exact ⟨by change (0 : ℝ) ≤ 1 / k; positivity, k, fun x => (d k hk x).1.deriv.trans
        (by change _ = 1 / (k : ℝ) * _; ring)⟩
    · exact ⟨by change (0 : ℝ) ≤ 1 / k ^ 2; positivity, k, fun x => (d k hk x).2.1.deriv.trans
        (by change _ = 1 / (k : ℝ) ^ 2 * _; ring)⟩
    · exact ⟨by change (0 : ℝ) ≤ (2 / 3) ^ k; positivity, 2 ^ k,
        fun x => (d k hk x).2.2.1.deriv⟩
    · exact ⟨zero_le_one, 2 ^ k, fun x => (d k hk x).2.2.2.deriv.trans (one_mul _).symm⟩
  have sizes : ∀ i, ∀ k ≥ 1,
      |deriv (term i k) 0| = size i k ∧ ∀ x, |deriv (term i k) x| ≤ size i k := by
    intro i k hk
    obtain ⟨h0, a, h⟩ := form i k hk
    refine ⟨by rw [h, mul_zero, Real.cos_zero, mul_one, abs_of_nonneg h0], fun x => ?_⟩
    rw [h, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)
  have sums : {i | Summable fun k => size i (k + 1)} = {1, 2} := by
    have s0 : ¬ Summable fun k => size 0 (k + 1) := fun h =>
      Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h)
    have s1 : Summable fun k => size 1 (k + 1) :=
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    have s2 : Summable fun k => size 2 (k + 1) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have s3 : ¬ Summable fun k => size 3 (k + 1) := fun h =>
      one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
    ext i
    fin_cases i
    · simpa using s0
    · simpa using s1
    · simpa using s2
    · simpa using s3
  refine ⟨?_, d, sizes, sums⟩
  rw [← sums]
  ext i
  refine ⟨fun ⟨M, hM, h⟩ => ?_, fun h => ⟨size i, h, fun k hk => (sizes i k hk).2⟩⟩
  refine Summable.of_nonneg_of_le (fun k => (form i _ k.succ_pos).1) (fun k => ?_) hM
  rw [← (sizes i (k + 1) k.succ_pos).1]
  exact h _ k.succ_pos 0

/-- The `m`-th slope of `xᵏ`, that is, `k(k - 1)⋯(k - m + 1) xᵏ⁻ᵐ`. -/
noncomputable def powerSlope (m k : ℕ) (x : ℝ) : ℝ := k.descFactorial m * x ^ (k - m)

/-- The series of the `m`-th slopes has the sum `m!/(1 - x)ᵐ⁺¹`. -/
theorem powerSlope_sum (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k => powerSlope m k x) (m.factorial / (1 - x) ^ (m + 1)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one m
    (by rwa [Real.norm_eq_abs] : ‖x‖ < 1)).mul_left (m.factorial : ℝ)
  have e : ∀ k ∉ Set.range (fun k => k + m), powerSlope m k x = 0 := fun k hk => by
    have : k < m := by
      by_contra c
      exact hk ⟨k - m, Nat.sub_add_cancel (not_lt.1 c)⟩
    simp [powerSlope, Nat.descFactorial_eq_zero_iff_lt.2 this]
  rw [← (add_left_injective m).hasSum_iff e]
  convert h using 1
  · funext k
    simp only [Function.comp, powerSlope, Nat.add_sub_cancel,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  · ring

/-- Drill `two-sums`. The two sums are `2` and `4`. For `|x| < 1` the series `1 + x + x² + ⋯` has the
sum `1/(1 - x)`, and it may be differentiated term by term as often as one likes: for every `m` the
sum of the `m`-th slopes of the terms has at `x` the slope that one gets by adding the `(m + 1)`-th
slopes. The first two steps give `1/(1 - x)²` and `2/(1 - x)³`; at `1/2`, times `x` and `x²`, these
are the two numbers. -/
theorem two_sums :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) 2 ∧
    HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2 ^ (k + 2)) 4 ∧
    (∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ => x ^ k) (1 / (1 - x)) ∧
      HasSum (fun k : ℕ => (k : ℝ) * x ^ (k - 1)) (1 / (1 - x) ^ 2) ∧
      HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * x ^ (k - 2)) (2 / (1 - x) ^ 3) ∧
      HasDerivAt (fun x : ℝ => 1 / (1 - x)) (1 / (1 - x) ^ 2) x ∧
      HasDerivAt (fun x : ℝ => 1 / (1 - x) ^ 2) (2 / (1 - x) ^ 3) x) ∧
    (∀ (k : ℕ) (x : ℝ), powerSlope 0 k x = x ^ k) ∧
    (∀ (m k : ℕ) (x : ℝ), HasDerivAt (powerSlope m k) (powerSlope (m + 1) k x) x) ∧
    (∀ (m : ℕ) (x : ℝ), |x| < 1 → Summable (fun k => powerSlope m k x) ∧
      HasDerivAt (fun x => ∑' k, powerSlope m k x) (∑' k, powerSlope (m + 1) k x) x) ∧
    (1 / 2 * (1 / (1 - 1 / 2) ^ 2) = (2 : ℝ) ∧ (1 / 2) ^ 2 * (2 / (1 - 1 / 2) ^ 3) = (4 : ℝ)) := by
  have two (k : ℕ) (x : ℝ) : powerSlope 2 k x = (k : ℝ) * (k - 1) * x ^ (k - 2) := by
    rcases k with _ | k
    · simp [powerSlope]
    · simp [powerSlope, Nat.descFactorial_succ, mul_comm]
  have one (k : ℕ) (x : ℝ) : powerSlope 1 k x = (k : ℝ) * x ^ (k - 1) := by simp [powerSlope]
  have zero (k : ℕ) (x : ℝ) : powerSlope 0 k x = x ^ k := by simp [powerSlope]
  have dt (m k : ℕ) (x : ℝ) : HasDerivAt (powerSlope m k) (powerSlope (m + 1) k x) x := by
    refine ((hasDerivAt_pow (k - m) x).const_mul (k.descFactorial m : ℝ)).congr_deriv ?_
    rw [powerSlope, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring
  -- The slope of `m!/(1 - x)ᵐ⁺¹` is `(m + 1)!/(1 - x)ᵐ⁺²`.
  have dc (m : ℕ) (x : ℝ) (hx : 1 - x ≠ 0) :
      HasDerivAt (fun x : ℝ => (m.factorial : ℝ) / (1 - x) ^ (m + 1))
        (((m + 1).factorial : ℝ) / (1 - x) ^ (m + 1 + 1)) x := by
    have h := ((((hasDerivAt_id' x).const_sub 1).pow (m + 1)).inv (pow_ne_zero _ hx)).const_mul
      (m.factorial : ℝ)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have ne {x : ℝ} (hx : |x| < 1) : 1 - x ≠ 0 := by linarith [(abs_lt.1 hx).2]
  have step (m : ℕ) (x : ℝ) (hx : |x| < 1) : Summable (fun k => powerSlope m k x) ∧
      HasDerivAt (fun x => ∑' k, powerSlope m k x) (∑' k, powerSlope (m + 1) k x) x := by
    refine ⟨(powerSlope_sum m hx).summable, ?_⟩
    rw [(powerSlope_sum (m + 1) hx).tsum_eq]
    refine (dc m x (ne hx)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    exact (powerSlope_sum m hy).tsum_eq
  have half : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
  refine ⟨?_, ?_, fun x hx => ⟨?_, ?_, ?_, ?_, ?_⟩, zero, dt, step, by norm_num, by norm_num⟩
  · have h := (powerSlope_sum 1 half).mul_left (1 / 2)
    rw [← hasSum_nat_add_iff' 1] at h
    convert h using 1
    · funext k
      rw [one, Nat.add_sub_cancel, one_div_pow, pow_succ]
      field_simp
    · norm_num [powerSlope]
  · have h := (powerSlope_sum 2 half).mul_left ((1 / 2) ^ 2)
    rw [← hasSum_nat_add_iff' 2] at h
    convert h using 1
    · funext k
      rw [two, Nat.add_sub_cancel, one_div_pow, one_div_pow, pow_add]
      push_cast
      field_simp
      ring
    · norm_num [powerSlope, Finset.sum_range_succ, Nat.descFactorial]
  · simpa [zero] using powerSlope_sum 0 hx
  · simpa [one] using powerSlope_sum 1 hx
  · simpa [two] using powerSlope_sum 2 hx
  · simpa using dc 0 x (ne hx)
  · simpa using dc 1 x (ne hx)

/-! ### A parameter in the integral -/

/-- The function `F` of the drill `slope-in-t`. -/
noncomputable def area (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..2, 3 * Real.exp (t * x ^ 2)

/-- Drill `slope-in-t`. `F(0) = 6` and `F'(0) = 8`. The slope of `3e^(tx²)` in `t` is `3x²e^(tx²)`,
and at every `t` the slope of `F` is the integral of this. For `t = 0` the two functions of `x` are
`3` and `3x²`, with the integrals `6` and `8`. -/
theorem slope_in_t :
    area 0 = 6 ∧ HasDerivAt area 8 0 ∧
    (∀ t x : ℝ, HasDerivAt (fun t => 3 * Real.exp (t * x ^ 2))
      (3 * x ^ 2 * Real.exp (t * x ^ 2)) t) ∧
    (∀ t : ℝ, HasDerivAt area (∫ x in (0 : ℝ)..2, 3 * x ^ 2 * Real.exp (t * x ^ 2)) t) ∧
    (∀ x : ℝ, 3 * Real.exp (0 * x ^ 2) = 3 ∧ 3 * x ^ 2 * Real.exp (0 * x ^ 2) = 3 * x ^ 2) ∧
    (∫ _ in (0 : ℝ)..2, (3 : ℝ)) = 6 ∧ (∫ x in (0 : ℝ)..2, 3 * x ^ 2) = 8 := by
  have d (t x : ℝ) : HasDerivAt (fun t => 3 * Real.exp (t * x ^ 2))
      (3 * x ^ 2 * Real.exp (t * x ^ 2)) t :=
    ((((hasDerivAt_id' t).mul_const (x ^ 2)).exp).const_mul 3).congr_deriv (by ring)
  have D (t : ℝ) : HasDerivAt area (∫ x in (0 : ℝ)..2, 3 * x ^ 2 * Real.exp (t * x ^ 2)) t := by
    have c1 : Continuous fun p : ℝ × ℝ => 3 * Real.exp (p.1 * p.2 ^ 2) := by fun_prop
    have c2 : Continuous fun p : ℝ × ℝ => 3 * p.2 ^ 2 * Real.exp (p.1 * p.2 ^ 2) := by fun_prop
    rw [← hasDerivWithinAt_univ]
    exact Parameter.exchange_parameter ordConnected_univ nontrivial_univ two_pos
      (f := fun t x => 3 * Real.exp (t * x ^ 2)) (f' := fun t x => 3 * x ^ 2 * Real.exp (t * x ^ 2))
      c1.continuousOn (fun x _ t _ => (d t x).hasDerivWithinAt) c2.continuousOn t trivial
  have at0 (x : ℝ) :
      3 * Real.exp (0 * x ^ 2) = 3 ∧ 3 * x ^ 2 * Real.exp (0 * x ^ 2) = 3 * x ^ 2 := by simp
  have i6 : (∫ _ in (0 : ℝ)..2, (3 : ℝ)) = 6 := by
    rw [intervalIntegral.integral_const]; norm_num
  have i8 : (∫ x in (0 : ℝ)..2, 3 * x ^ 2) = 8 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  refine ⟨?_, ?_, d, D, at0, i6, i8⟩
  · simp only [area, (at0 _).1, i6]
  · simpa only [(at0 _).2, i8] using D 0

/-- The integral of `2sx` over `x` from `0` to `e`: the parameter `s` in the function and the end `e`
are kept apart. The function `F` of the drill `a-moving-end` is `twoRoles t t`. -/
noncomputable def twoRoles (s e : ℝ) : ℝ := ∫ x in (0 : ℝ)..e, 2 * s * x

/-- Drill `a-moving-end`. If only the end moves, the slope at `2` is `8`, the height `2 · 2 · 2` at the
end. If only the `t` in the function moves, it is `4`, the integral of `2x` from `0` to `2`. If both
move, `F(t) = t³`, with the slope `12`, the sum of the two. -/
theorem a_moving_end :
    HasDerivAt (fun e => twoRoles 2 e) 8 2 ∧ HasDerivAt (fun s => twoRoles s 2) 4 2 ∧
    (2 * 2 * 2 = (8 : ℝ) ∧ (∫ x in (0 : ℝ)..2, 2 * x) = 4) ∧
    (∀ t, twoRoles t t = t ^ 3) ∧ HasDerivAt (fun t => twoRoles t t) 12 2 ∧
    (8 + 4 = (12 : ℝ) ∧ 3 * 2 ^ 2 = (12 : ℝ)) := by
  have v (s e : ℝ) : twoRoles s e = s * e ^ 2 := by
    rw [twoRoles, intervalIntegral.integral_const_mul, integral_id]
    ring
  refine ⟨?_, ?_, ⟨by norm_num, ?_⟩, fun t => by rw [v]; ring, ?_, by norm_num, by norm_num⟩
  · simp only [v]
    exact ((hasDerivAt_pow 2 (2 : ℝ)).const_mul 2).congr_deriv (by norm_num)
  · simp only [v]
    exact ((hasDerivAt_id' (2 : ℝ)).mul_const (2 ^ 2)).congr_deriv (by norm_num)
  · rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  · have : (fun t => twoRoles t t) = fun t => t ^ 3 := funext fun t => by rw [v]; ring
    rw [this]
    exact (hasDerivAt_pow 3 (2 : ℝ)).congr_deriv (by norm_num)

end Arche.Drills.Items.StairsAndDiagonal
