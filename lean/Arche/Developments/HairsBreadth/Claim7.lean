import Arche.Lessons.First.W5Operators.Volterra
import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.operators.bounded.hairs-breadth`, stated in the problem
"When may one exchange a slope and a limit?".

`C01` is the space of the continuous functions on `[0,1]`, and `‖f‖` is there the largest `|f(x)|`.
`T` is the map that integrates from `0`, with its certificate in `Volterra`, and `ext f` is `f`,
continued to the line by its values at the ends. As in the text, everything rests on
`f(x) = f(0) + ∫₀ˣ f'` and on the fact that `T` is continuous.
-/

open Set Filter Topology
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.Volterra (ext ext_of_mem continuous_ext integrable_ext T T_apply)

/-- The continuous real functions on `[0,1]`. -/
abbrev C01 := C(Icc (0 : ℝ) 1, ℝ)

/-- The left end. -/
def zero : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- The right end. -/
def one : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- `g` is the derivative of `f` on `[0,1]`, one-sided at the ends. -/
def IsSlope (f g : C01) : Prop :=
  ∀ x : Icc (0 : ℝ) 1, HasDerivWithinAt (ext f) (g x) (Icc 0 1) x

theorem ext_coe (f : C01) (x : Icc (0 : ℝ) 1) : ext f x = f x := ext_of_mem f x.2

/-- An area from `0` to `x` has at `x` the slope `g(x)`. -/
theorem isSlope_area (r : ℝ) (g : C01) : IsSlope (r • 1 + T g) g := by
  intro x
  have h : HasDerivAt (fun y : ℝ => r + ∫ s in (0 : ℝ)..y, ext g s) (ext g x) x :=
    ((continuous_ext g).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add r
  rw [ext_coe] at h
  refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_
  · rw [ext_of_mem _ hy]
    change r * 1 + T g ⟨y, hy⟩ = _
    rw [mul_one, T_apply]
  · rw [ext_coe]
    change r * 1 + T g x = _
    rw [mul_one, T_apply]

/-- `f(x) = f(0) + ∫₀ˣ f'`. -/
theorem eq_area {f g : C01} (h : IsSlope f g) : f = f zero • 1 + T g := by
  ext x
  have e : ∫ s in (0 : ℝ)..x, ext g s = ext f x - ext f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.2.1
      (continuous_ext f).continuousOn (fun y hy => ?_) (integrable_ext g _ _)
    have hy1 : y < 1 := hy.2.trans_le x.2.2
    have := (h ⟨y, hy.1.le, hy1.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy1)
    rwa [← ext_of_mem g ⟨hy.1.le, hy1.le⟩] at this
  change f x = f zero * 1 + T g x
  have e0 : ext f 0 = f zero := ext_coe f zero
  rw [T_apply, e, ext_coe, e0]
  ring

theorem slope_unique {f g g' : C01} (h : IsSlope f g) (h' : IsSlope f g') : g = g' := by
  ext x
  exact (uniqueDiffOn_Icc zero_lt_one x x.2).eq_deriv _ (h x) (h' x)

/-- The space of the functions on `[0,1]` that have a continuous derivative. -/
def V : Submodule ℝ C01 where
  carrier := {f | ∃ g, IsSlope f g}
  add_mem' := by
    rintro f f' ⟨g, h⟩ ⟨g', h'⟩
    exact ⟨g + g', fun x => (h x).add (h' x)⟩
  zero_mem' := ⟨0, fun x => hasDerivWithinAt_const _ _ (0 : ℝ)⟩
  smul_mem' := by
    rintro t f ⟨g, h⟩
    exact ⟨t • g, fun x => (h x).const_mul t⟩

/-- The derivative of a function of `V`. -/
noncomputable def slope (f : V) : C01 := f.2.choose

theorem slope_spec (f : V) : IsSlope f (slope f) := f.2.choose_spec

theorem slope_eq {f : V} {g : C01} (h : IsSlope f g) : slope f = g := slope_unique (slope_spec f) h

theorem slope_add (f g : V) : slope (f + g) = slope f + slope g :=
  slope_eq fun x => (slope_spec f x).add (slope_spec g x)

theorem slope_smul (t : ℝ) (f : V) : slope (t • f) = t • slope f :=
  slope_eq fun x => (slope_spec f x).const_mul t

theorem slope_sub (f g : V) : slope (f - g) = slope f - slope g :=
  slope_eq fun x => (slope_spec f x).sub (slope_spec g x)

/-- `‖f‖₁`, the largest height of `f` plus the largest height of `f'`. -/
noncomputable def norm1 (f : V) : ℝ := ‖(f : C01)‖ + ‖slope f‖

theorem norm1_isNorm : IsNorm ℝ norm1 := by
  refine ⟨fun f => by unfold norm1; positivity, fun f h => ?_, fun t f => ?_, fun f g => ?_⟩
  · unfold norm1 at h
    have h0 : ‖(f : C01)‖ = 0 := by linarith [norm_nonneg (f : C01), norm_nonneg (slope f)]
    exact Subtype.ext (norm_eq_zero.1 h0)
  · unfold norm1
    rw [slope_smul, Submodule.coe_smul, norm_smul, norm_smul]
    ring
  · unfold norm1
    rw [slope_add, Submodule.coe_add]
    linarith [norm_add_le (f : C01) g, norm_add_le (slope f) (slope g)]

/-- `‖f‖` is the largest `|f(x)|`. -/
theorem norm_isGreatest (f : C01) : IsGreatest (range fun x => |f x|) ‖f‖ := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (f := fun x => |f x|) ⟨zero, mem_univ _⟩
    f.continuous.abs.continuousOn
  have e : ‖f‖ = |f x| := le_antisymm
    ((ContinuousMap.norm_le f (abs_nonneg _)).2 fun y => hx (mem_univ y)) (f.norm_coe_le_norm x)
  exact ⟨⟨x, e.symm⟩, by rintro _ ⟨y, rfl⟩; exact f.norm_coe_le_norm y⟩

/-- If the functions converge at one place and the slopes converge uniformly, the functions converge
uniformly to one with the slope `g`. -/
theorem limit_from_point {u : ℕ → V} {g : C01} {c : Icc (0 : ℝ) 1} {v : ℝ}
    (hg : Tendsto (fun n => slope (u n)) atTop (𝓝 g))
    (hc : Tendsto (fun n => (u n : C01) c) atTop (𝓝 v)) :
    ∃ f : V, Tendsto (fun n => (u n : C01)) atTop (𝓝 (f : C01)) ∧ slope f = g := by
  have area := (T.continuous.tendsto g).comp hg
  have value : Tendsto (fun n => T (slope (u n)) c) atTop (𝓝 (T g c)) :=
    ((continuous_eval_const c).tendsto (T g)).comp area
  let f : V := ⟨(v - T g c) • 1 + T g, g, isSlope_area _ g⟩
  refine ⟨f, ?_, slope_eq (isSlope_area _ g)⟩
  have e : ∀ n, (u n : C01) = ((u n : C01) c - T (slope (u n)) c) • 1 + T (slope (u n)) := by
    intro n
    have h := eq_area (slope_spec (u n))
    have hc : (u n : C01) c = (u n : C01) zero * 1 + T (slope (u n)) c := DFunLike.congr_fun h c
    rwa [hc, mul_one, add_sub_cancel_right]
  rw [funext e]
  exact ((hc.sub value).smul_const (1 : C01)).add area

/-- The waves `(1/n) sin(n² x)`. -/
noncomputable def wave (n : ℕ) (x : ℝ) : ℝ := 1 / n * Real.sin ((n : ℝ) ^ 2 * x)

theorem wave_slope (n : ℕ) (x : ℝ) :
    HasDerivAt (wave n) (n * Real.cos ((n : ℝ) ^ 2 * x)) x := by
  have h := (((hasDerivAt_id x).const_mul ((n : ℝ) ^ 2)).sin).const_mul (1 / (n : ℝ))
  refine h.congr_deriv ?_
  rcases eq_or_ne (n : ℝ) 0 with h0 | h0
  · simp [h0]
  · simp only [id]
    field_simp

theorem wave_uniform : TendstoUniformly wave (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_zero_left, wave, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_lt hn

/-- The functions `log(1 + n²x²) / (2n)`. -/
noncomputable def hill (n : ℕ) (x : ℝ) : ℝ := Real.log (1 + (n : ℝ) ^ 2 * x ^ 2) / (2 * n)

theorem hill_slope (n : ℕ) (x : ℝ) :
    HasDerivAt (hill n) (n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) x := by
  have p : 1 + (n : ℝ) ^ 2 * x ^ 2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_pow 2 x).const_mul ((n : ℝ) ^ 2)).const_add 1).log p).div_const
    (2 * (n : ℝ))
  refine h.congr_deriv ?_
  rcases eq_or_ne (n : ℝ) 0 with h0 | h0
  · simp [h0]
  · push_cast
    field_simp

/-- On `[0,1]` the height is at most `2 / √n`. -/
theorem hill_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |hill n x| ≤ 2 / √n := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have sq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have l0 : 0 ≤ Real.log (1 + (n : ℝ) ^ 2 * x ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have l1 : Real.log (1 + (n : ℝ) ^ 2 * x ^ 2) ≤ 4 * √(n : ℝ) := by
    have b : 1 + (n : ℝ) ^ 2 * x ^ 2 ≤ (1 + √(n : ℝ)) ^ 4 := by
      have : (n : ℝ) ^ 2 * x ^ 2 ≤ √(n : ℝ) ^ 4 := by
        rw [show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, sq]
        exact mul_le_of_le_one_right (by positivity) x2
      have e : (1 + √(n : ℝ)) ^ 4 = 1 + √(n : ℝ) ^ 4 +
        (4 * √(n : ℝ) + 6 * √(n : ℝ) ^ 2 + 4 * √(n : ℝ) ^ 3) := by ring
      have : 0 ≤ 4 * √(n : ℝ) + 6 * √(n : ℝ) ^ 2 + 4 * √(n : ℝ) ^ 3 := by positivity
      linarith
    have := Real.log_le_log (by positivity) b
    rw [Real.log_pow] at this
    have c := Real.log_le_sub_one_of_pos (show 0 < 1 + √(n : ℝ) by positivity)
    push_cast at this
    linarith
  rw [hill, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) s0]
  nlinarith

theorem hill_uniform : TendstoUniformlyOn hill (fun _ => 0) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h : Tendsto (fun n : ℕ => 2 / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn n0 x hx
  rw [dist_zero_left, Real.norm_eq_abs]
  exact (hill_le n0 hx).trans_lt hn

/-- At each point the slopes go to 0. -/
theorem hill_slope_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) atTop (𝓝 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / |x|)
  rw [zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have x0 : 0 < |x| := abs_pos.2 hx
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos n0,
    abs_of_pos (show 0 < 1 + (n : ℝ) ^ 2 * x ^ 2 by positivity), ← sq_abs x, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- At `1/n` the slope is `1/2`. -/
theorem hill_slope_peak {n : ℕ} (hn : 0 < n) :
    n * (1 / (n : ℝ)) / (1 + (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) = 1 / 2 := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp
  norm_num

/-- The claim `m7`. -/
theorem certificate :
    -- the space, its derivatives and its length
    ((∀ f : C01, f ∈ V ↔ ∃ g : C01, ∀ x : Icc (0 : ℝ) 1,
        HasDerivWithinAt (ext f) (g x) (Icc 0 1) x) ∧
      (∀ (f : V) (x : Icc (0 : ℝ) 1), HasDerivWithinAt (ext f) (slope f x) (Icc 0 1) x) ∧
      (∀ f : C01, IsGreatest (range fun x => |f x|) ‖f‖) ∧
      (∀ f : V, norm1 f = ‖(f : C01)‖ + ‖slope f‖) ∧ IsNorm ℝ norm1) ∧
    -- the slope at the end has a factor
    (∀ f : V, |slope f one| ≤ norm1 f) ∧
    -- if functions and slopes converge uniformly, the limit has a slope, and it is `g`
    (∀ (u : ℕ → V) (f g : Icc (0 : ℝ) 1 → ℝ),
      TendstoUniformly (fun n => ((u n : C01) : Icc (0 : ℝ) 1 → ℝ)) f atTop →
      TendstoUniformly (fun n => (slope (u n) : Icc (0 : ℝ) 1 → ℝ)) g atTop →
      ∃ h : V, ⇑(h : C01) = f ∧ ⇑(slope h) = g) ∧
    -- for the functions convergence at one place is enough
    (∀ (u : ℕ → V) (g : Icc (0 : ℝ) 1 → ℝ) (c : Icc (0 : ℝ) 1) (v : ℝ),
      TendstoUniformly (fun n => (slope (u n) : Icc (0 : ℝ) 1 → ℝ)) g atTop →
      Tendsto (fun n => (u n : C01) c) atTop (𝓝 v) →
      ∃ h : V, TendstoUniformly (fun n => ((u n : C01) : Icc (0 : ℝ) 1 → ℝ)) (h : C01) atTop ∧
        ⇑(slope h) = g) ∧
    -- the space is complete
    (∀ u : ℕ → V, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, norm1 (u m - u n) < ε) →
      ∃ f : V, Tendsto (fun n => norm1 (u n - f)) atTop (𝓝 0)) ∧
    -- the waves go to 0 uniformly, and their slopes at 0 are `n`, and do not converge uniformly
    (TendstoUniformlyOn wave (fun _ => 0) atTop (Icc 0 1) ∧
      (∀ n x, HasDerivAt (wave n) (n * Real.cos ((n : ℝ) ^ 2 * x)) x) ∧
      (∀ n : ℕ, HasDerivAt (wave n) n 0) ∧
      ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (fun (n : ℕ) x => n * Real.cos ((n : ℝ) ^ 2 * x)) g atTop
        (Icc 0 1)) ∧
    -- that the slopes converge uniformly is not necessary: the functions `log(1 + n²x²) / (2n)` go
    -- to 0 uniformly, their slopes are continuous and go at every point to 0, the slope of the limit,
    -- but not uniformly, for at `1/n` they are `1/2`
    (TendstoUniformlyOn (fun (n : ℕ) x => Real.log (1 + (n : ℝ) ^ 2 * x ^ 2) / (2 * n))
        (fun _ => 0) atTop (Icc 0 1) ∧
      (∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x => Real.log (1 + (n : ℝ) ^ 2 * x ^ 2) / (2 * n))
        (n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) x) ∧
      (∀ n : ℕ, Continuous fun x : ℝ => n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ => n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) atTop (𝓝 0)) ∧
      (∀ n : ℕ, 0 < n → 1 / (n : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        n * (1 / (n : ℝ)) / (1 + (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) = 1 / 2) ∧
      ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (fun (n : ℕ) x => n * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) g atTop
        (Icc 0 1)) := by
  -- a uniform limit of continuous functions is continuous
  have lift : ∀ (w : ℕ → C01) (g : Icc (0 : ℝ) 1 → ℝ),
      TendstoUniformly (fun n => (w n : Icc (0 : ℝ) 1 → ℝ)) g atTop →
      ∃ G : C01, ⇑G = g ∧ Tendsto w atTop (𝓝 G) := fun w g h =>
    ⟨⟨g, h.continuous (Frequently.of_forall fun n => (w n).continuous)⟩, rfl,
      ContinuousMap.tendsto_iff_tendstoUniformly.2 h⟩
  have point : ∀ (u : ℕ → V) (g : Icc (0 : ℝ) 1 → ℝ) (c : Icc (0 : ℝ) 1) (v : ℝ),
      TendstoUniformly (fun n => (slope (u n) : Icc (0 : ℝ) 1 → ℝ)) g atTop →
      Tendsto (fun n => (u n : C01) c) atTop (𝓝 v) →
      ∃ h : V, TendstoUniformly (fun n => ((u n : C01) : Icc (0 : ℝ) 1 → ℝ)) (h : C01) atTop ∧
        ⇑(slope h) = g := by
    intro u g c v hg hc
    obtain ⟨G, rfl, hG⟩ := lift _ g hg
    obtain ⟨h, h1, h2⟩ := limit_from_point hG hc
    exact ⟨h, ContinuousMap.tendsto_iff_tendstoUniformly.1 h1, by rw [h2]⟩
  have mem : ∀ n : ℕ, 0 < n → 1 / (n : ℝ) ∈ Icc (0 : ℝ) 1 := fun n hn =>
    ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.2 hn) (Nat.cast_nonneg n)⟩
  refine ⟨⟨fun f => Iff.rfl, slope_spec, norm_isGreatest, fun _ => rfl, norm1_isNorm⟩,
    fun f => ?_, fun u f g hf hg => ?_, point, fun u hu => ?_,
    ⟨wave_uniform.tendstoUniformlyOn, wave_slope, fun n => ?_, ?_⟩,
    hill_uniform, hill_slope, fun n => ?_, hill_slope_tendsto,
    fun n hn => ⟨mem n hn, hill_slope_peak hn⟩, ?_⟩
  · exact ((slope f).norm_coe_le_norm one).trans (le_add_of_nonneg_left (norm_nonneg _))
  · obtain ⟨h, h1, h2⟩ := point u g zero _ hg (hf.tendsto_at zero)
    exact ⟨h, funext fun x => tendsto_nhds_unique (h1.tendsto_at x) (hf.tendsto_at x), h2⟩
  · have c1 : CauchySeq fun n => (u n : C01) := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [dist_eq_norm]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have c2 : CauchySeq fun n => slope (u n) := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [dist_eq_norm, ← slope_sub]
      exact le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete c1
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete c2
    have hz : Tendsto (fun n => (u n : C01) zero) atTop (𝓝 (F zero)) :=
      ((continuous_eval_const zero).tendsto F).comp hF
    obtain ⟨f, h1, h2⟩ := limit_from_point hG hz
    refine ⟨f, ?_⟩
    have a := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add
      (tendsto_iff_norm_sub_tendsto_zero.1 hG)
    rw [add_zero] at a
    refine a.congr fun n => ?_
    rw [norm1, slope_sub, h2]
    rfl
  · simpa using wave_slope n 0
  · rintro ⟨g, hg⟩
    have := hg.tendsto_at (left_mem_Icc.2 zero_le_one)
    simp only [mul_zero, Real.cos_zero, mul_one] at this
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ this
  · exact (by fun_prop : Continuous fun x : ℝ => n * x).div (by fun_prop) fun x => by positivity
  · rintro ⟨g, hg⟩
    obtain ⟨n, hn, n0⟩ := ((Metric.tendstoUniformlyOn_iff.1 hg (1 / 4) (by norm_num)).and
      (eventually_gt_atTop 0)).exists
    have h := hn _ (mem n n0)
    -- the limit can only be 0
    rw [tendsto_nhds_unique (hg.tendsto_at (mem n n0)) (hill_slope_tendsto _), hill_slope_peak n0]
      at h
    norm_num [Real.dist_eq] at h

end Arche.Developments.HairsBreadth.Claim7
