import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false

namespace Arche.Developments.RepeatingAStep.Claim5

open Set

/-!
Certificate for the claim `m5` of `dev.ana.contract.banach.repeating-a-step`, stated in the section
"Points that are not numbers".

The points are the elements of `C(I, ℝ)`, the continuous real functions on `I = [0, 1/2]`, with
Mathlib's distance, which the certificate identifies as the largest gap. An integral and a
derivative are taken of functions on the whole line, so `ext f` continues `f` by its end values to
the left of 0 and to the right of 1/2. Only its values on `[0, 1/2]` enter: the integral runs from 0
to `t`, and `HasDerivWithinAt … (Icc 0 (1/2)) t` is the derivative within `[0, 1/2]`, which is
one-sided at the two ends.
-/

/-- The interval `[0, 1/2]`. -/
noncomputable abbrev I : Set ℝ := Icc (0 : ℝ) (1 / 2)

theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

/-- The left end of the interval. -/
noncomputable def zero : I := ⟨0, le_refl 0, half_nonneg⟩

/-- `f`, continued to the line by its end values. -/
noncomputable def ext (f : C(I, ℝ)) : ℝ → ℝ := IccExtend half_nonneg f

theorem ext_apply (f : C(I, ℝ)) (t : I) : ext f t = f t := IccExtend_val half_nonneg f t

theorem continuous_ext (f : C(I, ℝ)) : Continuous (ext f) := f.continuous.Icc_extend'

theorem hasDerivAt_integral (f : C(I, ℝ)) (t : ℝ) :
    HasDerivAt (fun u => 1 + ∫ s in (0 : ℝ)..u, ext f s) (ext f t) t :=
  ((continuous_ext f).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add 1

/-- The step `(Tf)(t) = 1 + ∫₀ᵗ f`. -/
noncomputable def T (f : C(I, ℝ)) : C(I, ℝ) where
  toFun t := 1 + ∫ s in (0 : ℝ)..t, ext f s
  continuous_toFun :=
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_integral f t).continuousAt).comp
      continuous_subtypeVal

theorem T_apply (f : C(I, ℝ)) (t : I) : T f t = 1 + ∫ s in (0 : ℝ)..t, ext f s := rfl

theorem dist_isGreatest (f g : C(I, ℝ)) : IsGreatest (range fun t => |f t - g t|) (dist f g) := by
  have : Nonempty I := ⟨zero⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f := fun t => |f t - g t|) (f.continuous.sub g.continuous).abs.continuousOn
  refine ⟨⟨t, le_antisymm (ContinuousMap.dist_apply_le_dist (f := f) (g := g) t) ?_⟩, ?_⟩
  · exact ContinuousMap.dist_le_iff_of_nonempty.2 fun s => ht (mem_univ s)
  · rintro _ ⟨s, rfl⟩
    exact ContinuousMap.dist_apply_le_dist s

theorem contraction (f g : C(I, ℝ)) : dist (T f) (T g) ≤ 1 / 2 * dist f g := by
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  have hi (h : C(I, ℝ)) : IntervalIntegrable (ext h) MeasureTheory.volume 0 t :=
    (continuous_ext h).intervalIntegrable _ _
  have bound : ‖∫ s in (0 : ℝ)..t, (ext f s - ext g s)‖ ≤ dist f g * |(t : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
      ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc 0 (1 / 2) half_nonneg s)
  rw [T_apply, T_apply, dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hi f) (hi g)]
  refine bound.trans ?_
  rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
  exact mul_le_mul_of_nonneg_right t.2.2 dist_nonneg

/-- A formula for `f` on the interval serves under the integral. -/
theorem T_eq {f : C(I, ℝ)} {F : ℝ → ℝ} (h : ∀ t : I, f t = F t) (t : I) :
    T f t = 1 + ∫ s in (0 : ℝ)..t, F s := by
  rw [T_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.2.1] at hs
  exact (ext_apply f ⟨s, hs.1, hs.2.trans t.2.2⟩).trans (h _)

theorem fixed_iff (f : C(I, ℝ)) :
    T f = f ↔ f zero = 1 ∧ ∀ t : I, HasDerivWithinAt (ext f) (f t) I t := by
  constructor
  · intro h
    refine ⟨?_, fun t => ?_⟩
    · rw [← h, T_apply]
      simp [zero]
    · rw [← ext_apply f t]
      have same (s : ℝ) (hs : s ∈ I) : ext f s = 1 + ∫ u in (0 : ℝ)..s, ext f u := by
        rw [← T_apply f ⟨s, hs⟩, h]
        exact ext_apply f ⟨s, hs⟩
      exact (hasDerivAt_integral f t).hasDerivWithinAt.congr same (same t t.2)
  · rintro ⟨h0, h⟩
    ext t
    have key : ∫ s in (0 : ℝ)..t, ext f s = ext f t - ext f 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
        (continuous_ext f).continuousOn (fun s hs => ?_)
        ((continuous_ext f).intervalIntegrable _ _)
      have hs' : s ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans_le t.2.2⟩
      have := h ⟨s, Ioo_subset_Icc_self hs'⟩
      rw [← ext_apply f] at this
      exact this.hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    have e0 : ext f 0 = 1 := (ext_apply f zero).trans h0
    rw [T_apply, key, e0, ext_apply]
    ring

/-- The exponential function on `[0, 1/2]`. -/
noncomputable def expI : C(I, ℝ) := ⟨fun t => Real.exp t, by fun_prop⟩

theorem T_expI : T expI = expI := by
  ext t
  rw [T_eq (F := Real.exp) (fun _ => rfl), integral_exp, Real.exp_zero]
  show 1 + (Real.exp t - 1) = Real.exp t
  ring

/-- The claim `m5`. -/
theorem certificate :
    -- the distance is the largest gap
    (∀ f g : C(I, ℝ), IsGreatest (range fun t => |f t - g t|) (dist f g)) ∧
    -- `T` is the step of the claim
    (∀ (f : C(I, ℝ)) (t : I), T f t = 1 + ∫ s in (0 : ℝ)..t, ext f s) ∧
    -- and a contraction with the factor 1/2
    (∀ f g : C(I, ℝ), dist (T f) (T g) ≤ 1 / 2 * dist f g) ∧
    -- the first three steps of the walk from the function 1
    (∀ t : I, T^[1] 1 t = 1 + (t : ℝ) ∧
      T^[2] 1 t = 1 + (t : ℝ) + (t : ℝ) ^ 2 / 2 ∧
      T^[3] 1 t = 1 + (t : ℝ) + (t : ℝ) ^ 2 / 2 + (t : ℝ) ^ 3 / 6) ∧
    -- exactly one function is fixed, the exponential function on `[0, 1/2]`
    (∃ e : C(I, ℝ), (∀ t : I, e t = Real.exp t) ∧ ∀ f : C(I, ℝ), T f = f ↔ f = e) ∧
    -- `f` is fixed exactly when `f(0) = 1` and `f' = f`
    (∀ f : C(I, ℝ), T f = f ↔ f zero = 1 ∧ ∀ t : I, HasDerivWithinAt (ext f) (f t) I t) := by
  have w1 (t : I) : T^[1] 1 t = 1 + (t : ℝ) := by
    rw [Function.iterate_one, T_eq (F := fun _ => 1) (fun _ => rfl)]
    simp
  have w2 (t : I) : T^[2] 1 t = 1 + (t : ℝ) + (t : ℝ) ^ 2 / 2 := by
    rw [Function.iterate_succ_apply', T_eq (F := fun s => 1 + s) w1,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have w3 (t : I) : T^[3] 1 t = 1 + (t : ℝ) + (t : ℝ) ^ 2 / 2 + (t : ℝ) ^ 3 / 6 := by
    rw [Function.iterate_succ_apply', T_eq (F := fun s => 1 + s + s ^ 2 / 2) w2,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_div, integral_pow]
    simp
    ring
  refine ⟨dist_isGreatest, T_apply, contraction, fun t => ⟨w1 t, w2 t, w3 t⟩,
    ⟨expI, fun _ => rfl, fun f => ⟨fun h => ?_, ?_⟩⟩, fixed_iff⟩
  · have := contraction f expI
    rw [h, T_expI] at this
    exact dist_le_zero.1 (by linarith)
  · rintro rfl
    exact T_expI

end Arche.Developments.RepeatingAStep.Claim5
