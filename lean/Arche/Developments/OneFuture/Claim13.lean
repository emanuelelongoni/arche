import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim13

/-!
Certificate for the claim `m13` of `dev.ana.contract.picard.one-future`, stated in
the problem "A law with a memory".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The second hint: the right side without `t` under the integral. -/
theorem split {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : (∫ s in (0 : ℝ)..t, (t - s) * g s) =
    t * (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..t, s * g s := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_mul]

/-- The right side of the equation, as a step on the continuous functions on `[0,T]`. -/
noncomputable def step {T : ℝ} (hT : 0 ≤ T) (u : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) where
  toFun t := 1 + ∫ s in (0 : ℝ)..t, (t.val - s) * u (projIcc 0 T hT s)
  continuous_toFun := by
    have c : Continuous fun s => u (projIcc 0 T hT s) := u.continuous.comp continuous_projIcc
    have p {g : ℝ → ℝ} (hg : Continuous g) : Continuous fun t => ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
    have := continuous_const (y := (1 : ℝ)).add
      ((continuous_id.mul (p c)).sub (p (continuous_id.mul c)))
    refine (this.comp continuous_subtypeVal).congr fun t => ?_
    simp [split c]

theorem step_apply {T : ℝ} (hT : 0 ≤ T) (u : C(Icc 0 T, ℝ)) (z : ℝ → ℝ)
    (hz : ∀ t : Icc 0 T, z t = u t) (t : Icc 0 T) :
    step hT u t = 1 + ∫ s in (0 : ℝ)..t, (t - s) * z s := by
  change (1 : ℝ) + _ = _
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.2.1] at hs
  have m : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
  simp only [projIcc_of_mem hT m, ← hz ⟨s, m⟩]

/-- `t - s` is at most `T`. -/
theorem step_dist {T : ℝ} (hT : 0 ≤ T) (u w : C(Icc 0 T, ℝ)) (t : Icc 0 T) :
    dist (step hT u t) (step hT w t) ≤
      ∫ s in (0 : ℝ)..t.val, T * dist (u (projIcc 0 T hT s)) (w (projIcc 0 T hT s)) := by
  have c (u : C(Icc 0 T, ℝ)) : Continuous fun s => (t.val - s) * u (projIcc 0 T hT s) :=
    (continuous_const.sub continuous_id).mul (u.continuous.comp continuous_projIcc)
  change dist ((1 : ℝ) + _) ((1 : ℝ) + _) ≤ _
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
    ((c u).intervalIntegrable _ _) ((c w).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
    (intervalIntegral.integral_mono_on t.2.1 (((c u).sub (c w)).norm.intervalIntegrable _ _)
      ((continuous_const.mul ((u.continuous.comp continuous_projIcc).dist
        (w.continuous.comp continuous_projIcc))).intervalIntegrable _ _) fun s hs => ?_)
  rw [← mul_sub, norm_mul, dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  exact mul_le_mul_of_nonneg_right (by linarith [hs.1, t.2.2]) (norm_nonneg _)

/-- `(e^t + e^(-t))/2` solves the equation, for all real times. -/
theorem cosh_solves (t : ℝ) :
    Real.cosh t = 1 + ∫ s in (0 : ℝ)..t, (t - s) * Real.cosh s := by
  have h : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => (t - s) * Real.sinh s + Real.cosh s)
      ((t - s) * Real.cosh s) s := fun s _ => by
    convert (((hasDerivAt_id' s).const_sub t).fun_mul (Real.hasDerivAt_sinh s)).fun_add
      (Real.hasDerivAt_cosh s) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The claim `m13`. -/
theorem certificate (T : ℝ) (hT : 0 < T) :
    -- the continuous solutions on `[0,T]` are exactly the function `(e^t + e^(-t))/2`
    (∀ u : ℝ → ℝ, (ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, u t = 1 + ∫ s in (0 : ℝ)..t, (t - s) * u s) ↔
      ∀ t ∈ Icc 0 T, u t = (Real.exp t + Real.exp (-t)) / 2) ∧
    -- the right side is a step `S` on the continuous functions
    ∃ S : C(Icc 0 T, ℝ) → C(Icc 0 T, ℝ),
      (∀ (u : C(Icc 0 T, ℝ)) (z : ℝ → ℝ), (∀ t : Icc 0 T, z t = u t) →
        ∀ t : Icc 0 T, S u t = 1 + ∫ s in (0 : ℝ)..t, (t - s) * z s) ∧
      -- the distance after `k` applications
      (∀ (u w : C(Icc 0 T, ℝ)) (D : ℝ), (∀ t, |u t - w t| ≤ D) →
        ∀ (k : ℕ) (t : Icc 0 T), |S^[k] u t - S^[k] w t| ≤ (T * t) ^ k / k.factorial * D) ∧
      -- some number of applications is a contraction, and there is exactly one fixed point
      (∃ k : ℕ, 1 ≤ k ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ u w, dist (S^[k] u) (S^[k] w) ≤ q * dist u w) ∧
      ∃! u, S u = u := by
  have con := some_iterate_contracts hT.le hT.le (step_dist hT.le)
  have one : ∃! u, step hT.le u = u := by
    obtain ⟨k, hk, q, q0, q1, h⟩ := con
    exact Power.power _ k hk q q0 q1 h
  -- a solution, restricted to `[0,T]`, is a fixed point
  have fixed (u : ℝ → ℝ) (cu : ContinuousOn u (Icc 0 T))
      (hu : ∀ t ∈ Icc 0 T, u t = 1 + ∫ s in (0 : ℝ)..t, (t - s) * u s) :
      step hT.le ⟨fun t => u t, cu.comp_continuous continuous_subtypeVal fun t => t.2⟩ =
        ⟨fun t => u t, cu.comp_continuous continuous_subtypeVal fun t => t.2⟩ :=
    ContinuousMap.ext fun t => (step_apply hT.le _ u (fun _ => rfl) t).trans (hu t t.2).symm
  refine ⟨fun u => ⟨fun ⟨cu, hu⟩ t ht => ?_, fun h => ?_⟩, step hT.le,
    step_apply hT.le, fun u w D h k t => ?_, con, one⟩
  · have := one.unique (fixed u cu hu)
      (fixed Real.cosh Real.continuous_cosh.continuousOn fun t _ => cosh_solves t)
    rw [← Real.cosh_eq]
    exact DFunLike.congr_fun this ⟨t, ht⟩
  · have h' : EqOn u Real.cosh (Icc 0 T) := fun t ht => (h t ht).trans (Real.cosh_eq t).symm
    refine ⟨Real.continuous_cosh.continuousOn.congr h', fun t ht => ?_⟩
    rw [h' ht, cosh_solves t]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [h' ⟨hs.1, hs.2.trans ht.2⟩]
  · simp only [← Real.dist_eq] at h ⊢
    exact iterate_bound hT.le hT.le (step_dist hT.le) h k t

end Arche.Developments.OneFuture.Claim13
