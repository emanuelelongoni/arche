import Arche.Lessons.Contractions.Picard
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
The linear differential equation `M' = A M` with `M(0) = 1` for a continuous family `A(t)` of
linear maps, and Gronwall's inequality for a function that starts at zero.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Arche.Lessons.Mechanics.LinearEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `M` solves `M' = A M` on `[0, T]` with `M(0) = 1`. -/
def Linear (A : ℝ → E →L[ℝ] E) (T : ℝ) (M : ℝ → E →L[ℝ] E) : Prop :=
  M 0 = ContinuousLinearMap.id ℝ E ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt M ((A t).comp (M t)) (Icc 0 T) t

/-- The linear equation has a solution on the whole interval: iterate the integral equation. -/
lemma exists_linear {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) :
    ∃ M, Linear A T M := by
  open Contractions.Gronwall in
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  let val := fun (X : C(Icc 0 T, E →L[ℝ] E)) (s : ℝ) => X (projIcc 0 T hT s)
  have cv : ∀ X, Continuous (val X) := fun X => X.continuous.comp continuous_projIcc
  let g := fun X s => (A s).comp (val X s)
  have cg : ∀ X, ContinuousOn (g X) (Icc 0 T) := fun X => hA.clm_comp (cv X).continuousOn
  let G := fun X t => ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, g X s
  have dG : ∀ X, ∀ t ∈ Icc 0 T, HasDerivWithinAt (G X) (g X t) (Icc 0 T) t :=
    fun X t ht => (primitive (cg X) ht).const_add _
  let F : C(Icc 0 T, E →L[ℝ] E) → C(Icc 0 T, E →L[ℝ] E) := fun X =>
    ⟨fun t => G X t, continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (G X) (Icc 0 T) from fun t ht => (dG X t ht).continuousWithinAt)⟩
  have step : ∀ X Y t, dist (F X t) (F Y t) ≤
      ∫ s in (0 : ℝ)..t.val, C * dist (X (projIcc 0 T hT s)) (Y (projIcc 0 T hT s)) := by
    intro X Y t
    change dist (G X t) (G Y t) ≤ _
    unfold G
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      (integ (cg X) t.property) (integ (cg Y) t.property)]
    apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
    apply intervalIntegral.integral_mono_on t.property.1
      (integ ((cg X).sub (cg Y)).norm t.property)
      ((continuous_const.mul ((cv X).dist (cv Y))).intervalIntegrable _ _)
    intro s hs
    change ‖(A s).comp (val X s) - (A s).comp (val Y s)‖ ≤ C * dist (val X s) (val Y s)
    rw [← ContinuousLinearMap.comp_sub, dist_eq_norm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC s ⟨hs.1, hs.2.trans t.property.2⟩) (norm_nonneg _))
  obtain ⟨X, hX, -⟩ := Contractions.Picard.power hT C0 F step
  have fix : ∀ t ∈ Icc 0 T, val X t = G X t := by
    intro t ht
    have := DFunLike.congr_fun hX.symm (⟨t, ht⟩ : Icc 0 T)
    exact (congrArg X (projIcc_of_mem hT ht)).trans this
  refine ⟨val X, ?_, fun t ht => (dG X t ht).congr fix (fix t ht)⟩
  rw [fix 0 ⟨le_rfl, hT⟩]
  simp [G]

/-- Gronwall's inequality for a function that starts at zero. -/
lemma gronwall_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d d' : ℝ → F}
    {T e : ℝ} {L : ℝ≥0} (he : 0 ≤ e) (h0 : d 0 = 0)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt d (d' s) (Icc 0 T) s)
    (bd : ∀ s ∈ Icc 0 T, ‖d' s‖ ≤ L * ‖d s‖ + e) :
    ∀ t ∈ Icc 0 T, ‖d t‖ ≤ T * e * Real.exp (L * T) := by
  intro t ht
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := d) (f' := d') (δ := 0) (K := L)
    (ε := e) (a := 0) (b := T) (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) (by simp [h0])
    (fun s hs => bd s ⟨hs.1, hs.2.le⟩) t ht
  rw [sub_zero] at g
  have T0 : 0 ≤ T := ht.1.trans ht.2
  have key : gronwallBound 0 L e t ≤ t * e * Real.exp (L * t) := by
    by_cases hL : (L : ℝ) = 0
    · rw [hL, gronwallBound_K0]
      simp [mul_comm]
    · have pos : (0 : ℝ) < L := lt_of_le_of_ne L.2 (Ne.symm hL)
      rw [gronwallBound_of_K_ne_0 hL]
      have h1 : Real.exp (L * t) - 1 ≤ L * t * Real.exp (L * t) := by
        have h2 := Real.add_one_le_exp (-(L * t))
        have h3 : Real.exp (-(L * t)) * Real.exp (L * t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (L * t)]
      calc 0 * Real.exp (L * t) + e / L * (Real.exp (L * t) - 1)
          ≤ 0 * Real.exp (L * t) + e / L * (L * t * Real.exp (L * t)) := by gcongr
        _ = t * e * Real.exp (L * t) := by field_simp; ring
  refine g.trans (key.trans ?_)
  gcongr
  · exact ht.2
  · exact ht.2

variable {T : ℝ} {M : ℝ → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- The solution of the linear equation is unique. -/
lemma linear_unique {A : ℝ → E →L[ℝ] E} {N : ℝ → E →L[ℝ] E} {L : ℝ≥0}
    (hA : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ L) (hM : Linear A T M) (hN : Linear A T N) :
    ∀ t ∈ Icc 0 T, N t = M t := by
  intro t ht
  have g := gronwall_zero (d := fun s => N s - M s) (d' := fun s => (A s).comp (N s - M s))
    (L := L) (T := T) (e := 0) le_rfl (by simp [hN.1, hM.1])
    (fun s hs => by
      rw [ContinuousLinearMap.comp_sub]
      exact (hN.2 s hs).sub (hM.2 s hs))
    (fun s hs => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))) t ht
  rw [mul_zero, zero_mul] at g
  exact sub_eq_zero.mp (norm_le_zero_iff.mp g)

end Arche.Lessons.Mechanics.LinearEquation
