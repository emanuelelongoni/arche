import Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Triple
open scoped Matrix.Norms.Operator
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Which

open Matrix NormedSpace Filter Topology
abbrev V (n : ℕ) := Fin n → ℝ

def Occurs (f : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → V n) (i : Fin n),
    (∀ t, HasDerivAt u (A *ᵥ u t) t) ∧ ∀ t ∈ s, u t i = f t

variable {n : ℕ}

lemma analytic (A : Triple.M n) (u : ℝ → V n)
    (h : ∀ t, HasDerivAt u (A *ᵥ u t) t) (i : Fin n) :
    AnalyticOnNhd ℝ (fun t => u t i) Set.univ := by
  have e := (Triple.initialValue A 0 (u 0)).2.2 u rfl h
  simp only [sub_zero] at e
  conv => arg 2; ext t; rw [e]
  intro t _
  let ev : Triple.M n →L[ℝ] ℝ :=
    (show Triple.M n →ₗ[ℝ] ℝ from
      {toFun := fun B => (B *ᵥ u 0) i
       map_add' := by intros; rw [add_mulVec]; rfl
       map_smul' := by intros; rw [smul_mulVec]; rfl}).toContinuousLinearMap
  let L := ContinuousLinearMap.toSpanSingleton ℝ A
  exact (ev.analyticAt _).comp ((exp_analytic (𝕂 := ℝ) (L t)).comp (L.analyticAt t))

lemma reciprocal : ¬ Occurs (fun t => 1/(1+t)) (Set.Ici 0) := by
  rintro ⟨n,A,u,i,h,eq⟩
  have a := analytic A u h i
  have e : AnalyticOnNhd ℝ (fun t => (1+t)*u t i) Set.univ :=
    fun t ht => (analyticAt_const.add analyticAt_id).mul (a t ht)
  have q : (fun t => (1+t)*u t i) = fun _ => 1 := by
    apply e.eq_of_eventuallyEq (z₀ := 1) (fun _ _ => analyticAt_const)
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [eq t (le_of_lt ht)]
    field_simp

  simpa using congrFun q (-1)

lemma fast : ¬ Occurs (fun t => Real.exp (t^2)) := by
  rintro ⟨n,A,u,i,h,eq⟩
  let L := A.mulVecLin.toContinuousLinearMap
  let t := ‖L‖ + ‖u 0‖ + 1
  have ht : 1 ≤ t := by unfold t; linarith [norm_nonneg L, norm_nonneg (u 0)]
  have e := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := u) (f' := fun t => A *ᵥ u t) (a := 0) (b := t) (K := ‖L‖) (ε := 0)
    (continuous_iff_continuousAt.mpr fun s => (h s).continuousAt).continuousOn
    (fun s _ => (h s).hasDerivWithinAt) le_rfl
    (fun s _ => by rw [add_zero]; exact L.le_opNorm (u s)) t ⟨by linarith,le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at e
  have a := (norm_le_pi_norm (u t) i).trans e
  rw [eq t (Set.mem_univ _), Real.norm_of_nonneg (Real.exp_pos _).le,
    ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub] at a
  have l : t^2 - ‖L‖*t = (‖u 0‖+1)*t := by unfold t; ring
  rw [l] at a
  nlinarith [Real.add_one_le_exp ((‖u 0‖+1)*t), norm_nonneg (u 0)]

lemma poly : Occurs (fun t => t^2) := by
  refine ⟨3,!![0,2,0; 0,0,1; 0,0,0],fun t => ![t^2,t,1],0,fun t => ?_,fun _ _ => rfl⟩
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_succ]
  · convert (hasDerivAt_id' t).pow 2 using 1; norm_num
  · exact hasDerivAt_id' t
  · exact hasDerivAt_const t (1:ℝ)

lemma oscillate : Occurs (fun t => t*Real.cos (3*t)) := by
  refine ⟨4,!![0,-3,1,0; 3,0,0,1; 0,0,0,-3; 0,0,3,0],
    fun t => ![t*Real.cos (3*t),t*Real.sin (3*t),Real.cos (3*t),Real.sin (3*t)],
    0,fun t => ?_, fun _ _ => rfl⟩
  have c := ((hasDerivAt_id' t).const_mul (3 : ℝ)).cos
  have s := ((hasDerivAt_id' t).const_mul (3 : ℝ)).sin
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_succ]
  · convert (hasDerivAt_id' t).mul c using 1; ring
  · convert (hasDerivAt_id' t).mul s using 1; ring
  · convert c using 1; ring
  · convert s using 1; ring

lemma squared : Occurs (fun t => Real.cos t ^ 2) := by
  refine ⟨3, !![0,-2,0; 1,0,-1; 0,2,0],
    fun t => ![Real.cos t ^ 2, Real.cos t * Real.sin t, Real.sin t ^ 2],
    0, fun t => ?_, fun _ _ => rfl⟩
  have c := Real.hasDerivAt_cos t
  have s := Real.hasDerivAt_sin t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_succ]
  · convert c.pow 2 using 1; ring
  · convert c.mul s using 1; ring
  · convert s.pow 2 using 1; ring

theorem certificate :
    Occurs (fun t => t^2) ∧ ¬ Occurs (fun t => 1/(1+t)) (Set.Ici 0) ∧
    Occurs (fun t => t*Real.cos (3*t)) ∧ ¬ Occurs (fun t => Real.exp (t^2)) ∧
    Occurs (fun t => Real.cos t ^ 2) :=
  ⟨poly,reciprocal,oscillate,fast,squared⟩

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Which
