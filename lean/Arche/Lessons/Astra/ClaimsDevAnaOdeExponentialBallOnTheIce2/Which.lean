import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Which

open Matrix NormedSpace Filter Topology
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ

def Occurs (f : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → V n) (i : Fin n),
    (∀ t, HasDerivAt u (A *ᵥ u t) t) ∧ ∀ t ∈ s, u t i = f t

variable {n : ℕ}

lemma analytic (L : V n →L[ℝ] V n) (u : ℝ → V n)
    (h : ∀ t, HasDerivAt u (L (u t)) t) (i : Fin n) :
    AnalyticOnNhd ℝ (fun t => u t i) Set.univ := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => exp (s • (-L)) (u s)) 0 t := by
    have e := (hasDerivAt_exp_smul_const (-L) t).clm_apply (h t)
    simpa [ContinuousLinearMap.mul_apply] using e
  have eq (t : ℝ) : u t = exp (t • L) (u 0) := by
    have a := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
      (fun x => (d x).deriv) t 0
    simp only [zero_smul, exp_zero, ContinuousLinearMap.one_apply, smul_neg] at a
    rw [← a, ← ContinuousLinearMap.mul_apply,
      ← exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel, exp_zero]
    rfl
  have E : u = fun t => exp (t • L) (u 0) := funext eq
  rw [E]
  intro t _
  let ev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (V n) (u 0))
  exact (ev.analyticAt _).comp ((exp_analytic (𝕂 := ℝ) (t • L)).comp
    (ContinuousLinearMap.toSpanSingleton ℝ L |>.analyticAt t))

lemma reciprocal : ¬ Occurs (fun t => 1/(1+t)) (Set.Ici 0) := by
  rintro ⟨n,A,u,i,h,eq⟩
  have a := analytic A.mulVecLin.toContinuousLinearMap u h i
  have e : AnalyticOnNhd ℝ (fun t => (1+t)*u t i) Set.univ :=
    fun t ht => (analyticAt_const.add analyticAt_id).mul (a t ht)
  have q : (fun t => (1+t)*u t i) = fun _ => 1 := by
    apply e.eq_of_eventuallyEq (z₀ := 1) (fun _ _ => analyticAt_const)
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [eq t (le_of_lt ht)]
    field_simp

  simpa using congrFun q (-1)

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Which
