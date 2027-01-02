import Mathlib
import Arche.Developments.PercentsAdd.Basic
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Triple

/- Real specialization of LinearOde.Exponential. -/
variable {n : ℕ}
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

abbrev V (d : ℕ) := Fin d → ℝ

private def action : M n →L[ℝ] V n →L[ℝ] V n :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private lemma vectorD {T : ℝ → M n} {U : M n} {v : ℝ → V n} {w : V n}
    {t : ℝ} {J : Set ℝ} (h : HasDerivAt T U t) (k : HasDerivWithinAt v w J t) :
    HasDerivWithinAt (fun s => T s *ᵥ v s) (U *ᵥ v t + T t *ᵥ w) J t :=
  (action.hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt.clm_apply k

/-- ana.ode.exponential.proof (b). Existence and uniqueness by the moving inverse. -/
theorem initialValue (A : M n) (a : ℝ) (v : V n) :
    let x := fun t : ℝ => exp ((t-a) • A) *ᵥ v
    x a = v ∧ (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧
    ∀ y : ℝ → V n, y a = v → (∀ t, HasDerivAt y (A *ᵥ y t) t) → y = x := by
  intro x
  refine ⟨by simp [x], ?_, ?_⟩
  · intro t
    have d := (hasDerivAt_exp_smul_const' A (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at d
    have e := vectorD (J := Set.univ) d (hasDerivAt_const t v).hasDerivWithinAt
    rw [mulVec_zero, add_zero, hasDerivWithinAt_univ] at e
    unfold x
    rw [mulVec_mulVec]
    exact e
  · intro y hy dy
    let z := fun t : ℝ => exp (-((t-a) • A)) *ᵥ y t
    have dz (t : ℝ) : HasDerivAt z 0 t := by
      have d := (hasDerivAt_exp_smul_const A (-(t-a))).scomp t ((hasDerivAt_id' t).sub_const a).neg
      simp only [Function.comp_def, Pi.neg_apply, neg_smul, one_smul] at d
      have e := vectorD (J := Set.univ) d (dy t).hasDerivWithinAt
      rw [neg_mulVec, mulVec_mulVec, neg_add_cancel, hasDerivWithinAt_univ] at e
      exact e
    funext t
    have c := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt)
      (fun s => (dz s).deriv) t a
    have val : z t = v := c.trans (by simp [z,hy])
    change y t = exp ((t-a) • A) *ᵥ v
    rw [← val]
    unfold z
    have cancel : exp ((t-a) • A) * exp (-((t-a) • A)) = 1 := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl ((t-a) • A)).neg_right,add_neg_cancel,exp_zero]
    rw [mulVec_mulVec, cancel, one_mulVec]

open MeasureTheory

def A : M 3 := !![1,7,0;2,-4,5;3,0,1]

lemma traceA : A.trace = -2 := by norm_num [A,trace,Fin.sum_univ_succ]

def move (t : ℝ) : V 3 → V 3 := (exp (t • A)).mulVecLin

theorem triple :
    A.trace = -2 ∧
    (∀ v : V 3, ∀ u : ℝ → V 3,
      (u 0 = v ∧ ∀ t, HasDerivAt u (A *ᵥ u t) t) ↔ u = fun t => move t v) ∧
    (∀ t : ℝ, (exp (t • A)).det = Real.exp (-2*t)) ∧
    (∀ (t : ℝ) (S : Set (V 3)), volume (move t '' S) =
      ENNReal.ofReal (Real.exp (-2*t)) * volume S) ∧
    (∀ t : ℝ, 0 < t → Real.exp (-2*t) < 1) := by
  have d (t : ℝ) : (exp (t • A)).det = Real.exp (-2*t) := by
    rw [Arche.Developments.PercentsAdd.matrix_det_exp,trace_smul,traceA,smul_eq_mul,mul_comm,Real.exp_eq_exp_ℝ]
  refine ⟨traceA,?_,d,?_,?_⟩
  · intro v u
    have h := initialValue A 0 v
    simp only [sub_zero] at h
    exact ⟨fun p => h.2.2 u p.1 p.2, by rintro rfl; exact ⟨h.1,h.2.1⟩⟩
  · intro t S
    rw [move,Measure.addHaar_image_linearMap,Matrix.det_mulVecLin,d,abs_of_pos (Real.exp_pos _)]
  · intro t ht
    rw [Real.exp_lt_one_iff]
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Triple
