import Arche.Lessons.Forms.Winding
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Turns

open Arche.Lessons.Forms.Winding
open scoped ComplexConjugate
def turns (g : ℝ → ℂ) (n : ℝ) : Prop :=
  g 1 = g 0 ∧ (∀ t : ℝ, g t ≠ 0) ∧ (∫ t in (0:ℝ)..1, atV angle (g t) (deriv g t)) = n

lemma compute (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (w : ℝ → ℂ) (hw : Continuous w)
    (he : ∀ t, exp (w t) = g t) (ends : g 1 = g 0) (n : ℝ) (inc : w 1 - w 0 = n * P) :
    turns g n := by
  have ne (t) : g t ≠ 0 := he t ▸ exp_ne_zero (w t)
  refine ⟨ends,ne,?_⟩
  have h := (winding g hg.continuous.continuousOn (fun t _ => ne t) ends _
    (.segment zero_le_one g (fun _ _ => hg.contDiffAt) (fun _ _ => rfl))).2.2.1 w hw (fun t _ => he t)
  rw [h,← map_sub,inc]
  simp [L,P]
  field_simp

lemma unit (t) : ‖circle t‖ = 1 := by simp [circle,P,norm_exp]
lemma sm : ContDiff ℝ ∞ circle := (ofRealCLM.contDiff.mul contDiff_const).cexp
lemma ends : circle 1 = circle 0 := by simp [circle,P,exp_two_pi_mul_I]

def f : ℝ → ℂ := fun t => 1 + 1 / (2 * circle t ^ 3)
lemma hf (t) : f t ∈ slitPlane := mem_slitPlane_of_norm_lt_one (z := 1 / (2 * circle t ^ 3)) (by norm_num [unit])
lemma cf : Continuous f := by
  unfold f
  have c := sm.continuous
  have hn : ∀ t : ℝ, circle t ≠ 0 := fun t => exp_ne_zero _
  fun_prop (disch := intro t; exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (hn t)))
lemma first : turns (fun t => circle t ^ 3 + 1/2) 3 := by
  refine compute (fun t => circle t ^ 3 + 1/2) ((sm.pow 3).add contDiff_const)
    (fun t => 3 * ((t:ℂ) * P) + log (f t)) ?_ ?_ (by simp [ends]) 3 ?_
  · exact Continuous.add ((continuous_const.mul (continuous_ofReal.mul continuous_const))) (cf.clog hf)
  · intro t
    rw [exp_add,exp_log (slitPlane_ne_zero (hf t)),
      show exp (3 * ((t:ℂ) * P)) = circle t ^ 3 by
        unfold circle
        rw [show (3:ℂ) * ((t:ℂ) * P) = (t:ℂ)*P + (t:ℂ)*P + (t:ℂ)*P by ring,exp_add,exp_add];ring]
    unfold f
    have hn : circle t ≠ 0 := exp_ne_zero _
    field_simp
  · simp [f,ends]
lemma second : turns (fun t => circle t ^ 2 * (conj (circle t)) ^ 3) (-1) := by
  refine compute (fun t => circle t ^ 2 * (conj (circle t)) ^ 3) ((sm.pow 2).mul ((conjCLE.contDiff.comp sm).pow 3))
      (fun t => -((t:ℂ) * P)) ((continuous_ofReal.mul continuous_const).neg) ?_ (by simp [ends]) (-1) ?_
  · intro t
    have c : conj ((↑(t:ℝ):ℂ) * P) = -((t:ℂ) * P) := by simp [P,map_ofNat]
    simp only [circle,← exp_conj,c,exp_neg]
    field_simp
  · simp
lemma third : turns (fun t => 3 + circle t) 0 := by
  refine compute (fun t => 3 + circle t) (contDiff_const.add sm) (fun t => log (3 + circle t)) ?_ ?_ (by simp [ends]) 0 ?_
  · apply (continuous_const.add sm.continuous).clog
    intro t
    apply mem_slitPlane_iff.mpr
    left
    have h := abs_re_le_norm (circle t)
    rw [unit,abs_le] at h
    norm_num
    linarith
  · intro t
    apply exp_log
    intro h
    have r := congrArg norm (eq_neg_of_add_eq_zero_right h)
    norm_num [unit] at r
  · simp [ends]
theorem certificate :
    turns (fun t => circle t ^ 3 + 1/2) 3 ∧
    turns (fun t => circle t ^ 2 * (conj (circle t)) ^ 3) (-1) ∧
    turns (fun t => 3 + circle t) 0 := by
  exact ⟨first,second,third⟩
end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Turns
