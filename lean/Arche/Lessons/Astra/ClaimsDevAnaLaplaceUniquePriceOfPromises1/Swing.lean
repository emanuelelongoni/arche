import Mathlib
open Set Real MeasureTheory
open Filter
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Swing
noncomputable section

private lemma sine {p : ℝ} (hp : 0 < p) (k : ℝ) :
    IntegrableOn (fun t => exp (-p*t)*sin (k*t)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), exp (-p*t)*sin (k*t)) = k/(p^2+k^2) := by
  let a : ℂ := ⟨-p,k⟩
  have ha : a.re < 0 := neg_neg_of_pos hp
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have h := integral_im hi
  rw [integral_exp_mul_complex_Ioi ha] at h
  constructor
  · simpa [IntegrableOn, RCLike.im_to_complex, Complex.exp_im, a] using hi.im
  · simpa [RCLike.im_to_complex, Complex.exp_im, a, Complex.div_im, Complex.normSq_apply, sq, neg_div]
      using h

theorem streams :
    (∀ p k : ℝ, 0 < p → 0 < k →
      (∫ t in Ioi (0:ℝ), exp (-p*t)*sin (k*t)) = k/(p^2+k^2) ∧ k/(p^2+k^2) < 1/k) ∧
    1000 / (730*π) < 0.44 := by
  constructor
  · intro p k hp hk
    refine ⟨(sine hp k).2, ?_⟩
    field_simp
    nlinarith [sq_pos_of_pos hp]
  · field_simp
    linarith [pi_gt_d2]
