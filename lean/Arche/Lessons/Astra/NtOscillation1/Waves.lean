import Arche.Lessons.ExplicitFormula.Zeros

namespace Arche.Lessons.Astra.NtOscillation1.Waves

open Arche.Lessons.ExplicitFormula.Zeros Arche.Lessons.ExplicitFormula.Symmetry
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

def term (s z : ℂ) := (ord z : ℂ) * (s / (z * (s-z)))

private def coeff (T : ℝ) (z : ℂ) := (↑(1 - |z.im|/T) : ℂ) * ((ord z : ℂ)/z)
private def part (T v : ℝ) (z : ℂ) := coeff T z * exp (z.im * I * v)

def W (T v : ℝ) : ℂ := ∑ z ∈ box T, part T v z

lemma real (T v : ℝ) : (W T v).im = 0 := by
  have closed (z : ℂ) (hz : z ∈ box T) : conj z ∈ box T := by
    obtain ⟨⟨hz,h0,h1⟩,ht⟩ := memBox.mp hz
    have hn : z ≠ 1 := by rintro rfl; simp at h1
    exact memBox.mpr ⟨⟨by rw [← conj_eq_zero,conjugate hn,hz],h0,h1⟩,by simpa⟩
  have eq : conj (W T v) = W T v := by
    rw [W,map_sum]
    refine Finset.sum_bij' (fun z _ => conj z) (fun z _ => conj z) closed closed
      (fun _ _ => conj_conj _) (fun _ _ => conj_conj _) ?_
    intro z hz
    have hn : z ≠ 1 := by
      have h1 := (memBox.mp hz).1.2.2
      rintro rfl; simp at h1
    simp [part,coeff,ord,analyticOrderNatAt,orderConj hn,← exp_conj]
  have := congrArg Complex.im eq
  rw [conj_im] at this
  linarith

private lemma weight {T : ℝ} (ht : 0 < T) {z : ℂ} (hz : z ∈ box T) :
    0 ≤ 1 - |z.im|/T ∧ 1 - |z.im|/T ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one ht).mpr (memBox.mp hz).2),sub_le_self _ (by positivity)⟩

private lemma pair {T : ℝ} (ht : 0 < T) (v : ℝ) {z : ℂ} (hz : z ∈ box T)
    (hr : z.re = 1/2) :
    (part T v z).re + (part T (-v) z).re ≤ (ord z : ℝ) / ‖z‖^2 := by
  let w := exp (z.im * I * v)
  have e : exp (z.im * I * ↑(-v)) = conj w := by
    simp [w,← exp_conj]
  have hw : w.re ≤ 1 := (re_le_norm w).trans (by simp [w,norm_exp])
  have hh := weight ht hz
  calc
    _ = (1 - |z.im|/T) * w.re * ((ord z : ℝ) / ‖z‖^2) := by
      unfold part coeff
      rw [e]
      change (_ * w).re + _ = _
      simp only [mul_re, conj_re, conj_im, div_re, natCast_re, natCast_im, ofReal_re,
        ofReal_im, hr, normSq_eq_norm_sq]
      ring
    _ ≤ 1 * ((ord z : ℝ) / ‖z‖^2) :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hh.1 hw).trans hh.2) (by positivity)
    _ = _ := one_mul _

private lemma bound (h : ∀ z ∈ strip, z.re = 1/2)
    (hw : Summable (fun z : strip => (ord z : ℝ)/‖z.val‖^2)) {T : ℝ} (ht : 0 < T) (v : ℝ) :
    (W T v).re + (W T (-v)).re ≤ ∑' z : strip, (ord z : ℝ)/‖z.val‖^2 := by
  classical
  rw [W,W,re_sum,re_sum,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun z hz => pair ht v hz (h z (memBox.mp hz).1))).trans ?_
  refine le_trans ?_ (hw.sum_le_tsum ((box T).subtype (· ∈ strip)) (fun i _ => by positivity))
  exact le_of_eq (Finset.sum_subtype_of_mem (fun z : ℂ => (ord z : ℝ)/‖z‖^2)
    (p := (· ∈ strip)) (fun z hz => (memBox.mp hz).1)).symm

#check tendsto_tsum_of_dominated_convergence
#check integral_re
#check integral_finsetSum
#check Integrable.re
#check integrable_finsetSum
#check integral_exp_mul_Ioi
#check Real.tendsto_log_atTop
