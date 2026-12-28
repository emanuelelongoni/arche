import Arche.Lessons.Astra.GeoEight1.Inequality
import Arche.Lessons.Astra.GeoEight1.Double
import Arche.Lessons.Astra.GeoEight1.Reflect
import Arche.Lessons.Astra.GeoEight1.Plus
import Arche.Lessons.Astra.GeoEight1.Minus

noncomputable section
open Set MeasureTheory Complex Filter Topology
open scoped Real
namespace Arche.Lessons.Astra.GeoEight1.Signs
open Paths Level

local notation "c₀" => (36 / π^2 : ℝ)
def pos (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re
lemma inject (x : ℝ) (hx : 0 ≤ x) : pos (x:ℂ) := by simpa [pos]

lemma axis (t : ℝ) (ht : 0 < t) :
    pos (-Phi 1 phi (ray t)) ∧ pos (Phi (-1) psi (ray t)) ∧
    pos (Phi 1 phi (ray t) + (c₀:ℂ)*Phi (-1) psi (ray t)) := by
  obtain ⟨a,b,ha,hb,pa,e⟩ := Inequality.certificate t⁻¹ (by positivity)
  have pb : 0 < b := pos_of_mul_pos_right (pa.trans e) (by positivity)
  have r : invS (ray t) = ray t⁻¹ := by
    unfold ray invS
    rw [ofReal_inv, div_eq_mul_inv, mul_inv, inv_I]
    ring
  have q : ray t ^ 2 = -((t:ℂ)^2) := by rw [ray,mul_pow,I_sq,neg_one_mul]
  simp only [Phi,r,q,ha,hb,one_mul,neg_mul,neg_neg]
  constructor
  · rw [← ofReal_pow,← ofReal_mul]; exact inject _ (by positivity)
  constructor
  · rw [← ofReal_pow,← ofReal_mul]; exact inject _ (by positivity)
  have he := inject (t^2*(c₀*b-a)) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr e.le))
  rw [ofReal_mul,ofReal_pow,ofReal_sub,ofReal_mul] at he
  convert he using 1
  ring

lemma integralPos (F : ℝ → ℂ) (s : ℝ) (hf : ∀ t : ℝ, 0 < t → pos (F t)) :
    pos (4 * sin (π*(s:ℂ)/2)^2 * ∫ t in Ioi (0:ℝ), F t * exp (-(π:ℂ)*s*t)) := by
  let f := fun t => (F t).re * Real.exp (-π*s*t)
  have he : (∫ t in Ioi (0:ℝ), F t * exp (-(π:ℂ)*s*t)) = ↑(∫ t in Ioi (0:ℝ), f t) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold f
    push_cast
    rw [show ((F t).re:ℂ) = F t by apply Complex.ext <;> simp [(hf t ht).1]]
  have nn : 0 ≤ ∫ t in Ioi (0:ℝ), f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (hf _ ht).2 (Real.exp_pos _).le
  rw [he]
  have e := inject (4 * Real.sin (π*s/2)^2 * ∫ t in Ioi (0:ℝ), f t) (by positivity)
  push_cast at e
  exact e


lemma large (s : ℝ) (hs : 2 < s) : pos (-h 1 phi s) ∧ pos (h (-1) psi s) := by
  obtain ⟨⟨_,d⟩,⟨_,b⟩,_⟩ := Plus.solution
  obtain ⟨⟨_,d'⟩,⟨_,b'⟩,_⟩ := Minus.solution
  rw [((Double.certificate d).2.2 _ b s hs).2,((Double.certificate d').2.2 _ b' s hs).2]
  unfold Double.L
  constructor
  · have e := integralPos (fun t => -Phi 1 phi (ray t)) s (fun t ht => (axis t ht).1)
    simp only [neg_mul,integral_neg,mul_neg] at e ⊢
    exact e
  exact integralPos (fun t => Phi (-1) psi (ray t)) s fun t ht => (axis t ht).2.1

def diff (s : ℂ) := h 1 phi s - (c₀:ℂ)*h (-1) psi s
lemma holo : DifferentiableOn ℂ diff {s | -1 < s.re} := by
  obtain ⟨_,d⟩ := Plus.solution.1
  obtain ⟨_,d'⟩ := Minus.solution.1
  exact (Double.certificate d).1.sub ((Double.certificate d').1.const_mul _)

lemma real (s : ℝ) (hs : -1 < s) : (diff s).im = 0 := by
  apply Reflect.real diff holo _ s hs
  intro t ht
  obtain ⟨⟨a,_⟩,b,_⟩ := large t ht
  simp at a
  simp only [diff,sub_im,mul_im,a,b,ofReal_im,zero_mul,mul_zero,add_zero,sub_zero]

lemma sign (s : ℝ) (hs : 2 ≤ s) : (diff s).re ≤ 0 := by
  have hc : ContinuousAt (fun t : ℝ => (diff t).re) s :=
    (holo.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (-1:ℝ) < (s:ℂ).re by rw [ofReal_re];linarith))).comp
        continuous_ofReal.continuousAt |>.re
  apply le_of_tendsto (hc.continuousWithinAt (s := Ioi s)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨⟨_,a⟩,_,b⟩ := large t (lt_of_le_of_lt hs ht)
  simp at a
  simp only [diff,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact sub_nonpos.mpr (a.trans (mul_nonneg (by positivity) b))

end Arche.Lessons.Astra.GeoEight1.Signs
