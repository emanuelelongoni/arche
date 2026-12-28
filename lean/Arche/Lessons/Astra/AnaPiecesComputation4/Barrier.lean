import Arche.Lessons.Astra.AnaPiecesComputation4.Boundary
import Arche.Lessons.Astra.AnaPiecesComputation4.Maximum
noncomputable section
namespace Arche.Lessons.Astra.AnaPiecesComputation4.Barrier
open Complex Boundary Maximum InnerProductSpace
set_option maxHeartbeats 1000000

def R (w : ℂ) := (9615967 - 11132068*w + 205562*w^2 - 5823*w^3 + 9349594/(6+w))/1000000000
def F (z : ℂ) := (R (z^4)).re
lemma form (w : ℂ) :
    (R w).re = (polyPart w.re (w.im^2) +
      9349594*((6+w.re)/((6+w.re)^2+w.im^2)))/1000000000 := by
  unfold R polyPart
  rw [show (1000000000:ℂ) = ((1000000000:ℝ):ℂ) by norm_num, div_ofReal_re,
      div_eq_mul_inv (9349594:ℂ), add_re, mul_re 9349594, inv_re, normSq_apply]
  simp [pow_succ]
  ring

lemma fourth (z : ℂ) :
    (z^4).re = z.re^4 - 6*z.re^2*z.im^2 + z.im^4 ∧
    (z^4).im = 4*z.re*z.im*(z.re^2-z.im^2) := by
  simp [pow_succ]; constructor <;> ring

lemma regular (z : ℂ) (hz : z ∈ box) : AnalyticAt ℂ (fun z => R (z^4)) z := by
  have hn : 6+z^4 ≠ 0 := by
    intro he
    have e := congrArg Complex.re he
    norm_num [(fourth z).1] at e
    have h₁ := sq_le_sq.mpr (hz.1.trans (le_abs_self 1))
    have h₂ := sq_le_sq.mpr (hz.2.trans (le_abs_self 1))
    nlinarith [mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _), sq_nonneg (z.re^2-z.im^2)]
  unfold R
  fun_prop (disch := first | exact hn | norm_num)

lemma side (z : ℂ) (hz : z ∈ box) (ho : z ∉ inside) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ normSq z = 1+t ∧
      (z^4).re = X t ∧ (z^4).im^2 = Y t := by
  have h₁ := sq_le_sq.mpr (hz.1.trans (le_abs_self 1))
  have h₂ := sq_le_sq.mpr (hz.2.trans (le_abs_self 1))
  rw [normSq_apply, (fourth z).1, (fourth z).2]
  rcases le_or_gt 1 |z.re| with h|h
  · have a : z.re^2 = 1 := by rw [← sq_abs, le_antisymm hz.1 h, one_pow]
    refine ⟨z.im^2, sq_nonneg _, by simpa using h₂, ?_, ?_, ?_⟩ <;>
      simp only [X, Y, ← sq, show z.re^4 = (z.re^2)^2 by ring, mul_pow, a] <;> ring
  · have a : z.im^2 = 1 := by
      rw [← sq_abs, le_antisymm hz.2 (not_lt.mp fun he => ho ⟨h,he⟩), one_pow]
    refine ⟨z.re^2, sq_nonneg _, by simpa using h₁, ?_, ?_, ?_⟩ <;>
      simp only [X, Y, ← sq, show z.im^4 = (z.im^2)^2 by ring, mul_pow, a] <;> ring


lemma error (z : ℂ) (hz : z ∈ box) (ho : z ∉ inside) :
    |F z - (normSq z - 1)/16| ≤ 1/50000 := by
  obtain ⟨t,hl,hu,hn,hx,hy⟩ := side z hz ho
  have hd : 0 < den t := by
    have hh : 0 < 6+X t := by unfold X; nlinarith
    unfold den Y
    positivity
  unfold F
  rw [form,hx,hy,hn]
  have e := edge t hl hu
  rw [abs_le] at e ⊢
  unfold Boundary.residual at e
  change _ ≤ (polyPart (X t) (Y t) + 9349594*((6+X t)/den t))/1000000000 - _ ∧ _
  constructor <;> unfold den at * <;> field_simp <;> linarith


lemma center (u : ℂ → ℝ) (hc : ContinuousOn u box)
    (hb : ∀ z ∈ box, z ∉ inside → u z = 0)
    (hh : HarmonicOnNhd (fun z => u z + (normSq z - 1)/16) inside) :
    0.07365 < u 0 ∧ u 0 < 0.0737 := by
  let v := fun z => u z + (normSq z - 1)/16
  have cv : ContinuousOn v box := by unfold v; fun_prop
  have cf : ContinuousOn F box := fun z hz =>
    (regular z hz).continuousAt.re.continuousWithinAt
  have hf : HarmonicOnNhd F inside := fun z hz =>
    (regular z ⟨le_of_lt hz.1, le_of_lt hz.2⟩).harmonicAt_re
  have lo := principle _ (cf.sub cv) (hf.sub hh) (1/50000) (by
    intro z hz ho
    simp only [Pi.sub_apply, v, hb z hz ho, zero_add]
    exact (abs_le.mp (error z hz ho)).2)
  have hi := principle _ (cv.sub cf) (hh.sub hf) (1/50000) (by
    intro z hz ho
    simp only [Pi.sub_apply, v, hb z hz ho, zero_add]
    linarith [(abs_le.mp (error z hz ho)).1])
  have e : F 0 = 33522698/3000000000 := by
    unfold F
    rw [form]
    norm_num [polyPart]
  simp only [Pi.sub_apply, v, e, map_zero] at hi lo
  constructor <;> linarith

end Arche.Lessons.Astra.AnaPiecesComputation4.Barrier
