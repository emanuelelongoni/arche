import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.AnaFlux2.Rod

/-- In coordinates divided by the pin, the triangle has vertices 0, 1 and
`offset`. Its real coordinate is determined by subtracting the squared lengths. -/
def along (a b : ℝ) (z : ℂ) : ℝ := (1 + (a / ‖z‖)^2 - (b / ‖z‖)^2) / 2
def heightSq (a b : ℝ) (z : ℂ) : ℝ := (a / ‖z‖)^2 - along a b z ^ 2
def offset (a b s : ℝ) (z : ℂ) : ℂ :=
  (along a b z : ℂ) + ↑(s * Real.sqrt (heightSq a b z)) * Complex.I

def elbow (a b s : ℝ) (z : ℂ) : ℂ := offset a b s z * z
def rod (a b s : ℝ) (z : ℂ) : ℂ := (z - elbow a b s z) / (b : ℂ)

variable {a b s : ℝ} {z : ℂ}

lemma height_pos (ha : 0 < a) (hb : 0 < b) (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) :
    0 < heightSq a b z := by
  have hz := lt_of_le_of_lt (abs_nonneg _) hl
  have h₁ : 0 < ‖z‖^2 - (a-b)^2 := by
    rw [sub_pos, ← sq_abs (a-b)]
    exact pow_lt_pow_left₀ hl (abs_nonneg _) (by decide)
  have h₂ : 0 < (a+b)^2 - ‖z‖^2 := by nlinarith
  have h : heightSq a b z =
      (‖z‖^2 - (a-b)^2) * ((a+b)^2 - ‖z‖^2) / (4 * ‖z‖^4) := by
    unfold heightSq along
    field_simp
    ring
  rw [h]
  exact div_pos (mul_pos h₁ h₂) (by positivity)

lemma elbow_smooth (ha : 0 < a) (hb : 0 < b) (_hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) : ContDiffAt ℝ 1 (elbow a b s) z := by
  have hz := lt_of_le_of_lt (abs_nonneg _) hl
  have dn : ContDiffAt ℝ 1 (fun x : ℂ => ‖x‖) z := contDiffAt_id.norm ℝ (norm_pos_iff.mp hz)
  have ds (t : ℝ) : ContDiffAt ℝ 1 (fun x : ℂ => (t / ‖x‖)^2) z :=
    (contDiffAt_const.div dn hz.ne').pow 2
  have da : ContDiffAt ℝ 1 (along a b) z :=
    ((contDiffAt_const.add (ds a)).sub (ds b)).div_const _
  have dh : ContDiffAt ℝ 1 (heightSq a b) z := (ds a).sub (da.pow 2)
  have dy : ContDiffAt ℝ 1 (fun x => s * Real.sqrt (heightSq a b x)) z :=
    contDiffAt_const.mul (dh.sqrt (height_pos ha hb hl hu).ne')
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z da).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z dy).mul contDiffAt_const)).mul contDiffAt_id

lemma rod_smooth (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) : ContDiffAt ℝ 1 (rod a b s) z :=
  (contDiffAt_id.sub (elbow_smooth ha hb hs hl hu)).div_const _

lemma pin_eq (_ha : 0 < a) (hb : 0 < b) (_hs : s = 1 ∨ s = -1)
    (_hl : |a-b| < ‖z‖) (_hu : ‖z‖ < a+b) :
    z = elbow a b s z + (b : ℂ) * rod a b s z := by
  unfold rod
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]
  ring

lemma offset_norms (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) :
    ‖offset a b s z‖ = a / ‖z‖ ∧ ‖1 - offset a b s z‖ = b / ‖z‖ := by
  have hh := Real.sq_sqrt (height_pos ha hb hl hu).le
  unfold heightSq at hh
  have sy : (s * Real.sqrt (heightSq a b z)) ^ 2 =
      (a / ‖z‖)^2 - along a b z ^ 2 := by
    rw [mul_pow, show s ^ 2 = 1 by rcases hs with rfl|rfl <;> norm_num, one_mul]
    exact hh
  have h₁ := Complex.sq_norm_sub_sq_re (offset a b s z)
  have h₂ := Complex.sq_norm_sub_sq_re (1 - offset a b s z)
  simp [offset, -Complex.ofReal_mul] at h₁ h₂
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg ha.le (norm_nonneg z))).mp
    unfold offset
    linarith
  · have hx : 2 * along a b z = 1 + (a / ‖z‖)^2 - (b / ‖z‖)^2 := by unfold along; ring
    apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg hb.le (norm_nonneg z))).mp
    unfold offset
    linarith

lemma norm_elbow (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) : ‖elbow a b s z‖ = a := by
  have hz := lt_of_le_of_lt (abs_nonneg _) hl
  rw [elbow, norm_mul, (offset_norms ha hb hs hl hu).1, div_mul_cancel₀ _ hz.ne']

lemma norm_rod (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) : ‖rod a b s z‖ = 1 := by
  have hz := lt_of_le_of_lt (abs_nonneg _) hl
  rw [rod, elbow, ← one_sub_mul, norm_div, norm_mul, (offset_norms ha hb hs hl hu).2,
    div_mul_cancel₀ _ hz.ne', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, div_self hb.ne']

lemma elbow_side (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) :
    0 < s * (elbow a b s z / z).im := by
  have hz := norm_pos_iff.mp (lt_of_le_of_lt (abs_nonneg _) hl)
  rw [elbow, mul_div_cancel_right₀ _ hz]
  have hh := Real.sqrt_pos.mpr (height_pos ha hb hl hu)
  rcases hs with rfl|rfl <;> simpa [offset] using hh

lemma elbow_slit (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) :
    elbow a b s z / z ∈ Complex.slitPlane := by
  have h := elbow_side ha hb hs hl hu
  exact Complex.mem_slitPlane_iff.mpr (.inr (right_ne_zero_of_mul h.ne'))

lemma rod_slit (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b) :
    rod a b s z / z ∈ Complex.slitPlane := by
  have hz := norm_pos_iff.mp (lt_of_le_of_lt (abs_nonneg _) hl)
  have hn := right_ne_zero_of_mul (elbow_side ha hb hs hl hu).ne'
  refine Complex.mem_slitPlane_iff.mpr (.inr ?_)
  rw [rod, div_right_comm, sub_div, div_self hz, Complex.div_ofReal_im]
  simp [hn, hb.ne']

/-- Two distances determine the real part, then the side chooses the imaginary part. -/
lemma unique (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hl : |a-b| < ‖z‖) (hu : ‖z‖ < a+b)
    {J e : ℂ} (hJ : ‖J‖ = a) (he : ‖e‖ = 1) (hp : z = J + (b : ℂ) * e)
    (hside : 0 < s * (J / z).im) :
    J = elbow a b s z ∧ e = rod a b s z := by
  have hz := norm_pos_iff.mp (lt_of_le_of_lt (abs_nonneg _) hl)
  have eqdist (K u : ℂ) (hk : ‖K‖ = a) (hi : ‖u‖ = 1) (hp' : z = K + (b : ℂ) * u) :
      ‖K / z‖ = a / ‖z‖ ∧ ‖1 - K / z‖ = b / ‖z‖ := by
    constructor
    · rw [norm_div, hk]
    · rw [← div_self hz, ← sub_div, show z - K = (b : ℂ) * u by linear_combination hp',
        norm_div, norm_mul, hi, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  have coord (w : ℂ) (hw : ‖w‖ = a / ‖z‖ ∧ ‖1 - w‖ = b / ‖z‖) :
      w.re = along a b z ∧ w.im ^ 2 = heightSq a b z := by
    have h₁ := Complex.sq_norm_sub_sq_re w
    have h₂ := Complex.sq_norm_sub_sq_re (1 - w)
    rw [hw.1] at h₁
    rw [hw.2, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h₂
    have hx : w.re = along a b z := by unfold along; linarith
    exact ⟨hx, by rw [heightSq, ← hx, h₁]⟩
  have hj := coord _ (eqdist J e hJ he hp)
  have hk := coord _ (eqdist _ _ (norm_elbow ha hb hs hl hu) (norm_rod ha hb hs hl hu)
    (pin_eq ha hb hs hl hu))
  have hs' := elbow_side ha hb hs hl hu
  have heq : J = elbow a b s z := by
    apply (div_left_inj₀ hz).mp
    apply Complex.ext (hj.1.trans hk.1.symm)
    rcases hs with rfl|rfl <;> nlinarith [hj.2, hk.2]
  refine ⟨heq, ?_⟩
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne')
  linear_combination pin_eq ha hb hs hl hu - hp - heq

end Arche.Lessons.Astra.AnaFlux2.Rod
