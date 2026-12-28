import Mathlib
import Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Chord

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Shell
noncomputable section

open Real Set intervalIntegral

def distQ (R d t : ℝ) := √(R^2 + d^2 - 2*R*d*t)
def axis (R d : ℝ) (k : ℕ) (t : ℝ) := (d - R*t) / distQ R d t ^ k

variable {R d : ℝ}

lemma sqpos (hd : 0 ≤ d) (hr : d < R) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    0 < R^2 + d^2 - 2*R*d*t := by
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr),
    mul_nonneg (mul_nonneg (hd.trans hr.le) hd) (sub_nonneg.mpr ht.2)]

lemma cont (hd : 0 ≤ d) (hr : d < R) (k : ℕ) :
    ContinuousOn (axis R d k) (Icc (-1) 1) := by
  unfold axis distQ
  have a : Continuous (fun t : ℝ => d - R*t) := by fun_prop
  have b : Continuous (fun t : ℝ => √(R^2+d^2-2*R*d*t) ^ k) := by fun_prop
  exact a.continuousOn.div b.continuousOn
    (fun t ht => pow_ne_zero k (sqrt_pos_of_pos (sqpos hd hr ht)).ne')

lemma cancel (hd : 0 ≤ d) (hr : d < R) :
    (∫ t in (-1:ℝ)..1, axis R d 3 t) = 0 := by
  rcases hd.eq_or_lt with h|h
  · subst d
    simp [axis, distQ, intervalIntegral.integral_div]
    left
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  let F (t : ℝ) := (d*t-R) / distQ R d t / d^2
  have der (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (axis R d 3 t) t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have hp := sqpos hd hr ht
    have hs := sqrt_pos_of_pos hp
    have hg := ((((hasDerivAt_id' t).const_mul (2*R*d)).const_sub
      (R^2+d^2)).sqrt hp.ne')
    have hf := ((((hasDerivAt_id' t).const_mul d).sub_const R).div hg hs.ne').div_const (d^2)
    convert hf using 1
    all_goals try rfl
    unfold axis distQ
    have eq := sq_sqrt hp.le
    generalize √(R^2+d^2-2*R*d*t) = s at eq hs ⊢
    field_simp
    nlinarith
  rw [integral_eq_sub_of_hasDerivAt der (by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact cont hd hr 3)]
  have l : distQ R d (-1) = R+d := by
    unfold distQ
    rw [show R^2+d^2-2*R*d*(-1) = (R+d)^2 by ring, sqrt_sq (by linarith)]
  have r : distQ R d 1 = R-d := by
    unfold distQ
    rw [show R^2+d^2-2*R*d*1 = (R-d)^2 by ring, sqrt_sq (by linarith)]
  dsimp only [F]
  rw [l,r]
  have h₁ : 0 < R-d := by linarith
  have h₂ : 0 < R+d := by linarith
  field_simp
  ring
lemma towards (hd : 0 < d) (hr : d < R) :
    0 < ∫ t in (-1:ℝ)..1, axis R d 2 t := by
  let L := √(R^2-d^2)
  have hc : ContinuousOn (fun t => L * axis R d 3 t) (Icc (-1) 1) :=
    continuousOn_const.mul (cont hd.le hr 3)
  have comp (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      axis R d 2 t - L * axis R d 3 t =
      (d - R*t) * (distQ R d t - L) / distQ R d t ^ 3 := by
    have hs : 0 < distQ R d t := sqrt_pos_of_pos (sqpos hd.le hr ht)
    unfold axis
    field_simp
  have lt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1:ℝ) < 1) hc (cont hd.le hr 2)
  have a : 0 < R^2-d^2 := by nlinarith
  have zero : (∫ t in (-1:ℝ)..1, L * axis R d 3 t) = 0 := by
    rw [intervalIntegral.integral_const_mul, cancel hd.le hr, mul_zero]
  rw [← zero] -- replace only the lower bound
  apply lt
  · intro t ht
    rw [← sub_nonneg, comp t ⟨ht.1.le,ht.2⟩]
    apply div_nonneg _ (pow_nonneg (sqrt_nonneg _) _)
    rcases le_total (R*t) d with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (sqrt_le_sqrt
        (by nlinarith [mul_le_mul_of_nonneg_left h hd.le])))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (sqrt_le_sqrt
        (by nlinarith [mul_le_mul_of_nonneg_left h hd.le])))
  · refine ⟨0, by norm_num, ?_⟩
    rw [← sub_pos, comp 0 (by norm_num)]
    exact div_pos (mul_pos (by linarith) (sub_pos.mpr
      (Real.sqrt_lt_sqrt a.le (by nlinarith)))) (pow_pos (sqrt_pos_of_pos
        (sqpos hd.le hr (by norm_num))) 3)

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure Frame (e u v : E) : Prop where
  he : ‖e‖ = 1
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  eu : ⟪e,u⟫ = 0
  ev : ⟪e,v⟫ = 0
  uv : ⟪u,v⟫ = 0

def point (C e u v : E) (R t φ : ℝ) :=
  C + (R*t) • e + (R*√(1-t^2)*cos φ) • u + (R*√(1-t^2)*sin φ) • v

/-- Height divided by R and longitude are equal-area coordinates, dA = R² dt dφ. -/
def pull (C P e u v : E) (R : ℝ) (k : ℕ) :=
  R^2 • ∫ t in (-1:ℝ)..1, ∫ φ in (0:ℝ)..2*π,
    let w := point C e u v R t φ - P
    (‖w‖ ^ k)⁻¹ • w

variable {C P e u v : E}

omit [CompleteSpace E] in
lemma distance (f : Frame e u v) (hp : P-C = d • e)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    ‖point C e u v R t φ - P‖ = distQ R d t := by
  have H : 0 ≤ 1 - t^2 := by nlinarith [ht.1,ht.2]
  have eq : point C e u v R t φ - P =
      (R*t-d) • e + (R*√(1-t^2)*cos φ) • u + (R*√(1-t^2)*sin φ) • v := by
    unfold point
    rw [sub_smul, ← hp]
    abel
  rw [eq, ← sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, distQ]
  congr 1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    f.eu, f.ev, f.uv, (real_inner_comm e u).trans f.eu, (real_inner_comm e v).trans f.ev,
    (real_inner_comm u v).trans f.uv]
  simp only [real_inner_self_eq_norm_sq, f.he, f.hu, f.hv]
  linear_combination R^2 * (√(1-t^2))^2 * sin_sq_add_cos_sq φ + R^2 * sq_sqrt H

lemma ringIntegral (t : ℝ) :
    (∫ φ in (0:ℝ)..2*π, point C e u v R t φ - P) =
    (2*π) • (C + (R*t) • e - P) := by
  unfold point
  rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_const_mul, integral_sin, integral_cos, smul_sub]
  exact smul_comm _ _ _

lemma reduce (f : Frame e u v) (hp : P-C = d • e) (k : ℕ) :
    pull C P e u v R k = (R^2 * (2*π) * ∫ t in (-1:ℝ)..1, axis R d k t) • (-e) := by
  unfold pull
  rw [mul_smul, mul_smul, ← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_smul (2*π)]
  apply congrArg (fun z : E => R^2 • z)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  dsimp only
  simp_rw [distance f hp ht, intervalIntegral.integral_smul, ringIntegral]
  have h : C + (R*t) • e - P = (d-R*t) • (-e) := by
    rw [smul_neg, sub_smul, ← hp]
    abel
  rw [h, axis, div_eq_mul_inv, mul_smul]
  module

open InnerProductGeometry in
theorem hollow (f : Frame e u v) (hp : P-C = d • e) (hd : 0 ≤ d) (hr : d < R) :
    (∀ A B : E, ‖A-C‖ = R → ‖B-C‖ = R →
      angle (B-A) (C-A) = angle (A-B) (C-B)) ∧
    pull C P e u v R 3 = 0 := by
  refine ⟨fun A B ha hb => Chord.angles C A B (ha.trans hb.symm), ?_⟩
  rw [reduce f hp, cancel hd hr, mul_zero, zero_smul]

theorem inward (f : Frame e u v) (hp : P-C = d • e) (hd : 0 < d) (hr : d < R) :
    pull C P e u v R 2 ≠ 0 ∧
      ∃ a : ℝ, 0 < a ∧ pull C P e u v R 2 = a • (C-P) := by
  let m := R^2 * (2*π) * ∫ t in (-1:ℝ)..1, axis R d 2 t
  have hm : 0 < m := mul_pos (by have := hd.trans hr; positivity) (towards hd hr)
  have he : e ≠ 0 := norm_pos_iff.mp (by rw [f.he]; norm_num)
  rw [reduce f hp]
  refine ⟨smul_ne_zero hm.ne' (neg_ne_zero.mpr he), m/d, div_pos hm hd, ?_⟩
  rw [← neg_sub P C, hp, ← smul_neg, smul_smul, div_mul_cancel₀ _ hd.ne']


end
end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Shell
