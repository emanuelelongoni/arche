import Mathlib
noncomputable section
open MeasureTheory

namespace Arche.Lessons.Forms.Polygon

abbrev Point := ℝ × ℝ

def det (p q : Point) := p.1*q.2 - p.2*q.1
def beta (p v : Point) := det p v / 2

lemma exterior (p u v : Point) :
    fderiv ℝ (fun x => beta x v) p u - fderiv ℝ (fun x => beta x u) p v = det u v := by
  have D (w : Point) : fderiv ℝ (fun x => beta x w) p =
      (2:ℝ)⁻¹ • (w.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        w.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    unfold beta
    simp only [det, div_eq_mul_inv]
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const w.2).sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const w.1) |>.mul_const _).fderiv
  rw [D, D]
  simp [det]
  ring

def cube (p q r : Point) (s t : ℝ) := p + s • (q-p) + (s*t) • (r-q)
def jac (p q r : Point) (s t : ℝ) := det (q-p + t • (r-q)) (s • (r-q))

lemma jacobian (p q r : Point) (s t : ℝ) :
    HasDerivAt (fun a => cube p q r a t) (q-p + t • (r-q)) s ∧
    HasDerivAt (cube p q r s) (s • (r-q)) t ∧
    jac p q r s t = s * det (q-p) (r-q) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul, mul_one, one_smul] using! (((hasDerivAt_id' s).smul_const (q-p)).const_add p).add
      (((hasDerivAt_id' s).mul_const t).smul_const (r-q))
  · simpa only [one_mul, mul_one, one_smul] using! ((((hasDerivAt_id' t).const_mul s).smul_const (r-q)).const_add
      (p + s • (q-p)))
  · simp [jac, det]; ring

def edge (p q : Point) := ∫ t in (0:ℝ)..1, beta (p + t • (q-p)) (q-p)
def area (p q r : Point) := |det (q-p) (r-q)| / 2

lemma pullback (p q r : Point) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, jac p q r s t) = det (q-p) (r-q) / 2 := by
  simp_rw [fun s t => (jacobian p q r s t).2.2, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

lemma segment (p q : Point) : edge p q = det p q / 2 := by
  have h (t : ℝ) : beta (p + t • (q-p)) (q-p) = det p q / 2 := by
    simp [beta, det]; ring
  simp [edge, h]

-- Stokes on this cube, evaluated explicitly on the four oriented faces.
lemma stokes (p q r : Point) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, jac p q r s t) =
      edge q r - edge p p + edge p q - edge p r := by
  let a := det p (q-p)
  let b := det p (r-q)
  let d := det (q-p) (r-q)
  let Q : Point → ℝ := fun z => (z.1*b + z.1^2*d)* (2:ℝ)⁻¹
  let P : Point → ℝ := fun z => -(a+z.2*b)*(2:ℝ)⁻¹
  have Qp (s t : ℝ) : Q (s,t) = beta (cube p q r s t) (s • (r-q)) := by
    simp [Q,cube,beta,b,d,det]; ring
  have Pp (s t : ℝ) : P (s,t) = -beta (cube p q r s t) (q-p+t • (r-q)) := by
    simp [P,cube,beta,a,b,det]; ring
  have D (z : Point) :
      fderiv ℝ Q z (1,0) + fderiv ℝ P z (0,1) = jac p q r z.1 z.2 := by
    have X := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
    have Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
    have A : HasFDerivAt Q _ z :=
      ((X.mul_const b).add ((X.pow 2).mul_const d)).mul_const (2:ℝ)⁻¹
    have B : HasFDerivAt P _ z :=
      (((Y.mul_const b).const_add a).neg).mul_const (2:ℝ)⁻¹
    rw [A.fderiv,B.fderiv,(jacobian p q r _ _).2.2]
    simp [d]; ring
  have hQ : ContDiff ℝ 1 Q := by unfold Q; fun_prop
  have hP : ContDiff ℝ 1 P := by unfold P; fun_prop
  have H := integral2_divergence_prod_of_hasFDerivAt Q P (fderiv ℝ Q) (fderiv ℝ P)
    0 0 1 1 hQ.continuous.continuousOn hP.continuous.continuousOn
    (fun z _ => (hQ.differentiable (by simp) z).hasFDerivAt)
    (fun z _ => (hP.differentiable (by simp) z).hasFDerivAt)
    ((((hQ.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hP.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
  have top (s : ℝ) : P (s,1) = -beta (p+s • (r-p)) (r-p) := by
    rw [Pp]; simp [cube,add_assoc,← smul_add]
  have right (t : ℝ) : Q (1,t) = beta (q+t • (r-q)) (r-q) := by rw [Qp]; simp [cube]
  have bottom (s : ℝ) : P (s,0) = -beta (p+s • (q-p)) (q-p) := by rw [Pp]; simp [cube]
  have left (t : ℝ) : Q (0,t) = beta (p+t • (p-p)) (p-p) := by rw [Qp]; simp [cube]
  simp_rw [D,top,right,bottom,left,intervalIntegral.integral_neg] at H
  refine H.trans ?_
  unfold edge
  ring

lemma triangle (p q r : Point) (h : 0 ≤ det (q-p) (r-q)) :
    area p q r = edge p q + edge q r - edge p r := by
  unfold area
  rw [abs_of_nonneg h, ← pullback, stokes]
  have h0 : edge p p = 0 := by simp [edge,beta,det]
  rw [h0]; ring

-- A fan with apex p, starting at q, followed by the remaining vertices.
def fan (p q : Point) : List Point → ℝ
  | [] => 0
  | r :: rs => area p q r + fan p r rs

def oriented (p q : Point) : List Point → Prop
  | [] => True
  | r :: rs => 0 ≤ det (q-p) (r-q) ∧ oriented p r rs

def walk (cost : Point → Point → ℝ) (p q : Point) : List Point → ℝ
  | [] => cost q p
  | r :: rs => cost q r + walk cost p r rs

lemma cancellation (p q : Point) (rs : List Point) (h : oriented p q rs) :
    fan p q rs = edge p q + walk edge p q rs := by
  induction rs generalizing q with
  | nil => simp [fan, walk, segment, det]; ring
  | cons r rs ih =>
    rw [oriented] at h
    rw [fan, triangle p q r h.1, ih r h.2, walk]; ring

/-- x.ana.forms.polygon.solution. Area by a counterclockwise triangle fan. -/
theorem polygon (p q : Point) (rs : List Point) (h : oriented p q rs) :
    fan p q rs = edge p q + walk edge p q rs ∧
    fan p q rs = (det p q + walk det p q rs) / 2 ∧
    ∀ a b : Point, edge a b = beta a (b-a) := by
  refine ⟨cancellation p q rs h, ?_, ?_⟩
  · have aux (a : Point) (l : List Point) : walk edge p a l = walk det p a l / 2 := by
      induction l generalizing a with
      | nil => exact segment a p
      | cons b l ih => rw [walk, walk, segment, ih]; ring
    rw [cancellation p q rs h, aux, segment]; ring
  · intro a b
    simp [segment, beta, det]; ring

end Arche.Lessons.Forms.Polygon

