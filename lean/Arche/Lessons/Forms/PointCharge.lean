import Mathlib
noncomputable section
open Real MeasureTheory Set
open scoped ContDiff
namespace Arche.Lessons.Forms.PointCharge
abbrev V := Fin 3 → ℝ
abbrev P := ℝ × ℝ
def e (i : Fin 3) : V := Pi.single i 1
def dot (x y : V) := x 0*y 0 + x 1*y 1 + x 2*y 2
def cross (x y : V) : V := ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
def curl (A : V → V) (x : V) : V :=
  let L := fderiv ℝ A x
  ![L (e 1) 2-L (e 2) 1,L (e 2) 0-L (e 0) 2,L (e 0) 1-L (e 1) 0]
def div (A : V → V) (x : V) := ∑ i, fderiv ℝ A x (e i) i
def radius (x : V) := √(dot x x)
def F (x : V) : V := fun i => x i / radius x ^ 3

lemma coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → V}
    {x : E} (ha : DifferentiableAt ℝ a x) (i : Fin 3) :
    HasFDerivAt (fun y => a y i) ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp
      (fderiv ℝ a x)) x :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x ha.hasFDerivAt

lemma dotD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → V}
    {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (u : E) :
    fderiv ℝ (fun y => dot (a y) (b y)) x u =
    dot (fderiv ℝ a x u) (b x) + dot (a x) (fderiv ℝ b x u) := by
  have H (i : Fin 3) := ((coord ha i).mul
    (coord hb i))
  have h := (((H 0).add (H 1)).add (H 2)).fderiv
  simp only [Pi.add_def, Pi.mul_def] at h
  unfold dot
  rw [h]
  simp
  ring

lemma sourceFree (x : V) (hx : x ≠ 0) : div F x = 0 := by
  have pos : 0 < dot x x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    unfold dot
    fin_cases i <;> simp at hi <;> nlinarith [sq_pos_of_ne_zero hi]
  have hr : radius x ≠ 0 := (Real.sqrt_pos.2 pos).ne'
  have sq : radius x ^ 2 = dot x x := Real.sq_sqrt pos.le
  have d : DifferentiableAt ℝ (fun y : V => dot y y) x := by unfold dot; fun_prop
  have dr := d.hasFDerivAt.sqrt pos.ne'
  have invD := (hasDerivAt_inv (pow_ne_zero 3 hr)).comp_hasFDerivAt x (dr.pow 3)
  have diff : DifferentiableAt ℝ F x := by
    apply differentiableAt_pi.mpr
    intro i
    simp only [F, div_eq_mul_inv]
    exact (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).differentiableAt.mul invD.differentiableAt
  have H (i : Fin 3) := DFunLike.congr_fun ((coord diff i).fderiv.symm.trans (by
    simp only [F, div_eq_mul_inv]
    exact (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt).mul invD).fderiv)) (e i)
  have dd (v : V) : fderiv ℝ (fun y => dot y y) x v = dot v x + dot x v := by
    simpa using dotD (differentiableAt_id (𝕜 := ℝ) (x := x)) differentiableAt_id v
  unfold div
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at H
  simp only [Fin.sum_univ_succ, H]
  simp [dd, radius]
  simp [dot, e]
  simp [radius,dot] at hr sq
  simp only [← pow_two] at hr sq
  field_simp
  nlinarith

def c (p : P) : V := ![sin p.1*cos p.2, sin p.1*sin p.2, cos p.1]
def u : P := (1,0)
def v : P := (0,1)
def ds (p : P) : V := ![cos p.1*cos p.2, cos p.1*sin p.2, -sin p.1]
def dt (p : P) : V := ![-sin p.1*sin p.2, sin p.1*cos p.2, 0]

lemma unit (p : P) : dot (c p) (c p) = 1 := by
  simp [dot,c]
  linear_combination sin p.1 ^ 2 * sin_sq_add_cos_sq p.2 + sin_sq_add_cos_sq p.1

lemma nonzero (p : P) : c p ≠ 0 := by
  intro h
  have := unit p
  simp [h,dot] at this

lemma smooth : ContDiff ℝ ∞ c := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [c] <;> fun_prop

lemma tangent (p : P) : fderiv ℝ c p u = ds p ∧ fderiv ℝ c p v = dt p := by
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have H (w : P) (i : Fin 3) := DFunLike.congr_fun
    (coord (smooth.differentiable (by simp) p) i).fderiv w
  constructor
  · ext i
    have hh := H u i
    fin_cases i <;> simp [c,ds] at hh ⊢
    all_goals
      rw [← hh]
      first | exact (DFunLike.congr_fun (a.sin.mul b.cos).fderiv u).trans (by simp [u,mul_comm]) |
        exact (DFunLike.congr_fun (a.sin.mul b.sin).fderiv u).trans (by simp [u,mul_comm]) |
        simpa [u] using! DFunLike.congr_fun a.cos.fderiv u
  · ext i
    have hh := H v i
    fin_cases i <;> simp [c,dt] at hh ⊢
    all_goals
      rw [← hh]
      first | exact (DFunLike.congr_fun (a.sin.mul b.cos).fderiv v).trans (by simp [v,mul_comm]) |
        exact (DFunLike.congr_fun (a.sin.mul b.sin).fderiv v).trans (by simp [v,mul_comm]) |
        simpa [v] using! DFunLike.congr_fun a.cos.fderiv v

lemma exterior (A : V → V) (x y z : V) :
    dot (fderiv ℝ A x y) z - dot (fderiv ℝ A x z) y = dot (curl A x) (cross y z) := by
  have H (w : V) : fderiv ℝ A x w = w 0 • fderiv ℝ A x (e 0) +
      w 1 • fderiv ℝ A x (e 1) + w 2 • fderiv ℝ A x (e 2) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [e]
  rw [H y,H z]
  simp [dot,curl,cross]
  ring

def face (A : V → V) (w : P) (p : P) := dot (A (c p)) (fderiv ℝ c p w)
variable {A : V → V}

lemma faceD (ha : ∀ x ≠ 0, ContDiffAt ℝ ∞ A x) (w z p : P) :
    fderiv ℝ (face A w) p z =
      dot (fderiv ℝ A (c p) (fderiv ℝ c p z)) (fderiv ℝ c p w) +
      dot (A (c p)) (fderiv ℝ (fderiv ℝ c) p z w) := by
  have h := (ha _ (nonzero p)).differentiableAt (by simp)
  have hc := smooth.differentiable (by simp) p
  have hd := (smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp) p
  have hw := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))
  have H := dotD (h.comp p hc) hw.differentiableAt z
  rw [fderiv_comp p h hc, hw.fderiv] at H
  simpa [face, Function.comp_def] using! H

lemma density (ha : ∀ x ≠ 0, ContDiffAt ℝ ∞ A x) (p : P) :
    fderiv ℝ (face A v) p u + fderiv ℝ (-face A u) p v =
      dot (curl A (c p)) (cross (ds p) (dt p)) := by
  have sym := smooth.contDiffAt.isSymmSndFDerivAt (x := p) (by simp) u v
  rw [fderiv_neg, neg_apply, faceD ha, faceD ha, sym,
      (tangent p).1, (tangent p).2, ← exterior]
  ring

lemma faceSmooth (ha : ∀ x ≠ 0, ContDiffAt ℝ ∞ A x) (w : P) :
    ContDiff ℝ 1 (face A w) := by
  have H : ContDiff ℝ 1 (A ∘ c) := contDiff_iff_contDiffAt.mpr fun p =>
    ((ha _ (nonzero p)).comp p smooth.contDiffAt).of_le (by simp)
  have D : ContDiff ℝ 1 (fun p => fderiv ℝ c p w) :=
    (smooth.fderiv_right (by simp)).clm_apply contDiff_const
  change ContDiff ℝ 1 (fun p => dot ((A ∘ c) p) (fderiv ℝ c p w))
  unfold dot
  have h := contDiff_pi.mp H
  have d := contDiff_pi.mp D
  exact (((h 0).mul (d 0)).add ((h 1).mul (d 1))).add ((h 2).mul (d 2))

lemma zeroFlux (ha : ∀ x ≠ 0, ContDiffAt ℝ ∞ A x) :
    (∫ s in (0:ℝ)..π, ∫ t in (0:ℝ)..2*π,
      dot (curl A (c (s,t))) (cross (ds (s,t)) (dt (s,t)))) = 0 := by
  have hf := faceSmooth ha v
  have hg := (faceSmooth ha u).neg
  have H := integral2_divergence_prod_of_hasFDerivAt (face A v) (-face A u)
    (fderiv ℝ (face A v)) (fderiv ℝ (-face A u)) 0 0 π (2*π)
    hf.continuous.continuousOn hg.continuous.continuousOn
    (fun p _ => (hf.differentiable (by simp) p).hasFDerivAt)
    (fun p _ => (hg.differentiable (by simp) p).hasFDerivAt)
    ((((hf.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
  have pole (t : ℝ) : face A v (π,t) = 0 ∧ face A v (0,t) = 0 := by
    simp only [face, (tangent _).2]
    simp [dot,dt]
  have seam (s : ℝ) : face A u (s,2*π) = face A u (s,0) := by
    simp only [face, (tangent _).1]
    simp [c,ds]
  simp_rw [← density ha]
  refine H.trans ?_
  simp [seam, fun t => (pole t).1, fun t => (pole t).2]

lemma chargeFlux (p : P) : dot (F (c p)) (cross (ds p) (dt p)) = sin p.1 := by
  have field : F (c p) = c p := by ext i; simp [F, radius, unit]
  have area : cross (ds p) (dt p) = sin p.1 • c p := by
    ext i
    fin_cases i <;> simp [cross,ds,dt,c]; ring_nf
    linear_combination sin p.1 * cos p.1 * sin_sq_add_cos_sq p.2
  rw [field,area]
  conv_rhs => rw [← mul_one (sin p.1), ← unit p]
  simp [dot]
  ring

/-- x.ana.forms.point-charge.solution. The punctured-space field has no smooth vector potential. -/
theorem pointCharge : (∀ x ≠ 0, div F x = 0) ∧
    ¬ ∃ A : V → V, (∀ x ≠ 0, ContDiffAt ℝ ∞ A x) ∧ ∀ x ≠ 0, F x = curl A x := by
  refine ⟨sourceFree, ?_⟩
  rintro ⟨A,ha,h⟩
  have H := zeroFlux ha
  simp_rw [fun p => (h _ (nonzero p)).symm, chargeFlux, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi] at H
  linarith [Real.pi_pos]

end Arche.Lessons.Forms.PointCharge
