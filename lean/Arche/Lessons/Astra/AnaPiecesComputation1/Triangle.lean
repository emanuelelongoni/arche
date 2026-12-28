import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Triangle
open Set Metric InnerProductGeometry
open scoped ContDiff
noncomputable section

private lemma dot (x y : ℂ) : inner ℝ x y = x.re*y.re+x.im*y.im := by
  change (y * (star x)).re = _
  simp
  ring

private lemma plane (a b g : ℂ) (K : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : 0 < Real.sin (angle a b))
    (h₁ : |inner ℝ g a| ≤ K * ‖a‖) (h₂ : |inner ℝ g b| ≤ K * ‖b‖) :
    ‖g‖ ≤ 2*K / Real.sin (angle a b) := by
  let d := a.re*b.im - a.im*b.re
  have e : Real.sin (angle a b) * (‖a‖*‖b‖) = |d| := by
    rw [sin_angle_mul_norm_mul_norm, ← Real.sqrt_sq_eq_abs]
    congr 1
    simp only [dot, d]
    ring
  have id : inner ℝ g a • b - inner ℝ g b • a = d • (Complex.I * g) := by
    apply Complex.ext <;> simp [d, Complex.real_smul] <;> ring
  have h := norm_sub_le (inner ℝ g a • b) (inner ℝ g b • a)
  rw [id, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← e] at h
  apply (le_div_iff₀ hs).mpr
  apply le_of_mul_le_mul_right _ (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))
  linarith only [h, mul_le_mul_of_nonneg_right h₁ (norm_nonneg b),
    mul_le_mul_of_nonneg_right h₂ (norm_nonneg a)]

private lemma upper {g d q : ℝ → ℝ} {C t : ℝ}
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (d x) x)
    (hq : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt d (q x) x)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |q x| ≤ C)
    (ht : t ∈ Icc (0:ℝ) 1) :
    g t ≤ (1-t)*g 0 + t*g 1 + C/8 := by
  let F (x : ℝ) := g x + C/2*x^2
  let D (x : ℝ) := d x + C*x
  have hF (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt F (D x) x := by
    convert (hd x hx).add (((hasDerivAt_id' x).pow 2).const_mul (C/2)) using 1
    unfold D; ring
  have hD (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt D (q x + C) x := by
    simpa only [mul_one] using (hq x hx).add ((hasDerivAt_id' x).const_mul C)
  have hc : ConvexOn ℝ (Icc 0 1) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by linarith [(abs_le.mp (hb x (interior_subset hx))).1])
  have hh := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,F] at hh
  have hp := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  linarith only [hh, mul_nonneg hp (sq_nonneg (2*t-1))]

variable {T : Set ℂ} {u : ℂ → ℝ} {M h : ℝ} {β : ℂ →L[ℝ] ℝ} {α : ℝ}

def err (u : ℂ → ℝ) (α : ℝ) (β : ℂ →L[ℝ] ℝ) (x : ℂ) := u x - (α + β x)

private lemma along {p q : ℂ} (hc : Convex ℝ T) (hp : p ∈ T) (hq : q ∈ T)
    (hu : ∀ x ∈ T, ContDiffAt ℝ 2 u x) (α : ℝ) (β : ℂ →L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let v := q-p
    let z (r : ℝ) := p + r • v
    HasDerivAt (fun r => err u α β (z r)) ((fderiv ℝ u (z t)) v - β v) t ∧
    HasDerivAt (fun r => (fderiv ℝ u (z r)) v - β v) (fderiv ℝ (fderiv ℝ u) (z t) v v) t := by
  intro v z
  have dz : HasDerivAt z v t := by
    simpa [z] using ((hasDerivAt_id' t).smul_const v).const_add p
  have hs := hu (z t) (hc.add_smul_sub_mem hp hq ht)
  have ds := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dz
  have dd := ((hs.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt t dz
  refine ⟨ds.sub ((β.hasFDerivAt.comp_hasDerivAt t dz).const_add α), ?_⟩
  simpa using (dd.clm_apply (hasDerivAt_const t v)).sub_const (β v)

private lemma edge {p q x : ℂ} (hc : Convex ℝ T) (hp : p ∈ T) (hq : q ∈ T) (hx : x ∈ T)
    (hd : ∀ a ∈ T, ∀ b ∈ T, ‖a-b‖ ≤ h)
    (hu : ∀ y ∈ T, ContDiffAt ℝ 2 u y) (hm : 0 ≤ M)
    (hb : ∀ y ∈ T, ∀ a b, |fderiv ℝ (fderiv ℝ u) y a b| ≤ M*‖a‖*‖b‖)
    (e : err u α β p = err u α β q) :
    |inner ℝ (gradient u x - gradient (fun y => α + β y) x) (q-p)| ≤ M*h*‖q-p‖ := by
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (f := fun t : ℝ => err u α β (p+t • (q-p)))
    (f' := fun t => (fderiv ℝ u (p+t • (q-p))) (q-p) - β (q-p))
    (fun t ht => (along hc hp hq hu α β ht).1.continuousAt.continuousWithinAt)
    (by simpa using e) (fun t ht => (along hc hp hq hu α β (Ioo_subset_Icc_self ht)).1)
  let z := p + t • (q-p)
  have hz' : z ∈ T := hc.add_smul_sub_mem hp hq (Ioo_subset_Icc_self ht)
  have bound (y) (hy : y ∈ T) : ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hm
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm (norm_nonneg _))
    intro b
    rw [Real.norm_eq_abs]
    exact hb y hy a b
  have hh := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => ((hu y hy).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    bound hz' hx
  have he : β (q-p) = fderiv ℝ u z (q-p) := (sub_eq_zero.mp hz).symm
  rw [inner_sub_left, inner_gradient_left, inner_gradient_left,
    (β.hasFDerivAt.const_add α).fderiv, he, ← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
  exact ((fderiv ℝ u x - fderiv ℝ u z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left (hd x hx z hz') hm))
      (norm_nonneg _))

private lemma chord {p q x : ℂ} (hc : Convex ℝ T) (hp : p ∈ T) (hq : q ∈ T)
    (hx : x ∈ segment ℝ p q) (hd : ‖q-p‖ ≤ h)
    (hu : ∀ y ∈ T, ContDiffAt ℝ 2 u y) (hm : 0 ≤ M)
    (hb : ∀ y ∈ T, ∀ a b, |fderiv ℝ (fderiv ℝ u) y a b| ≤ M*‖a‖*‖b‖)
    {B : ℝ} (ha : |err u α β p| ≤ B) (hc' : |err u α β q| ≤ B) :
    |err u α β x| ≤ B + M*h^2/8 := by
  rw [segment_eq_image'] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  let z (s : ℝ) := p+s • (q-p)
  let g (s : ℝ) := err u α β (z s)
  let d (s : ℝ) := fderiv ℝ u (z s) (q-p) - β (q-p)
  let w (s : ℝ) := fderiv ℝ (fderiv ℝ u) (z s) (q-p) (q-p)
  have h₁ (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt g (d s) s := (along hc hp hq hu α β hs).1
  have h₂ (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt d (w s) s := (along hc hp hq hu α β hs).2
  have h₃ (s) (hs : s ∈ Icc (0:ℝ) 1) : |w s| ≤ M*h^2 := by
    refine (hb (z s) (hc.add_smul_sub_mem hp hq hs) _ _).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) hm
  have e₀ : |g 0| ≤ B := by simpa [g,z] using ha
  have e₁ : |g 1| ≤ B := by simpa [g,z] using hc'
  have a := upper h₁ h₂ h₃ ht
  have b := upper (g := -g) (d := -d) (q := -w) (C := M*h^2)
    (fun s hs => (h₁ s hs).neg) (fun s hs => (h₂ s hs).neg)
    (fun s hs => by simpa using h₃ s hs) ht
  simp only [Pi.neg_apply] at b
  change |g t| ≤ _
  have r := abs_le.mp e₀
  have l := abs_le.mp e₁
  apply abs_le.mpr
  constructor
  · linarith only [b, mul_le_mul_of_nonneg_left r.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left l.1 ht.1]
  · linarith only [a, mul_le_mul_of_nonneg_left r.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left l.2 ht.1]
