import Mathlib

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped RealInnerProductSpace Real

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Families

abbrev E := EuclideanSpace ℝ (Fin 2)
def vertices (p a b : E) := ({p,p+a,p+b} : Set E)
def triangle (p a b : E) := convexHull ℝ (vertices p a b)
def error (u : E → ℝ) (A : E →L[ℝ] ℝ) (c : ℝ) (x : E) :=
  ‖gradient u x - gradient (fun y => A y + c) x‖

structure Fits (p a b : E) (M : ℝ) (u : E → ℝ) (A : E →L[ℝ] ℝ) (c : ℝ) : Prop where
  smooth : ∀ x ∈ triangle p a b, ContDiffAt ℝ 2 u x
  hess : ∀ x ∈ triangle p a b, ∀ v w : E,
    |fderiv ℝ (fderiv ℝ u) x v w| ≤ M * ‖v‖ * ‖w‖
  corners : ∀ x ∈ vertices p a b, u x = A x + c

/-- The longest distance between vertices also bounds every chord. -/
lemma chord {s : Set E} (hs : s.Finite) {x y : E}
    (hx : x ∈ convexHull ℝ s) (hy : y ∈ convexHull ℝ s) : ‖x-y‖ ≤ diam s := by
  rw [← dist_eq_norm]
  apply mem_closedBall.mp
  apply convexHull_min _ (convex_closedBall y (diam s)) hx
  intro z hz
  rw [mem_closedBall, dist_comm]
  apply mem_closedBall.mp
  apply convexHull_min _ (convex_closedBall z (diam s)) hy
  intro v hv
  exact mem_closedBall.mpr (dist_le_diam_of_mem hs.isBounded hv hz)

/-- Rolle's theorem along a leg provides a point at which the directional
derivative is precisely the slope of the affine interpolant. -/
lemma rolle {s : Set E} (hs : Convex ℝ s) {u : E → ℝ}
    (hu : ∀ x ∈ s, DifferentiableAt ℝ u x)
    {p a : E} {r : ℝ} (hr : 0 < r) (hp : p ∈ s) (hq : p + r • a ∈ s)
    (A : E →L[ℝ] ℝ) (c : ℝ) (h1 : u p = A p + c)
    (h2 : u (p + r • a) = A (p + r • a) + c) :
    ∃ z ∈ s, fderiv ℝ u z a = A a := by
  let q := p + r • a
  let l := AffineMap.lineMap (k := ℝ) p q
  let e (x : E) := u x - (A x + c)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (e ∘ l)
      ((fderiv ℝ u (l t) - A) (q-p)) t := by
    have hu' := (hu (l t) (hs.lineMap_mem hp hq ht)).hasFDerivAt
    exact (hu'.sub (A.hasFDerivAt.add_const c)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hc : ContinuousOn (e ∘ l) (Icc 0 1) := fun t ht => (he t ht).continuousAt.continuousWithinAt
  have eq : (e ∘ l) 0 = (e ∘ l) 1 := by simp [e,l,q,h1,h2]
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero
    (f' := fun t => (fderiv ℝ u (l t) - A) (q-p)) zero_lt_one hc eq
    (fun t h => he t (Ioo_subset_Icc_self h))
  refine ⟨l t, hs.lineMap_mem hp hq (Ioo_subset_Icc_self ht), ?_⟩
  rw [show q-p = r • a by simp [q],map_smul, smul_eq_mul] at ht'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left hr.ne')

/-- Recover both components of the gradient from its projections onto
the two sides. No lower bound on the ratio of the two lengths is needed. -/
lemma projections (a b e : E) (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    {γ R : ℝ} (hc : ⟪a,b⟫ = Real.cos γ * (‖a‖ * ‖b‖)) (hs : 0 < Real.sin γ)
    (pa : |⟪e,a⟫| ≤ R * ‖a‖) (pb : |⟪e,b⟫| ≤ R * ‖b‖) :
    ‖e‖ ≤ 2 * R / Real.sin γ := by
  have hr : 0 ≤ R := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans pa) ha
  have gram : ‖e‖^2 * (‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2) =
      (⟪e,a⟫ * ‖b‖)^2 + (⟪e,b⟫ * ‖a‖)^2 - 2*⟪a,b⟫*⟪e,a⟫*⟪e,b⟫ := by
    rw [mul_pow,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply,Fin.sum_univ_two]
    ring
  have hz : (‖e‖ * Real.sin γ * (‖a‖*‖b‖))^2 ≤
      (|⟪e,a⟫| * ‖b‖ + |⟪e,b⟫| * ‖a‖)^2 := by
    have H : -(⟪a,b⟫ * ⟪e,a⟫ * ⟪e,b⟫) ≤ ‖a‖ * ‖b‖ * |⟪e,a⟫| * |⟪e,b⟫| := by
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_mul]
      gcongr
      exact abs_real_inner_le_norm _ _
    have ht : ‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2 = (Real.sin γ * (‖a‖*‖b‖))^2 := by
      rw [hc, mul_pow, mul_pow, mul_pow, ← Real.one_sub_cos_sq]
      ring
    rw [ht,← mul_pow, ← mul_assoc] at gram
    rw [gram,add_sq]
    simp only [mul_pow,sq_abs]
    linarith
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  refine (le_of_sq_le_sq hz (by positivity)).trans ?_
  calc
    _ ≤ R*‖a‖ * ‖b‖ + R*‖b‖ * ‖a‖ := by gcongr
    _ = _ := by ring

variable {p a b : E} {u : E → ℝ} {M c : ℝ} {A : E →L[ℝ] ℝ}

lemma slope (fit : Fits p a b M u A c) (hM : 0 ≤ M) (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    {γ : ℝ} (hc : ⟪a,b⟫ = Real.cos γ * (‖a‖ * ‖b‖)) (hs : 0 < Real.sin γ)
    (x : E) (hx : x ∈ triangle p a b) :
    error u A c x ≤ 2 * M * diam (vertices p a b) / Real.sin γ := by
  have cv : Convex ℝ (triangle p a b) := convex_convexHull _ _
  have du (y) (hy : y ∈ triangle p a b) := (fit.smooth y hy).differentiableAt (by norm_num)
  have dd (y) (hy : y ∈ triangle p a b) : DifferentiableAt ℝ (fderiv ℝ u) y :=
    ((fit.smooth y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have bound (y) (hy : y ∈ triangle p a b) : ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs]
    exact fit.hess y hy v w
  have comp (v : E) (hv : p+v ∈ vertices p a b) :
      |⟪gradient u x - gradient (fun y => A y + c) x, v⟫| ≤ M * diam (vertices p a b) * ‖v‖ := by
    have hp : p ∈ vertices p a b := by simp [vertices]
    have hq : p + (1:ℝ) • v ∈ vertices p a b := by simpa
    obtain ⟨z,hz,hz'⟩ := rolle cv du zero_lt_one (subset_convexHull ℝ _ hp)
      (subset_convexHull ℝ _ hq) A c (fit.corners _ hp) (fit.corners _ hq)
    have h := cv.norm_image_sub_le_of_norm_fderiv_le dd bound hz hx
    have h1 := (fderiv ℝ u x - fderiv ℝ u z).le_opNorm v
    have hl : HasFDerivAt (fun y => A y + c) A x := A.hasFDerivAt.add_const c
    rw [inner_sub_left, ← (du x hx).hasGradientAt.fderiv_apply,
      ← hl.differentiableAt.hasGradientAt.fderiv_apply, hl.fderiv, ← hz', ← Real.norm_eq_abs]
    have sf : (vertices p a b).Finite := by unfold vertices; simp
    exact h1.trans (mul_le_mul_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_left (chord sf hx hz) hM)) (norm_nonneg _))
  rw [mul_assoc]
  exact projections a b _ ha hb hc hs (comp a (by simp [vertices])) (comp b (by simp [vertices]))
