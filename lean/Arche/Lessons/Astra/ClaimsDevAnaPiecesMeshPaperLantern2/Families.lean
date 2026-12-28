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
    simp only [PiLp.inner_apply,Fin.sum_univ_two]
    simp
    ring
  have hz : (‖e‖ * Real.sin γ * (‖a‖*‖b‖))^2 ≤
      (|⟪e,a⟫| * ‖b‖ + |⟪e,b⟫| * ‖a‖)^2 := by
    have H : -(⟪a,b⟫ * ⟪e,a⟫ * ⟪e,b⟫) ≤ ‖a‖ * ‖b‖ * |⟪e,a⟫| * |⟪e,b⟫| := by
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_mul]
      gcongr
      exact abs_real_inner_le_norm _ _
    have ht : ‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2 = (Real.sin γ * (‖a‖*‖b‖))^2 := by
      rw [hc, mul_pow, mul_pow, mul_pow, Real.sin_sq]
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

/-- The parameter h bounds the lengths from p. It need not be the diameter. -/
lemma size_bound {h : ℝ} (ha : ‖a‖ ≤ h) (hb : ‖b‖ ≤ h) (p : E) :
    diam (vertices p a b) ≤ 2*h := by
  have hh := (norm_nonneg _).trans ha
  have aux (x) (hx : x ∈ vertices p a b) : dist x p ≤ h := by
    rcases hx with rfl | rfl | h'
    · simpa using hh
    · simpa [dist_eq_norm] using ha
    · rw [show x = p+b from h']
      simpa [dist_eq_norm] using hb
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  linarith [aux x hx,aux y hy,dist_triangle_right x y p]

abbrev Family := ℝ → E → E → Prop

/-- Uniform convergence of the slope errors as the parameter goes to zero. -/
def Safe (K : Family) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ h : ℝ, 0 < h → h < δ → ∀ p a b : E, K h a b →
  ∀ u A c, Fits p a b M u A c → ∀ x ∈ triangle p a b, error u A c x < ε

def right : Family := fun h a b => ‖a‖ = h ∧ ‖b‖ = h^3 ∧ ⟪a,b⟫ = 0

def obtuse : Family := fun h a b =>
  0 < ‖a‖ ∧ 0 < ‖b‖ ∧ ‖a‖ ≤ h ∧ ‖b‖ ≤ h ∧
    InnerProductGeometry.angle a b = 179 * π / 180

def flat : Family := fun h a b =>
  ‖a‖ = h ∧ ‖b - (1/2:ℝ) • a‖ = h^2 ∧ ⟪a,b - (1/2:ℝ) • a⟫ = 0

def equal : Family := fun h a b => ‖a‖ = h ∧ ‖b‖ = h ∧ ‖a-b‖ = h

lemma fixed (K : Family) (γ : ℝ) (hs : 0 < Real.sin γ)
    (H : ∀ h : ℝ, 0 < h → h < 1 → ∀ a b, K h a b →
      0 < ‖a‖ ∧ 0 < ‖b‖ ∧ ‖a‖ ≤ h ∧ ‖b‖ ≤ h ∧
        ⟪a,b⟫ = Real.cos γ * (‖a‖ * ‖b‖)) : Safe K := by
  intro M hM ε hε
  refine ⟨min 1 (ε * Real.sin γ / (4*M+1)),by positivity,?_⟩
  intro h hh hd p a b hab u A c fit x hx
  obtain ⟨ha,hb,ha',hb',hc⟩ := H h hh (lt_min_iff.mp hd).1 a b hab
  apply (slope fit hM ha hb hc hs x hx).trans_lt
  rw [div_lt_iff₀ hs]
  have h1 := (lt_div_iff₀ (by positivity : 0 < 4*M+1)).mp (lt_min_iff.mp hd).2
  linarith [mul_le_mul_of_nonneg_left (size_bound ha' hb' p) hM]

lemma right_safe : Safe right := by
  apply fixed right (π/2) (by simp)
  rintro h hh h1 a b ⟨ha,hb,hc⟩
  rw [ha,hb,hc,Real.cos_pi_div_two,zero_mul]
  exact ⟨hh,by positivity,le_rfl,pow_le_of_le_one hh.le h1.le (by norm_num),rfl⟩

lemma obtuse_safe : Safe obtuse := by
  apply fixed obtuse (179*π/180) (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos]))
  rintro h _ _ a b ⟨ha,hb,ha',hb',hc⟩
  refine ⟨ha,hb,ha',hb',?_⟩
  rw [← hc, InnerProductGeometry.cos_angle_mul_norm_mul_norm]

lemma equal_safe : Safe equal := by
  apply fixed equal (π/3) (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos]))
  rintro h hh _ a b ⟨ha,hb,hc⟩
  rw [ha,hb,Real.cos_pi_div_three]
  refine ⟨hh,hh,le_rfl,le_rfl,?_⟩
  have he := norm_sub_sq_real a b
  rw [ha,hb,hc] at he
  linarith
