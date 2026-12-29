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
  smooth : ∀ x ∈ triangle p a b, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x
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
  have du (y) (hy : y ∈ triangle p a b) := (fit.smooth y hy).1
  have dd (y) (hy : y ∈ triangle p a b) : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (fit.smooth y hy).2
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

def X : E →L[ℝ] ℝ := EuclideanSpace.proj 0
def Y : E →L[ℝ] ℝ := EuclideanSpace.proj 1
def valley (z : E) := X z * X z
def tilt := (-1/4:ℝ) • Y

lemma dv (z : E) :
    HasFDerivAt valley (X z • X + X z • X) z := X.hasFDerivAt.mul X.hasFDerivAt

lemma ddv (z : E) : HasFDerivAt (fderiv ℝ valley) (X.smulRight X + X.smulRight X) z := by
  have e : fderiv ℝ valley = fun y => X y • X + X y • X := funext fun y => (dv y).fderiv
  have d := (X.hasFDerivAt (x := z)).smul_const X
  rw [e]
  exact d.add d

lemma valley_bound (z v w : E) :
    |fderiv ℝ (fderiv ℝ valley) z v w| ≤ 2 * ‖v‖ * ‖w‖ := by
  rw [(ddv z).fderiv]
  change |X v * X w + X v * X w| ≤ _
  rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,← mul_assoc]
  have bd (y : E) : |X y| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y 0
  gcongr <;> apply bd

lemma tilted (z : E) (k : ℝ) : 1/4 ≤ error valley tilt k z := by
  let e : E := !₂[0,1]
  have hn : ‖e‖ = 1 := by simp [e,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  have h := abs_real_inner_le_norm
    (gradient valley z - gradient (fun y => tilt y + k) z) e
  have ha : HasFDerivAt (fun y => tilt y + k) tilt z := tilt.hasFDerivAt.add_const k
  rw [hn,mul_one,inner_sub_left,← (dv z).differentiableAt.hasGradientAt.fderiv_apply,
    ← ha.differentiableAt.hasGradientAt.fderiv_apply,(dv z).fderiv,ha.fderiv] at h
  have h0 : X e = 0 := rfl
  have h1 : Y e = 1 := rfl
  unfold error
  norm_num [tilt,h0,h1,abs_div] at h ⊢
  exact h

/-- Here h denotes the entire base length, so the two base vertices have
height h²/4, and the plane falls by h²/4 over the altitude h². -/
lemma valley_example (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1/2) :
    ∃ p a b : E, flat h a b ∧ diam (vertices p a b) ≤ 2*h ∧
      Fits p a b 2 valley tilt (h^2/4) ∧
      ∀ x ∈ triangle p a b, 1/4 ≤ error valley tilt (h^2/4) x := by
  let p : E := !₂[-h/2,0]
  let a : E := !₂[h,0]
  let b : E := !₂[h/2,h^2]
  have ha : ‖a‖ = h := by simp [a,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_sq hh.le]
  have e : b - (1/2:ℝ) • a = !₂[0,h^2] := by
    ext i
    fin_cases i <;> simp [a,b] ; ring
  have hb : ‖b - (1/2:ℝ) • a‖ = h^2 := by
    rw [e]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two,Real.sqrt_sq (sq_nonneg h)]
  have hb' : ‖b‖ ≤ h := by
    have G := norm_le_norm_sub_add b ((1/2:ℝ) • a)
    rw [hb,norm_smul,ha,Real.norm_of_nonneg (by norm_num)] at G
    nlinarith
  refine ⟨p,a,b,⟨ha,hb,?_⟩,size_bound ha.le hb' p,⟨?_,?_,?_⟩,fun x _ => tilted _ _⟩
  · rw [e]
    simp [a, PiLp.inner_apply,Fin.sum_univ_two]
  · exact fun x _ => ⟨(dv x).differentiableAt,(ddv x).differentiableAt⟩
  · exact fun x _ => valley_bound x
  · intro x hx
    change x 0 * x 0 = -1/4 * x 1 + h^2/4
    rcases hx with rfl | rfl | h'
    · simp [p]; ring
    · simp [p,a]; ring
    · rw [show x = p+b from h']
      simp [p,b]; ring

lemma not_safe : ¬ Safe flat := by
  intro h
  obtain ⟨δ,hδ,H⟩ := h 2 (by norm_num) (1/4) (by norm_num)
  let t := min (δ/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨p,a,b,hf,_,fit,err⟩ := valley_example t ht (min_le_right _ _)
  have hp : p ∈ triangle p a b := subset_convexHull ℝ _ (by simp [vertices])
  exact (not_lt_of_ge (err p hp)) (H t ht ((min_le_left _ _).trans_lt (by linarith))
    p a b hf _ _ _ fit _ hp)

open Filter Topology

/-- Seen from the elevated vertex, the base subtends an angle tending to π. -/
lemma flatten (a b : ℝ → E) (hf : ∀ h > 0, flat h (a h) (b h)) :
    Tendsto (fun h => InnerProductGeometry.angle (a h - b h) (-(b h))) (𝓝[>] 0) (𝓝 π) := by
  let f (h : ℝ) := Real.arccos ((4*h^2 - 1)/(4*h^2 + 1))
  have hc : Continuous f := by unfold f; fun_prop (disch := intros; positivity)
  have he : f 0 = π := by norm_num [f,Real.arccos_neg_one]
  have hl : Tendsto f (𝓝[>] 0) (𝓝 π) := he ▸ hc.continuousWithinAt.tendsto
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  obtain ⟨ha,hb,ho⟩ := hf h hh
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha] at ho
  have hn := norm_sub_sq_real (b h) ((1/2:ℝ) • a h)
  rw [hb,real_inner_smul_right,real_inner_comm (a h),norm_smul,ha,
    Real.norm_of_nonneg (by norm_num)] at hn
  have heq : ‖a h - b h‖ = ‖b h‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,ha]
    linarith
  unfold f InnerProductGeometry.angle
  rw [inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq,heq,norm_neg,← sq]
  have hb' : ‖b h‖^2 = h^4 + h^2/4 := by linarith
  rw [hb',sub_eq_zero.mp ho]
  congr 1
  field_simp
  ring

theorem certificate :
    (∀ p a b M u A c, Fits p a b M u A c → 0 ≤ M → 0 < ‖a‖ → 0 < ‖b‖ →
      0 < Real.sin (InnerProductGeometry.angle a b) → ∀ x ∈ triangle p a b,
      error u A c x ≤ 2*M*diam (vertices p a b) / Real.sin (InnerProductGeometry.angle a b)) ∧
    Safe right ∧ Safe obtuse ∧ ¬ Safe flat ∧ Safe equal ∧
    (∀ a b : ℝ → E, (∀ h > 0, flat h (a h) (b h)) →
      Tendsto (fun h => InnerProductGeometry.angle (a h - b h) (-(b h))) (𝓝[>] 0) (𝓝 π)) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1/2 → ∃ p a b : E, flat h a b ∧ diam (vertices p a b) ≤ 2*h ∧
      Fits p a b 2 valley tilt (h^2/4) ∧ ∀ x ∈ triangle p a b, 1/4 ≤ error valley tilt (h^2/4) x) :=
  ⟨fun _ a b _ _ _ _ fit hM ha hb => slope fit hM ha hb
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm a b).symm,
    right_safe,obtuse_safe,not_safe,equal_safe,flatten,valley_example⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Families
