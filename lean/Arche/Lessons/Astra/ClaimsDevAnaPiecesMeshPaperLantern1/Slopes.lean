import Mathlib

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Slopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the vertex p the legs follow the two perpendicular unit vectors b i. -/
def corners (p : E) (b : OrthonormalBasis (Fin 2) ℝ E) (L : Fin 2 → ℝ) : Set E :=
  insert p (range fun i => p + L i • b i)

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

variable [CompleteSpace E]

/-- The right triangle estimate. Its longest side is the diameter of the
three-element vertex set. The affine interpolant is x ↦ A x + c. -/
theorem certificate (p : E) (b : OrthonormalBasis (Fin 2) ℝ E) (L : Fin 2 → ℝ)
    (hL : ∀ i, 0 < L i) (u : E → ℝ)
    (hu : ∀ x ∈ convexHull ℝ (corners p b L), ContDiffAt ℝ 2 u x)
    (M : ℝ) (hM : ∀ x ∈ convexHull ℝ (corners p b L), ∀ v w : E,
      |fderiv ℝ (fderiv ℝ u) x v w| ≤ M * ‖v‖ * ‖w‖)
    (A : E →L[ℝ] ℝ) (c : ℝ)
    (fit : ∀ x ∈ corners p b L, u x = A x + c) :
    ∀ x ∈ convexHull ℝ (corners p b L),
      ‖gradient u x - gradient (fun y => A y + c) x‖ ≤ Real.sqrt 2 * M * diam (corners p b L) := by
  let s := corners p b L
  let T := convexHull ℝ s
  have sf : s.Finite := (finite_range _).insert _
  have ps : p ∈ s := mem_insert _ _
  have qs (i) : p + L i • b i ∈ s := Or.inr ⟨i,rfl⟩
  have cv : Convex ℝ T := convex_convexHull _ _
  have du (x) (hx : x ∈ T) := (hu x hx).differentiableAt (by norm_num)
  have dd (x) (hx : x ∈ T) : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have pos : 0 ≤ M := by
    have aux := hM p (subset_convexHull ℝ s ps) (b 0) (b 0)
    rw [b.norm_eq_one, mul_one, mul_one] at aux
    exact (abs_nonneg _).trans aux
  have bound (x) (hx : x ∈ T) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ pos
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs]
    exact hM x hx v w
  intro x hx
  let err := gradient u x - gradient (fun y => A y + c) x
  have comp (i : Fin 2) : |⟪err, b i⟫| ≤ M * diam s := by
    obtain ⟨z,hz,hz'⟩ := rolle cv du (hL i) (subset_convexHull ℝ s ps)
      (subset_convexHull ℝ s (qs i)) A c (fit _ ps) (fit _ (qs i))
    have h := cv.norm_image_sub_le_of_norm_fderiv_le dd bound hz hx
    have h1 := (fderiv ℝ u x - fderiv ℝ u z).le_opNorm (b i)
    rw [b.norm_eq_one,mul_one] at h1
    have ha : HasFDerivAt (fun y => A y + c) A x := A.hasFDerivAt.add_const c
    unfold err
    rw [inner_sub_left, ← (du x hx).hasGradientAt.fderiv_apply,
      ← ha.differentiableAt.hasGradientAt.fderiv_apply, ha.fderiv, ← hz', ← Real.norm_eq_abs]
    exact h1.trans (h.trans (mul_le_mul_of_nonneg_left (chord sf hx hz) pos))
  have squares (i : Fin 2) : ⟪err, b i⟫^2 ≤ (M * diam s)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (comp i) 2
  change ‖err‖ ≤ Real.sqrt 2 * M * diam s
  apply le_of_sq_le_sq _ (by positivity)
  rw [← b.sum_sq_inner_left, Fin.sum_univ_two, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [squares 0,squares 1]

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Slopes
