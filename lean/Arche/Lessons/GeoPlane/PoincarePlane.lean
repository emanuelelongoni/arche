import Arche.Lessons.GeoPlane.Reflect
import Arche.Lessons.GeoPlane.FalseRational
import Mathlib.Analysis.Convex.Contractible

/-! Poincaré's theorem for a triangle in the Euclidean plane. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.PoincarePlane
open Set Metric Topology Real Reflect Shared Plans
open FalseRational (inner_pt refl refl_eq)
open scoped RealInnerProductSpace

/-- The vector turned by a right angle. -/
def J (v : E) : E := pt (-v 1) (v 0)
/-- Twice the signed area. -/
def cr (v w : E) : ℝ := v 0 * w 1 - v 1 * w 0

lemma J_inner (v w : E) : ⟪J v, w⟫ = cr v w := by rw [inner_pt]; simp [J, cr]; ring
lemma JJ (v w : E) : ⟪J v, J w⟫ = ⟪v, w⟫ := by rw [inner_pt, inner_pt]; simp [J]; ring

variable (A : Fin 3 → E)

/-- The side `i`, opposite to the corner `i`, as a vector. -/
def edge (i : Fin 3) : E := A (i+2) - A (i+1)
/-- Twice the signed area of the triangle. -/
def area : ℝ := cr (edge A 0) (A 0 - A 1)

lemma area_eq (i : Fin 3) : cr (edge A i) (A i - A (i+1)) = area A := by
  fin_cases i <;> simp [area, edge, cr] <;> ring

/-- The unit normal of the side `i` that points to the corner `i`. -/
def nor (i : Fin 3) : E := (SignType.sign (area A) / ‖edge A i‖ : ℝ) • J (edge A i)

/-- The distance to the line of the side `i`. -/
def ht (i : Fin 3) (x : E) : ℝ := ⟪nor A i, x - A (i+1)⟫

/-- The coordinates of a point in the triangle, not normalised. -/
def wt (i : Fin 3) (x : E) : ℝ := cr (edge A i) (x - A (i+1))

lemma ht_eq (i : Fin 3) (x : E) : ht A i x = SignType.sign (area A) / ‖edge A i‖ * wt A i x := by
  rw [ht, nor, real_inner_smul_left, J_inner, wt]

lemma wt_sum (x : E) : wt A 0 x + wt A 1 x + wt A 2 x = area A := by
  simp [wt, area, edge, cr]; ring

lemma wt_point (x : E) : wt A 0 x • A 0 + wt A 1 x • A 1 + wt A 2 x • A 2 = area A • x :=
  ext2 (by simp [wt, area, edge, cr]; ring) (by simp [wt, area, edge, cr]; ring)

lemma wt_corner (i : Fin 3) : wt A i (A i) = area A ∧ wt A i (A (i+1)) = 0 ∧ wt A i (A (i+2)) = 0 := by
  refine ⟨area_eq A i, ?_, ?_⟩ <;> fin_cases i <;> simp [wt, edge, cr] <;> ring

variable {A}

lemma point_unique (h : area A ≠ 0) {x y : E} (k : ∀ i, wt A i x = wt A i y) : x = y := by
  have a := wt_point A x
  rw [k, k, k, wt_point A y] at a
  exact (smul_right_injective E h a).symm

variable (ind : AffineIndependent ℝ A)
include ind

lemma edge_pos (i : Fin 3) : 0 < ‖edge A i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
  absurd (ind.injective h) (by fin_cases i <;> decide))

lemma area_ne : area A ≠ 0 := by
  intro h
  have w := (affineIndependent_iff_of_fintype ℝ A).mp ind
  let x := A 1 + J (edge A 0)
  have h0 := wt_sum A x
  have h1 := wt_point A x
  rw [h] at h0
  rw [h, zero_smul] at h1
  have s0 : ∑ i, wt A i x = 0 := by rw [Fin.sum_univ_three]; exact h0
  have := w (fun i => wt A i x) s0 (by
    rw [Finset.weightedVSub_eq_linear_combination _ s0, Fin.sum_univ_three]; exact h1) 0
  have e : wt A 0 x = ‖edge A 0‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_pt]; simp [wt, x, cr, J]
  have p := edge_pos ind 0
  rw [e] at this
  exact absurd this (by positivity)

lemma sign_sq : ((SignType.sign (area A) : ℝ))^2 = 1 := by
  rcases lt_or_gt_of_ne (area_ne ind) with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num

lemma sign_area : (SignType.sign (area A) : ℝ) * area A = |area A| := by
  rcases lt_or_gt_of_ne (area_ne ind) with h | h
  · rw [sign_neg h, abs_of_neg h]; norm_num
  · rw [sign_pos h, abs_of_pos h]; norm_num

lemma ht_zero {i : Fin 3} {x : E} : ht A i x = 0 ↔ wt A i x = 0 := by
  have h : (SignType.sign (area A) / ‖edge A i‖ : ℝ) ≠ 0 :=
    div_ne_zero (fun k => by have := sign_sq ind; rw [k] at this; norm_num at this) (edge_pos ind i).ne'
  rw [ht_eq, mul_eq_zero, or_iff_right h]

/-- The normalised coordinates. -/
lemma ht_wt (i : Fin 3) (x : E) : ‖edge A i‖ * ht A i x / |area A| = wt A i x / area A := by
  have a := area_ne ind
  have b := edge_pos ind i
  have c := abs_pos.mpr a
  rw [div_eq_div_iff c.ne' a, ht_eq, ← sign_area ind]; field_simp

lemma nor_one (i : Fin 3) : ⟪nor A i, nor A i⟫ = 1 := by
  have b := edge_pos ind i
  rw [nor, real_inner_smul_left, real_inner_smul_right, JJ, real_inner_self_eq_norm_sq]
  have := sign_sq ind
  field_simp; exact this

/-- The product of two normals is minus the cosine of the angle between the sides. -/
lemma nor_next (i : Fin 3) :
    ⟪nor A i, nor A (i+1)⟫ = -cos (EuclideanGeometry.angle (A (i+2+1)) (A (i+2)) (A (i+2+2))) := by
  have a := edge_pos ind i
  have b := edge_pos ind (i+1)
  have s := sign_sq ind
  have e1 : A (i+2+1) - A (i+2) = edge A (i+1) := by fin_cases i <;> simp [edge]
  have e2 : A (i+2+2) - A (i+2) = -edge A i := by fin_cases i <;> simp [edge]
  rw [nor, nor, real_inner_smul_left, real_inner_smul_right, JJ, EuclideanGeometry.angle, vsub_eq_sub,
    vsub_eq_sub, e1, e2, InnerProductGeometry.angle_neg_right, cos_pi_sub, neg_neg,
    InnerProductGeometry.cos_angle, real_inner_comm (edge A i)]
  field_simp
  rw [s, one_mul]

/-- The reflection in the line of the side `i`. -/
lemma refl_ht (i : Fin 3) (x : E) : refl (A (i+1)) (A (i+2)) x = x - (2 * ht A i x) • nor A i := by
  have b := edge_pos ind i
  let y := x - ht A i x • nor A i
  have hy : wt A i y = 0 := by
    rw [← ht_zero ind, ht]
    have : y - A (i+1) = (x - A (i+1)) - ht A i x • nor A i := by simp only [y]; abel
    rw [this, inner_sub_right, real_inner_smul_right, nor_one ind]; simp [ht]
  have line : y ∈ affineSpan ℝ {A (i+1), A (i+2)} := by
    convert AffineMap.lineMap_mem_affineSpan_pair (⟪y - A (i+1), edge A i⟫/‖edge A i‖^2) (A (i+1)) (A (i+2)) using 1
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← sub_eq_iff_eq_add]
    have k : ‖edge A i‖^2 = edge A i 0 * edge A i 0 + edge A i 1 * edge A i 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_pt]
    have k0 : edge A i 0 * edge A i 0 + edge A i 1 * edge A i 1 ≠ 0 := by rw [← k]; positivity
    change _ = _ • edge A i
    rw [k, inner_pt]
    simp only [wt, cr] at hy
    refine ext2 ?_ ?_
    · rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff k0]
      linear_combination -(edge A i 1) * hy
    · rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff k0]
      linear_combination (edge A i 0) * hy
  have perp : ⟪A (i+1) - A (i+2), ht A i x • nor A i⟫ = 0 := by
    have : A (i+1) - A (i+2) = -edge A i := by rw [edge]; abel
    rw [this, inner_neg_left, real_inner_smul_right, nor, real_inner_smul_right, real_inner_comm, J_inner]
    simp [cr]; right; right; ring
  have := refl_eq line perp
  rw [show ht A i x • nor A i + y = x by simp only [y]; abel] at this
  rw [this]; simp only [y]; module

lemma ht_reflect (i j : Fin 3) (x : E) :
    ht A j (refl (A (i+1)) (A (i+2)) x) = ht A j x - 2 * ⟪nor A i, nor A j⟫ * ht A i x := by
  rw [refl_ht ind]
  unfold ht
  rw [sub_right_comm, inner_sub_right, real_inner_smul_right, real_inner_comm (nor A i)]
  ring

lemma mem_hull {x : E} : (∀ i, 0 ≤ ht A i x) ↔ x ∈ convexHull ℝ (range A) := by
  have a := area_ne ind
  have c := abs_pos.mpr a
  constructor
  · intro h
    have co : ∀ i, 0 ≤ wt A i x / area A := fun i => by
      rw [← ht_wt ind]; exact div_nonneg (mul_nonneg (norm_nonneg _) (h i)) c.le
    have s1 : ∑ i, wt A i x / area A = 1 := by
      rw [← Finset.sum_div, Fin.sum_univ_three, wt_sum, div_self a]
    have := (convex_convexHull ℝ (range A)).sum_mem (t := Finset.univ) (fun i _ => co i) s1
      (z := A) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    convert this using 1
    refine smul_right_injective E a ?_
    simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ a]
    rw [Fin.sum_univ_three, wt_point]
  · intro h i
    have : convexHull ℝ (range A) ⊆ {x | 0 ≤ ht A i x} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨k, rfl⟩
        have pos : 0 ≤ ht A i (A i) := by
          have := ht_wt ind i (A i)
          rw [(wt_corner A i).1, div_self a, div_eq_one_iff_eq c.ne'] at this
          exact (pos_of_mul_pos_right (this ▸ c) (norm_nonneg _)).le
        have cs : ∀ i k : Fin 3, k = i ∨ k = i+1 ∨ k = i+2 := by decide
        rcases cs i k with rfl | rfl | rfl
        · exact pos
        · exact ((ht_zero ind).mpr (wt_corner A i).2.1).ge
        · exact ((ht_zero ind).mpr (wt_corner A i).2.2).ge
      · intro x hx y hy p q hp hq hpq
        change 0 ≤ ht A i _
        have : p • x + q • y - A (i+1) = p • (x - A (i+1)) + q • (y - A (i+1)) := by
          have : A (i+1) = (p+q) • A (i+1) := by rw [hpq, one_smul]
          nth_rw 1 [this]; module
        rw [ht, this, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonneg (mul_nonneg hp hx) (mul_nonneg hq hy)
    exact this h

/-- The triangle with the reflections in the lines of its sides. -/
def data (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k)
    (ang : ∀ k, EuclideanGeometry.angle (A (k+1)) (A k) (A (k+2)) = π / N k) : Data E (cox N hN) where
  φ := ht A
  s i := (refl (A (i+1)) (A (i+2))).toIsometryEquiv
  cont i := by unfold ht; fun_prop
  two i j h := by rw [cox_apply h]; exact hN _
  neg i x := by
    change ht A i (refl _ _ x) = _
    rw [ht_reflect ind, nor_one ind]; ring
  mix i j h x := by
    change ht A j (refl _ _ x) = _
    rw [ht_reflect ind, cox_apply h]
    have next : ∀ i, ⟪nor A i, nor A (i+1)⟫ = -cos (π / N (i+2)) := fun i => by rw [nor_next ind, ang]
    have cs : ∀ i j : Fin 3, i ≠ j → (j = i+1 ∧ third i j = i+2) ∨ (i = j+1 ∧ third i j = j+2) := by decide
    rcases cs i j h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [e, next]; ring
    · rw [e, real_inner_comm, next]; ring
  fix i x h := by
    change refl _ _ x = x
    rw [refl_ht ind, h]; simp
  invol i x := EuclideanGeometry.reflection_reflection _ x
  sep i j h := by
    have cs : ∀ i j : Fin 3, i ≠ j → (third i j = i+1 ∨ third i j = i+2) ∧ (third i j = j+1 ∨ third i j = j+2) ∧
      ∀ l, l = i ∨ l = j ∨ l = third i j := by decide
    obtain ⟨a, b, c⟩ := cs i j h
    have zero : ∀ i k : Fin 3, k = i+1 ∨ k = i+2 → ht A i (A k) = 0 := by
      rintro i k (rfl | rfl)
      · exact (ht_zero ind).mpr (wt_corner A i).2.1
      · exact (ht_zero ind).mpr (wt_corner A i).2.2
    refine ⟨A (third i j), zero i _ a, zero j _ b, fun x y hi hj _ => ?_⟩
    have ne := area_ne ind
    have w : ∀ l, ht A l x = ht A l y → wt A l x = wt A l y := fun l e => by
      have := ht_wt ind l x
      rw [e, ht_wt ind l y] at this
      exact (div_left_inj₀ ne).mp this.symm
    have wi := w i hi
    have wj := w j hj
    have sm : ∀ x, wt A i x + wt A j x + wt A (third i j) x = area A := fun x => by
      rw [← wt_sum A x]
      have cs : ∀ i j : Fin 3, i ≠ j → (i = 0 ∧ j = 1 ∧ third i j = 2) ∨ (i = 1 ∧ j = 0 ∧ third i j = 2) ∨
        (i = 0 ∧ j = 2 ∧ third i j = 1) ∨ (i = 2 ∧ j = 0 ∧ third i j = 1) ∨
        (i = 1 ∧ j = 2 ∧ third i j = 0) ∨ (i = 2 ∧ j = 1 ∧ third i j = 0) := by decide
      rcases cs i j h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        rw [c, a, b] <;> ring
    refine point_unique ne fun l => ?_
    rcases c l with rfl | rfl | rfl
    · exact wi
    · exact wj
    · linarith [sm x, sm y]
  compact := by
    have : {x | ∀ i, 0 ≤ ht A i x} = convexHull ℝ (range A) := by ext x; exact mem_hull ind
    rw [this]; exact (finite_range A).isCompact_convexHull ℝ
  path := by
    have : {x | ∀ i, 0 ≤ ht A i x} = convexHull ℝ (range A) := by ext x; exact mem_hull ind
    rw [this]; exact (convex_convexHull ℝ _).isPathConnected ⟨A 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  side i := ⟨A (i+1), (mem_hull ind).mpr (subset_convexHull ℝ _ ⟨_, rfl⟩),
    (ht_zero ind).mpr (wt_corner A i).2.1⟩
  inner := by
    refine ⟨(1/3 : ℝ) • (A 0 + A 1 + A 2), fun i => ?_⟩
    have ne := area_ne ind
    have e : wt A i ((1/3 : ℝ) • (A 0 + A 1 + A 2)) = area A / 3 := by
      fin_cases i <;> simp [wt, area, edge, cr] <;> ring
    have := ht_wt ind i ((1/3 : ℝ) • (A 0 + A 1 + A 2))
    rw [e, div_div_cancel_left₀ ne] at this
    have p : 0 < ‖edge A i‖ * ht A i ((1/3 : ℝ) • (A 0 + A 1 + A 2)) := by
      rw [div_eq_iff (abs_pos.mpr ne).ne'] at this
      rw [this]; have := abs_pos.mpr ne; positivity
    exact pos_of_mul_pos_right p (norm_nonneg _)
  corner x := by
    by_contra! h
    have z := fun i => (ht_zero ind).mp (h i)
    have := wt_sum A x
    rw [z, z, z] at this
    exact area_ne ind (by linarith)

/-- Poincaré's theorem in the Euclidean plane. The corners are `A 0`, `A 1`, `A 2`, the triangle
is their convex hull, the side `i` lies opposite to `A i`, and the angle at `A k` is `π / N k`. -/
theorem poincare (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k)
    (ang : ∀ k, EuclideanGeometry.angle (A (k+1)) (A k) (A (k+2)) = π / N k) :
    Tiles (convexHull ℝ (range A)) (fun i => (refl (A (i+1)) (A (i+2))).toIsometryEquiv)
      (fun i => affineSpan ℝ {A (i+1), A (i+2)}) (cox N hN) := by
  have T := (data ind N hN ang).tiles fun i x hx ε hε => by
    refine ⟨x - (ε/2) • nor A i, ?_, ?_⟩
    · have n : ‖nor A i‖ = 1 := by
        have := nor_one ind i
        rw [real_inner_self_eq_norm_sq] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, n, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    · change ht A i _ < 0
      change ht A i x = 0 at hx
      rw [ht, sub_right_comm, inner_sub_right, real_inner_smul_right, nor_one ind]
      change ht A i x - _ < 0
      rw [hx]; linarith
  have e1 : (data ind N hN ang).tri = convexHull ℝ (range A) := by ext x; exact mem_hull ind
  have e2 : (fun i => {x | (data ind N hN ang).φ i x = 0}) =
      fun i => ((affineSpan ℝ {A (i+1), A (i+2)} : AffineSubspace ℝ E) : Set E) := by
    funext i; ext x
    -- the fixed points of the reflection are the points of the line
    change ht A i x = 0 ↔ x ∈ affineSpan ℝ {A (i+1), A (i+2)}
    rw [← EuclideanGeometry.reflection_eq_self_iff]
    change _ ↔ refl _ _ x = x
    rw [refl_ht ind, sub_eq_self, smul_eq_zero]
    have : nor A i ≠ 0 := fun h => by have := nor_one ind i; rw [h, inner_zero_left] at this; norm_num at this
    simp [this]
  rw [e1, e2] at T
  exact T

end Arche.Lessons.GeoPlane.PoincarePlane
