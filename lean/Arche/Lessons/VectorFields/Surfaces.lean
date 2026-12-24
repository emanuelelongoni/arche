import Arche.Lessons.VectorFields.TriangleCorner

/-! Closed surfaces made of triangles and their tangent fields (`top.intersections.triangles`). -/

open Set Complex
open scoped Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.Surfaces
open Rotation SelfIntersection TriangleCorner

/-- Finitely many triangles in the plane, indexed by `ι`, whose sides are glued in pairs.
The corners of a triangle are numbered counterclockwise; each triangle with inner points has such
a numbering. The side `(i, k)` leads from the corner `k` to the corner `k + 1` of the triangle `i`.
The two sides of a pair may belong to the same triangle, and nothing is assumed about the
orientation. The equal length of paired sides follows from the isometries. -/
structure Surface (ι : Type*) where
  /-- The corners of the triangles. -/
  corner : ι → Fin 3 → ℂ
  ccw : ∀ i, 0 < cross (corner i 1 - corner i 0) (corner i 2 - corner i 0)
  /-- The other side of the pair. -/
  pair : ι × Fin 3 → ι × Fin 3
  pair_pair : ∀ s, pair (pair s) = s
  pair_ne : ∀ s, pair s ≠ s
  /-- The isometry from a side to the other side of its pair. -/
  glue : ι × Fin 3 → ℂ → ℂ
  glue_mem : ∀ s, ∀ x ∈ segment ℝ (corner s.1 s.2) (corner s.1 (s.2 + 1)),
    glue s x ∈ segment ℝ (corner (pair s).1 (pair s).2) (corner (pair s).1 ((pair s).2 + 1))
  glue_dist : ∀ s, ∀ x ∈ segment ℝ (corner s.1 s.2) (corner s.1 (s.2 + 1)),
    ∀ y ∈ segment ℝ (corner s.1 s.2) (corner s.1 (s.2 + 1)), dist (glue s x) (glue s y) = dist x y
  glue_glue : ∀ s, ∀ x ∈ segment ℝ (corner s.1 s.2) (corner s.1 (s.2 + 1)),
    glue (pair s) (glue s x) = x

namespace Surface
variable {ι : Type*} (M : Surface ι)

/-- The first and the last point of a side. -/
def fst (s : ι × Fin 3) : ℂ := M.corner s.1 s.2
def lst (s : ι × Fin 3) : ℂ := M.corner s.1 (s.2 + 1)

def side (s : ι × Fin 3) : Set ℂ := segment ℝ (M.fst s) (M.lst s)

/-- The closed triangle. -/
def tri (i : ι) : Set ℂ := convexHull ℝ (range (M.corner i))

/-- The corner `a` of a triangle is glued to the corner `b` along some side that contains `a`. -/
def Glued (a b : ι × Fin 3) : Prop :=
  ∃ s, s.1 = a.1 ∧ (M.pair s).1 = b.1 ∧ M.fst a ∈ M.side s ∧ M.glue s (M.fst a) = M.fst b

/-- A corner of the surface: a class of corners of triangles that are glued together, also in
several steps. -/
def Corner : Type _ := Quotient (Relation.EqvGen.setoid M.Glued)

/-- The corner of the surface to which a corner of a triangle belongs. -/
def cls (a : ι × Fin 3) : M.Corner := Quotient.mk (Relation.EqvGen.setoid M.Glued) a

/-- The isometry `φ` of the plane extends the given isometry of the side `s`, and it puts the
triangle of `s` on the other side of the line through the paired side than the triangle there. -/
def Places (s : ι × Fin 3) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) : Prop :=
  (∀ x ∈ M.side s, φ x = M.glue s x) ∧
  (∀ x ∈ M.tri s.1, cross (M.lst (M.pair s) - M.fst (M.pair s)) (φ x - M.fst (M.pair s)) ≤ 0) ∧
  ∀ y ∈ M.tri (M.pair s).1, 0 ≤ cross (M.lst (M.pair s) - M.fst (M.pair s)) (y - M.fst (M.pair s))

/-- A tangent field without zeros outside the corners. -/
structure Field where
  /-- The field on each triangle. -/
  v : ι → ℂ → ℂ
  cont : ∀ i, ContinuousOn (v i) (M.tri i \ range (M.corner i))
  ne : ∀ i, ∀ x ∈ M.tri i \ range (M.corner i), v i x ≠ 0
  compat : ∀ s φ, M.Places s φ → ∀ x ∈ M.side s, x ∉ range (M.corner s.1) →
    v (M.pair s).1 (φ x) = φ.linearIsometryEquiv (v s.1 x)

/-- Twice the area of a triangle. -/
def area (i : ι) : ℝ := cross (M.corner i 1 - M.corner i 0) (M.corner i 2 - M.corner i 0)

/-- The radius `r` is less than half of each height: the height on a side is twice the area divided
by the length of the side. -/
def Small (r : ℝ) : Prop := 0 < r ∧ ∀ s : ι × Fin 3, r < M.area s.1 / ‖M.lst s - M.fst s‖ / 2

/-- The rotation `ρ_r(T,p)` of the field compared with the direction of the radius, along the arc of
radius `r` around the corner `a` in its triangle, counterclockwise. -/
def rho (f : M.Field) (r : ℝ) (a : ι × Fin 3) : ℝ :=
  rot (fun t => f.v a.1 (arc (M.fst a) (M.lst a) r t) * conj (arc (M.fst a) (M.lst a) r t - M.fst a))
    0 (angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2)))

open Classical in
/-- The index of the field at a corner `P` of the surface. -/
def ind [Fintype ι] (f : M.Field) (r : ℝ) (P : M.Corner) : ℝ :=
  1 + ∑ a : ι × Fin 3 with M.cls a = P, M.rho f r a

open Classical in
/-- The number of the pairs of sides. -/
def edges [Fintype ι] : ℕ := (Finset.univ.image fun s : ι × Fin 3 => s(s, M.pair s)).card

/-! ### The triangles -/

lemma area_at (i : ι) (k : Fin 3) :
    cross (M.corner i (k + 1) - M.corner i k) (M.corner i (k + 2) - M.corner i k) = M.area i := by
  fin_cases k <;> simp [area, cross] <;> ring

lemma area_pos (i : ι) (k : Fin 3) :
    0 < cross (M.corner i (k + 1) - M.corner i k) (M.corner i (k + 2) - M.corner i k) := by
  rw [area_at]; exact M.ccw i

lemma range_at (i : ι) (k : Fin 3) :
    range (M.corner i) = {M.corner i k, M.corner i (k + 1), M.corner i (k + 2)} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ, eq_comm (a := x)]
  fin_cases k <;> simp <;> tauto

lemma tri_at (i : ι) (k : Fin 3) :
    M.tri i = convexHull ℝ {M.corner i k, M.corner i (k + 1), M.corner i (k + 2)} := by
  rw [tri, range_at M i k]

lemma side_ne (s : ι × Fin 3) : M.lst s - M.fst s ≠ 0 := (sides_ne (M.area_pos s.1 s.2)).1

lemma mem_side {s : ι × Fin 3} {x : ℂ} :
    x ∈ M.side s ↔ ∃ t ∈ Icc (0:ℝ) 1, x = M.fst s + t * (M.lst s - M.fst s) := by
  rw [side, segment_eq_image']
  simp only [mem_image, real_smul, eq_comm (a := x)]

lemma side_tri (s : ι × Fin 3) : M.side s ⊆ M.tri s.1 :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨_, rfl⟩)
    (subset_convexHull ℝ _ ⟨_, rfl⟩)

/-! ### The isometries of the sides -/

/-- An isometry of paired sides sends end points to end points, so it has one of two forms. -/
lemma glue_form (s : ι × Fin 3) :
    ‖M.lst s - M.fst s‖ = ‖M.lst (M.pair s) - M.fst (M.pair s)‖ ∧
    ((∀ t ∈ Icc (0:ℝ) 1, M.glue s (M.fst s + t * (M.lst s - M.fst s)) =
        M.lst (M.pair s) + t * (M.fst (M.pair s) - M.lst (M.pair s))) ∨
      ∀ t ∈ Icc (0:ℝ) 1, M.glue s (M.fst s + t * (M.lst s - M.fst s)) =
        M.fst (M.pair s) + t * (M.lst (M.pair s) - M.fst (M.pair s))) := by
  -- a paired side is not longer
  have le (s : ι × Fin 3) :
      ‖M.lst s - M.fst s‖ ≤ ‖M.lst (M.pair s) - M.fst (M.pair s)‖ := by
    have h1 := M.glue_mem s _ (left_mem_segment ℝ _ _)
    have h2 := M.glue_mem s _ (right_mem_segment ℝ _ _)
    have d := M.glue_dist s _ (right_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
    obtain ⟨a, ha, ea⟩ := M.mem_side.mp h1
    obtain ⟨b, hb, eb⟩ := M.mem_side.mp h2
    rw [ea, eb, dist_eq_norm, dist_eq_norm] at d
    change _ = ‖M.lst s - M.fst s‖ at d
    rw [← d, show M.fst (M.pair s) + b * (M.lst (M.pair s) - M.fst (M.pair s)) -
      (M.fst (M.pair s) + a * (M.lst (M.pair s) - M.fst (M.pair s))) =
      ((b - a : ℝ) : ℂ) * (M.lst (M.pair s) - M.fst (M.pair s)) by push_cast; ring, norm_mul,
      norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩)
  have eq : ‖M.lst s - M.fst s‖ = ‖M.lst (M.pair s) - M.fst (M.pair s)‖ :=
    le_antisymm (le s) (by have := le (M.pair s); rwa [M.pair_pair] at this)
  refine ⟨eq, ?_⟩
  set l := ‖M.lst (M.pair s) - M.fst (M.pair s)‖ with hl
  have l0 : 0 < l := norm_pos_iff.mpr (M.side_ne _)
  -- the coordinate of the image
  have co (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ a ∈ Icc (0:ℝ) 1,
      M.glue s (M.fst s + t * (M.lst s - M.fst s)) =
        M.fst (M.pair s) + a * (M.lst (M.pair s) - M.fst (M.pair s)) :=
    M.mem_side.mp (M.glue_mem s _ (M.mem_side.mpr ⟨t, ht, rfl⟩))
  choose! a ha ea using co
  have da (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |a t - a u| = |t - u| := by
    have d := M.glue_dist s _ (M.mem_side.mpr ⟨t, ht, rfl⟩) _ (M.mem_side.mpr ⟨u, hu, rfl⟩)
    rw [ea t ht, ea u hu, dist_eq_norm, dist_eq_norm] at d
    rw [show M.fst (M.pair s) + a t * (M.lst (M.pair s) - M.fst (M.pair s)) -
      (M.fst (M.pair s) + a u * (M.lst (M.pair s) - M.fst (M.pair s))) =
      ((a t - a u : ℝ) : ℂ) * (M.lst (M.pair s) - M.fst (M.pair s)) by push_cast; ring,
      show M.fst s + t * (M.lst s - M.fst s) - (M.fst s + u * (M.lst s - M.fst s)) =
      ((t - u : ℝ) : ℂ) * (M.lst s - M.fst s) by push_cast; ring, norm_mul, norm_mul, norm_real,
      norm_real, eq, ← hl] at d
    exact mul_right_cancel₀ l0.ne' d
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := ha 0 z
  have h1 := ha 1 o
  have h01 := da 1 o 0 z
  norm_num at h01
  rcases abs_cases (a 1 - a 0) with c | c
  · right
    have a0 : a 0 = 0 := by linarith [h0.1, h1.2]
    intro t ht
    have := da t ht 0 z
    rw [a0, sub_zero, sub_zero, abs_of_nonneg (ha t ht).1, abs_of_nonneg ht.1] at this
    rw [ea t ht, this]
  · left
    have a0 : a 0 = 1 := by linarith [h0.2, h1.1]
    intro t ht
    have := da t ht 0 z
    rw [a0, sub_zero, abs_of_nonneg ht.1, abs_of_nonpos (by linarith [(ha t ht).2])] at this
    rw [ea t ht, show a t = 1 - t by linarith]; push_cast; ring

/-- The gluing of `s` reverses the direction of the side: the first point goes to the last one. -/
def Flip (s : ι × Fin 3) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, M.glue s (M.fst s + t * (M.lst s - M.fst s)) =
    M.lst (M.pair s) + t * (M.fst (M.pair s) - M.lst (M.pair s))

lemma no_flip {s : ι × Fin 3} (h : ¬ M.Flip s) :
    ∀ t ∈ Icc (0:ℝ) 1, M.glue s (M.fst s + t * (M.lst s - M.fst s)) =
      M.fst (M.pair s) + t * (M.lst (M.pair s) - M.fst (M.pair s)) :=
  (M.glue_form s).2.resolve_left h

lemma flip_pair (s : ι × Fin 3) : M.Flip (M.pair s) ↔ M.Flip s := by
  have key (s : ι × Fin 3) (h : M.Flip (M.pair s)) : M.Flip s := by
    by_contra n
    have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have e1 := M.no_flip n 0 z
    have e2 := h 0 z
    have e3 := M.glue_glue s _ (left_mem_segment ℝ _ _)
    simp only [ofReal_zero, zero_mul, add_zero] at e1 e2
    change M.glue (M.pair s) (M.glue s (M.fst s)) = M.fst s at e3
    rw [e1, e2, M.pair_pair] at e3
    exact M.side_ne s (sub_eq_zero.mpr e3)
  exact ⟨key s, fun h => key (M.pair s) (by rwa [M.pair_pair])⟩

/-- The two kinds of isometries of the plane that fix `0`. -/
lemma linear_cases (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ((∀ z, L z = w * z) ∨ ∀ z, L z = w * conj z) := by
  obtain ⟨a, h | h⟩ := linear_isometry_complex L
  · exact ⟨a, a.norm_coe, .inl fun z => by rw [h, rotation_apply]⟩
  · exact ⟨a, a.norm_coe, .inr fun z => by
      rw [h, LinearIsometryEquiv.trans_apply, rotation_apply, conjLIE_apply]⟩

lemma affine_form (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) (p x : ℂ) : φ x = φ p + φ.linearIsometryEquiv (x - p) := by
  have := φ.map_vadd p (x - p)
  rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at this
  rw [this, add_comm]

lemma cross_rot {w : ℂ} (hw : ‖w‖ = 1) (u v : ℂ) : cross (w * u) (w * v) = cross u v := by
  have : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]; norm_num
  simp only [cross, mul_re, mul_im]
  linear_combination (u.re * v.im - u.im * v.re) * this

lemma cross_refl {w : ℂ} (hw : ‖w‖ = 1) (u v : ℂ) :
    cross (w * conj u) (w * conj v) = -cross u v := by
  rw [cross_rot hw]; simp [cross]; ring

/-- *The isometry `φ`, step 1 of the proof.* If the gluing reverses the direction of the side, the
linear part is a multiplication by `w` with `|w| = 1`; otherwise it is `z ↦ w z̄`. In both cases
`w` is determined by the sides. -/
lemma placed {s : ι × Fin 3} {φ : ℂ ≃ᵃⁱ[ℝ] ℂ} (h : M.Places s φ) : ∃ w : ℂ, ‖w‖ = 1 ∧
    (M.Flip s → (∀ z, φ.linearIsometryEquiv z = w * z) ∧
      w * (M.lst s - M.fst s) = M.fst (M.pair s) - M.lst (M.pair s)) ∧
    (¬ M.Flip s → (∀ z, φ.linearIsometryEquiv z = w * conj z) ∧
      w * conj (M.lst s - M.fst s) = M.lst (M.pair s) - M.fst (M.pair s)) := by
  obtain ⟨w, hw, L⟩ := linear_cases φ.linearIsometryEquiv
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have f0 := h.1 _ (left_mem_segment ℝ _ _)
  have f1 := h.1 _ (right_mem_segment ℝ _ _)
  have third := h.2.1 (M.corner s.1 (s.2 + 2)) (subset_convexHull ℝ _ ⟨_, rfl⟩)
  rw [affine_form φ (M.fst s)] at third f1
  have pos : 0 < cross (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s) := M.area_pos s.1 s.2
  have neg (u v : ℂ) : cross (-u) v = -cross u v := by simp [cross]; ring
  refine ⟨w, hw, fun fl => ?_, fun fl => ?_⟩
  · have g0 := fl 0 z
    have g1 := fl 1 o
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at g0 g1
    rw [f0, g0] at third f1
    rw [g1] at f1
    have e : φ.linearIsometryEquiv (M.lst s - M.fst s) = M.fst (M.pair s) - M.lst (M.pair s) := by
      rw [← f1]; ring
    rcases L with L | L
    · exact ⟨L, by rw [← L, e]⟩
    · exfalso
      rw [L] at e
      have split : M.lst (M.pair s) + φ.linearIsometryEquiv (M.corner s.1 (s.2 + 2) - M.fst s) -
        M.fst (M.pair s) = φ.linearIsometryEquiv (M.corner s.1 (s.2 + 2) - M.fst s) -
          w * conj (M.lst s - M.fst s) := by rw [e]; ring
      have c := cross_refl hw (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s)
      rw [split, L, show M.lst (M.pair s) - M.fst (M.pair s) = -(w * conj (M.lst s - M.fst s)) by
        rw [e]; ring, neg] at third
      have : cross (w * conj (M.lst s - M.fst s)) (w * conj (M.corner s.1 (s.2 + 2) - M.fst s) -
        w * conj (M.lst s - M.fst s)) = cross (w * conj (M.lst s - M.fst s))
          (w * conj (M.corner s.1 (s.2 + 2) - M.fst s)) := by
        simp only [cross, sub_re, sub_im]; ring
      linarith
  · have g0 := M.no_flip fl 0 z
    have g1 := M.no_flip fl 1 o
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at g0 g1
    rw [f0, g0] at third f1
    rw [g1] at f1
    have e : φ.linearIsometryEquiv (M.lst s - M.fst s) = M.lst (M.pair s) - M.fst (M.pair s) := by
      rw [← f1]; ring
    rcases L with L | L
    · exfalso
      rw [L] at e
      have c := cross_rot hw (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s)
      rw [add_sub_cancel_left, L, ← e] at third
      linarith
    · exact ⟨L, by rw [← L, e]⟩

/-- The plane isometry with a given linear part and a given value. -/
def motion (L : ℂ ≃ₗᵢ[ℝ] ℂ) (p b : ℂ) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℂ (b - L p))

lemma motion_apply (L : ℂ ≃ₗᵢ[ℝ] ℂ) (p b x : ℂ) : motion L p b x = b + L (x - p) := by
  change (b - L p) + L x = _
  rw [map_sub]; ring

/-- There is exactly one isometry of the plane that puts the triangle next to the paired one. -/
theorem places_unique (s : ι × Fin 3) : ∃! φ, M.Places s φ := by
  have l0 := M.side_ne s
  have n0 : ‖M.lst s - M.fst s‖ ≠ 0 := norm_ne_zero_iff.mpr l0
  have eq := (M.glue_form s).1
  -- the paired triangle lies on the left of its side
  have left : ∀ y ∈ M.tri (M.pair s).1,
      0 ≤ cross (M.lst (M.pair s) - M.fst (M.pair s)) (y - M.fst (M.pair s)) := by
    intro y hy
    rw [M.tri_at _ (M.pair s).2] at hy
    obtain ⟨a, b, _, hb, _, rfl⟩ := mem_hull.mp hy
    have := mul_nonneg hb (M.area_pos (M.pair s).1 (M.pair s).2).le
    refine this.trans (le_of_eq ?_)
    simp only [fst, lst, cross, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  have ex : ∃ φ, M.Places s φ := by
    by_cases fl : M.Flip s
    · let w := (M.fst (M.pair s) - M.lst (M.pair s)) / (M.lst s - M.fst s)
      have hw : ‖w‖ = 1 := by
        rw [norm_div, norm_sub_rev (M.fst _), ← eq, div_self n0]
      have ew : w * (M.lst s - M.fst s) = M.fst (M.pair s) - M.lst (M.pair s) :=
        div_mul_cancel₀ _ l0
      let L := rotation ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
      have hL (z : ℂ) : L z = w * z := rotation_apply _ _
      refine ⟨motion L (M.fst s) (M.lst (M.pair s)), fun x hx => ?_, fun x hx => ?_, left⟩
      · obtain ⟨t, ht, rfl⟩ := M.mem_side.mp hx
        rw [motion_apply, hL, fl t ht, ← ew]; ring
      · rw [M.tri_at _ s.2] at hx
        obtain ⟨a, b, _, hb, _, rfl⟩ := mem_hull.mp hx
        have c := cross_rot hw (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s)
        have := mul_nonneg hb (M.area_pos s.1 s.2).le
        change 0 ≤ b * cross (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s) at this
        rw [motion_apply, hL, show M.lst (M.pair s) - M.fst (M.pair s) =
          -(w * (M.lst s - M.fst s)) by rw [ew]; ring]
        have e : M.lst (M.pair s) + w * (M.corner s.1 s.2 + a * (M.corner s.1 (s.2 + 1) -
          M.corner s.1 s.2) + b * (M.corner s.1 (s.2 + 2) - M.corner s.1 s.2) - M.fst s) -
          M.fst (M.pair s) = (a - 1) * (w * (M.lst s - M.fst s)) +
            b * (w * (M.corner s.1 (s.2 + 2) - M.fst s)) := by
          rw [show M.lst (M.pair s) = M.fst (M.pair s) - w * (M.lst s - M.fst s) by rw [ew]; ring]
          simp only [fst, lst]; ring
        rw [e]
        have : cross (-(w * (M.lst s - M.fst s))) ((a - 1) * (w * (M.lst s - M.fst s)) +
          b * (w * (M.corner s.1 (s.2 + 2) - M.fst s))) = -(b * cross (w * (M.lst s - M.fst s))
            (w * (M.corner s.1 (s.2 + 2) - M.fst s))) := by
          generalize w * (M.lst s - M.fst s) = u
          generalize w * (M.corner s.1 (s.2 + 2) - M.fst s) = u'
          simp [cross]; ring
        rw [this, c]; linarith
    · let w := (M.lst (M.pair s) - M.fst (M.pair s)) / conj (M.lst s - M.fst s)
      have c0 : conj (M.lst s - M.fst s) ≠ 0 := (map_ne_zero _).mpr l0
      have hw : ‖w‖ = 1 := by rw [norm_div, Complex.norm_conj, ← eq, div_self n0]
      have ew : w * conj (M.lst s - M.fst s) = M.lst (M.pair s) - M.fst (M.pair s) :=
        div_mul_cancel₀ _ c0
      let L := conjLIE.trans (rotation ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩)
      have hL (z : ℂ) : L z = w * conj z := rotation_apply _ (conjLIE z)
      refine ⟨motion L (M.fst s) (M.fst (M.pair s)), fun x hx => ?_, fun x hx => ?_, left⟩
      · obtain ⟨t, ht, rfl⟩ := M.mem_side.mp hx
        rw [motion_apply, hL, M.no_flip fl t ht, ← ew, add_sub_cancel_left, map_mul, conj_ofReal]
        ring
      · rw [M.tri_at _ s.2] at hx
        obtain ⟨a, b, _, hb, _, rfl⟩ := mem_hull.mp hx
        have := mul_nonneg hb (M.area_pos s.1 s.2).le
        change 0 ≤ b * cross (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s) at this
        rw [motion_apply, hL, ← ew, add_sub_cancel_left, cross_refl hw]
        have e : cross (M.lst s - M.fst s) (M.corner s.1 s.2 + a * (M.corner s.1 (s.2 + 1) -
          M.corner s.1 s.2) + b * (M.corner s.1 (s.2 + 2) - M.corner s.1 s.2) - M.fst s) =
          b * cross (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s) := by
          simp only [fst, lst, cross, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
            ofReal_im]
          ring
        rw [e]; linarith
  obtain ⟨φ, h⟩ := ex
  refine ⟨φ, h, fun ψ k => ?_⟩
  obtain ⟨w, _, a, a'⟩ := M.placed h
  obtain ⟨w', _, b, b'⟩ := M.placed k
  have start : ψ (M.fst s) = φ (M.fst s) :=
    (k.1 _ (left_mem_segment ℝ _ _)).trans (h.1 _ (left_mem_segment ℝ _ _)).symm
  ext x
  rw [affine_form φ (M.fst s), affine_form ψ (M.fst s), start]
  by_cases fl : M.Flip s
  · rw [(a fl).1, (b fl).1, mul_right_cancel₀ l0 ((a fl).2.trans (b fl).2.symm)]
  · rw [(a' fl).1, (b' fl).1, mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr l0)
      ((a' fl).2.trans (b' fl).2.symm)]

/-- The field at glued points of two sides. -/
lemma field_glue (f : M.Field) (s : ι × Fin 3) : ∃ w : ℂ, ‖w‖ = 1 ∧
    (M.Flip s → w * (M.lst s - M.fst s) = M.fst (M.pair s) - M.lst (M.pair s) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, f.v (M.pair s).1 (M.lst (M.pair s) + t * (M.fst (M.pair s) - M.lst (M.pair s)))
        = w * f.v s.1 (M.fst s + t * (M.lst s - M.fst s))) ∧
    (¬ M.Flip s → w * conj (M.lst s - M.fst s) = M.lst (M.pair s) - M.fst (M.pair s) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, f.v (M.pair s).1 (M.fst (M.pair s) + t * (M.lst (M.pair s) - M.fst (M.pair s)))
        = w * conj (f.v s.1 (M.fst s + t * (M.lst s - M.fst s)))) := by
  obtain ⟨φ, h, _⟩ := M.places_unique s
  obtain ⟨w, hw, a, b⟩ := M.placed h
  have pos := M.area_pos s.1 s.2
  -- an inner point of a side is not a corner
  have inner (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      M.fst s + t * (M.lst s - M.fst s) ∉ range (M.corner s.1) := by
    have l0 := M.side_ne s
    rw [M.range_at s.1 s.2]
    rintro (e | e | e)
    · have : (t : ℂ) * (M.lst s - M.fst s) = 0 := add_eq_left.mp e
      rcases mul_eq_zero.mp this with e | e
      · exact ht.1.ne' (by exact_mod_cast e)
      · exact l0 e
    · have : ((t - 1 : ℝ) : ℂ) * (M.lst s - M.fst s) = 0 := by
        change M.fst s + t * (M.lst s - M.fst s) = M.lst s at e
        push_cast; linear_combination e
      rcases mul_eq_zero.mp this with e | e
      · exact (sub_neg.mpr ht.2).ne (by exact_mod_cast e)
      · exact l0 e
    · rw [← e] at pos
      refine pos.ne' ?_
      simp only [fst, lst, cross, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
        ofReal_im]
      ring
  have use (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      f.v (M.pair s).1 (M.glue s (M.fst s + t * (M.lst s - M.fst s))) =
        φ.linearIsometryEquiv (f.v s.1 (M.fst s + t * (M.lst s - M.fst s))) := by
    have m : M.fst s + t * (M.lst s - M.fst s) ∈ M.side s :=
      M.mem_side.mpr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rw [← h.1 _ m]
    exact f.compat s φ h _ m (inner t ht)
  refine ⟨w, hw, fun fl => ⟨(a fl).2, fun t ht => ?_⟩, fun fl => ⟨(b fl).2, fun t ht => ?_⟩⟩
  · rw [← fl t ⟨ht.1.le, ht.2.le⟩, use t ht, (a fl).1]
  · rw [← M.no_flip fl t ⟨ht.1.le, ht.2.le⟩, use t ht, (b fl).1]

end Surface
end Arche.Lessons.VectorFields.Surfaces
