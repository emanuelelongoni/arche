import Arche.Lessons.Conics.Reflection

/-!
# The elliptic table: lines, tangents, mirror images, paths

The plane is `EuclideanSpace ℝ (Fin 2)`. Lines are sets of points. The mirror image in a tangent is
Mathlib's `EuclideanGeometry.reflection`.
-/

namespace Arche.Lessons.Next.N10Table.SharedB
open EuclideanGeometry
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics.Reflection (tangent h mem_tangent self_mem)

/-- The line `ux + vy = w`. -/
def Line (u v w : ℝ) : Set Plane := {X | u * X 0 + v * X 1 = w}

/-- The line through two points. -/
noncomputable def thru (P Q : Plane) : Set Plane := (line[ℝ, P, Q] : AffineSubspace ℝ Plane)

/-- The tangent `x₀x/A + y₀y/B = 1` at the point `P = (x₀, y₀)` of the curve `x²/A + y²/B = 1`. -/
def Tan (A B : ℝ) (P : Plane) : Set Plane := {X | P 0 * X 0 / A + P 1 * X 1 / B = 1}

/-- `L` is a tangent of the curve `x²/A + y²/B = 1`. -/
def IsTangent (A B : ℝ) (L : Set Plane) : Prop :=
  ∃ P : Plane, P 0 ^ 2 / A + P 1 ^ 2 / B = 1 ∧ L = Tan A B P

/-- The mirror image of a point in the tangent at `P` of the ellipse with the half axes `a` and `b`. -/
noncomputable def mirror (a b : ℝ) (P : Plane) : Plane → Plane :=
  open Classical in
  if h : Nonempty (tangent a b P) then (haveI := h; reflection (tangent a b P)) else id

/-- A ball that comes from `P` is reflected at `Q` and meets the edge next at `R`: the line `QR` is the
mirror image of the line `PQ` in the tangent at `Q`. -/
def Bounce (a b : ℝ) (P Q R : Plane) : Prop := thru Q R = mirror a b Q '' thru P Q

/-- The points `P 0, P 1, P 2, …` are the bounces of a ball on the table with the half axes `a` and `b`. -/
structure IsPath (a b : ℝ) (P : ℕ → Plane) : Prop where
  on : ∀ i, P i ∈ ellipse a b
  ne : ∀ i, P (i + 1) ≠ P i
  bounce : ∀ i, Bounce a b (P i) (P (i + 1)) (P (i + 2))

/-! ### Lines -/

lemma ext2 {X Y : Plane} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i; fin_cases i <;> assumption

lemma ne2 {X Y : Plane} (h : X ≠ Y) : 0 < (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  by_contra! H
  exact h (ext2 (by nlinarith [sq_nonneg (X 0 - Y 0), sq_nonneg (X 1 - Y 1)])
    (by nlinarith [sq_nonneg (X 0 - Y 0), sq_nonneg (X 1 - Y 1)]))

lemma dist_sq2 (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma norm_sq2 (X : Plane) : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma mem_thru {P Q X : Plane} : X ∈ thru P Q ↔
    ∃ r : ℝ, X 0 = P 0 + r * (Q 0 - P 0) ∧ X 1 = P 1 + r * (Q 1 - P 1) := by
  rw [thru, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun r => ?_
  have h0 : (AffineMap.lineMap P Q r : Plane) 0 = P 0 + r * (Q 0 - P 0) := by
    simp [AffineMap.lineMap_apply]; ring
  have h1 : (AffineMap.lineMap P Q r : Plane) 1 = P 1 + r * (Q 1 - P 1) := by
    simp [AffineMap.lineMap_apply]; ring
  rw [← h0, ← h1]
  exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => (ext2 h.1 h.2).symm⟩

lemma left_mem (P Q : Plane) : P ∈ thru P Q := mem_thru.2 ⟨0, by simp, by simp⟩
lemma right_mem (P Q : Plane) : Q ∈ thru P Q := mem_thru.2 ⟨1, by simp, by simp⟩
lemma thru_comm (P Q : Plane) : thru P Q = thru Q P := by rw [thru, thru, Set.pair_comm]

lemma thru_eq {P Q : Plane} {u v w : ℝ} (ne : Q ≠ P) (n0 : 0 < u ^ 2 + v ^ 2)
    (hP : P ∈ Line u v w) (hQ : Q ∈ Line u v w) : thru P Q = Line u v w := by
  have hP' : u * P 0 + v * P 1 = w := hP
  have hQ' : u * Q 0 + v * Q 1 = w := hQ
  have d := ne2 ne
  ext X
  rw [mem_thru]
  constructor
  · rintro ⟨r, h0, h1⟩
    change _ = _
    rw [h0, h1]; linear_combination (1 - r) * hP' + r * hQ'
  · intro (hX : u * X 0 + v * X 1 = w)
    set x := Q 0 - P 0
    set y := Q 1 - P 1
    have o : u * x + v * y = 0 := by linear_combination hQ' - hP'
    have o' : u * (X 0 - P 0) + v * (X 1 - P 1) = 0 := by linear_combination hX - hP'
    have cr : (X 0 - P 0) * y - (X 1 - P 1) * x = 0 := by
      have : (u ^ 2 + v ^ 2) * ((X 0 - P 0) * y - (X 1 - P 1) * x) = 0 := by
        linear_combination (u * y - v * x) * o' - (u * (X 1 - P 1) - v * (X 0 - P 0)) * o
      exact (mul_eq_zero.1 this).resolve_left n0.ne'
    refine ⟨((X 0 - P 0) * x + (X 1 - P 1) * y) / (x ^ 2 + y ^ 2), ?_, ?_⟩
    · field_simp; linear_combination y * cr
    · field_simp; linear_combination (-x) * cr

/-- Every line has an equation `ux + vy = w` with `u² + v² = 1`. -/
lemma exists_unit {P Q : Plane} (ne : Q ≠ P) :
    ∃ u v w : ℝ, u ^ 2 + v ^ 2 = 1 ∧ thru P Q = Line u v w := by
  have d := ne2 ne
  set r := √((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 d
  have r2 : r ^ 2 = (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := Real.sq_sqrt d.le
  have n1 : ((Q 1 - P 1) / r) ^ 2 + (-(Q 0 - P 0) / r) ^ 2 = 1 := by
    field_simp; linear_combination -r2
  refine ⟨(Q 1 - P 1) / r, -(Q 0 - P 0) / r, (Q 1 - P 1) / r * P 0 + -(Q 0 - P 0) / r * P 1, n1, ?_⟩
  refine thru_eq ne (by rw [n1]; exact one_pos) rfl ?_
  change _ = _
  ring

/-- Two equations of one line are proportional. -/
lemma Line_eq {u v w u' v' w' : ℝ} (n : 0 < u ^ 2 + v ^ 2) (n' : 0 < u' ^ 2 + v' ^ 2)
    (e : Line u v w = Line u' v' w') : ∃ r : ℝ, r ≠ 0 ∧ u' = r * u ∧ v' = r * v ∧ w' = r * w := by
  have m1 : (!₂[w * u / (u ^ 2 + v ^ 2), w * v / (u ^ 2 + v ^ 2)] : Plane) ∈ Line u v w := by
    change u * (w * u / (u ^ 2 + v ^ 2)) + v * (w * v / (u ^ 2 + v ^ 2)) = w
    field_simp
  have m2 : (!₂[w * u / (u ^ 2 + v ^ 2) - v, w * v / (u ^ 2 + v ^ 2) + u] : Plane) ∈ Line u v w := by
    change u * (w * u / (u ^ 2 + v ^ 2) - v) + v * (w * v / (u ^ 2 + v ^ 2) + u) = w
    field_simp; ring
  rw [e] at m1 m2
  have e1 : u' * (w * u / (u ^ 2 + v ^ 2)) + v' * (w * v / (u ^ 2 + v ^ 2)) = w' := m1
  have e2 : u' * (w * u / (u ^ 2 + v ^ 2) - v) + v' * (w * v / (u ^ 2 + v ^ 2) + u) = w' := m2
  have e3 : u * v' = v * u' := by linear_combination e2 - e1
  have h1 : u' = (u * u' + v * v') / (u ^ 2 + v ^ 2) * u := by
    field_simp; linear_combination (-v) * e3
  have h2 : v' = (u * u' + v * v') / (u ^ 2 + v ^ 2) * v := by
    field_simp; linear_combination u * e3
  refine ⟨(u * u' + v * v') / (u ^ 2 + v ^ 2), ?_, h1, h2, ?_⟩
  · intro h0
    rw [h0, zero_mul] at h1 h2
    rw [h1, h2] at n'; simp at n'
  · rw [← e1]; field_simp

/-- The numbers of two normed equations of one line differ only by a common sign. -/
lemma Line_unit {u v w u' v' w' : ℝ} (n : u ^ 2 + v ^ 2 = 1) (n' : u' ^ 2 + v' ^ 2 = 1)
    (e : Line u v w = Line u' v' w') : u' ^ 2 = u ^ 2 ∧ v' ^ 2 = v ^ 2 ∧ w' ^ 2 = w ^ 2 := by
  obtain ⟨r, -, h1, h2, h3⟩ := Line_eq (by linarith) (by linarith) e
  have r2 : r ^ 2 = 1 := by rw [h1, h2] at n'; linear_combination n' - r ^ 2 * n
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_pow, r2, one_mul]
  · rw [h2, mul_pow, r2, one_mul]
  · rw [h3, mul_pow, r2, one_mul]

/-- The distance of a point from a line. -/
lemma infDist_Line {u v w : ℝ} (n : u ^ 2 + v ^ 2 = 1) (X : Plane) :
    Metric.infDist X (Line u v w) = |u * X 0 + v * X 1 - w| := by
  set d := u * X 0 + v * X 1 - w with hd
  have mem : (!₂[X 0 - d * u, X 1 - d * v] : Plane) ∈ Line u v w := by
    change u * (X 0 - d * u) + v * (X 1 - d * v) = w
    linear_combination hd - d * n
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem mem).trans (le_of_eq ?_)
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq2, sq_abs]
    change (X 0 - (X 0 - d * u)) ^ 2 + (X 1 - (X 1 - d * v)) ^ 2 = _
    linear_combination d ^ 2 * n
  · refine (Metric.le_infDist ⟨_, mem⟩).2 fun Y (hY : u * Y 0 + v * Y 1 = w) => ?_
    apply abs_le_of_sq_le_sq _ dist_nonneg
    rw [dist_sq2, hd, ← hY]
    nlinarith [sq_nonneg (u * (X 1 - Y 1) - v * (X 0 - Y 0))]

/-! ### The mirror -/

/-- The square of the length of the normal vector `(x₀/a², y₀/b²)`. -/
noncomputable def κ (a b : ℝ) (P : Plane) : ℝ := (P 0 / a ^ 2) ^ 2 + (P 1 / b ^ 2) ^ 2

lemma κ_pos {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) : 0 < κ a b P := by
  have hP' : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  by_contra! H
  unfold κ at H
  have h0 : P 0 / a ^ 2 = 0 := by nlinarith [sq_nonneg (P 0 / a ^ 2), sq_nonneg (P 1 / b ^ 2)]
  have h1 : P 1 / b ^ 2 = 0 := by nlinarith [sq_nonneg (P 0 / a ^ 2), sq_nonneg (P 1 / b ^ 2)]
  have : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = P 0 * (P 0 / a ^ 2) + P 1 * (P 1 / b ^ 2) := by ring
  rw [this, h0, h1] at hP'
  simp at hP'

lemma mirror_eq {a b : ℝ} {P : Plane} [i : Nonempty (tangent a b P)] :
    mirror a b P = reflection (tangent a b P) := by simp [mirror, i]

/-- The mirror image in coordinates. -/
lemma mirror_apply {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) (X : Plane) :
    mirror a b P X = !₂[X 0 - 2 * ((h a b P X - 1) / κ a b P) * (P 0 / a ^ 2),
      X 1 - 2 * ((h a b P X - 1) / κ a b P) * (P 1 / b ^ 2)] := by
  have : Nonempty (tangent a b P) := ⟨⟨P, self_mem hP⟩⟩
  have hk := κ_pos hP
  rw [mirror_eq]
  set t := (h a b P X - 1) / κ a b P with ht
  have t1 : t * κ a b P = h a b P X - 1 := div_mul_cancel₀ _ hk.ne'
  let n : Plane := !₂[P 0 / a ^ 2, P 1 / b ^ 2]
  have hY : X - t • n ∈ tangent a b P := by
    rw [mem_tangent]
    simp only [h, κ, n, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at t1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -t1
  have hv : t • n ∈ (tangent a b P).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro Z hZ
    have hZ' := (AffineSubspace.vadd_mem_iff_mem_direction Z hY).2 hZ
    rw [mem_tangent] at hY hZ'
    simp only [h, n, vadd_eq_add, PiLp.add_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul, PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at hY hZ' ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hY hZ' ⊢
    linear_combination t * (hZ' - hY)
  have := reflection_orthogonal_vadd hY hv
  have e : t • n +ᵥ (X - t • n) = X := by rw [vadd_eq_add]; module
  rw [e] at this
  rw [this]
  apply ext2 <;> simp [n] <;> ring

lemma mirror_invol {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) (X : Plane) :
    mirror a b P (mirror a b P X) = X := by
  have : Nonempty (tangent a b P) := ⟨⟨P, self_mem hP⟩⟩
  rw [mirror_eq]; exact reflection_reflection _ X

lemma mirror_self {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) : mirror a b P P = P := by
  have : Nonempty (tangent a b P) := ⟨⟨P, self_mem hP⟩⟩
  rw [mirror_eq]; exact reflection_eq_self_iff P |>.2 (self_mem hP)

lemma mem_mirror {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) (L : Set Plane) (X : Plane) :
    X ∈ mirror a b P '' L ↔ mirror a b P X ∈ L :=
  ⟨by rintro ⟨Y, hY, rfl⟩; rwa [mirror_invol hP], fun hX => ⟨_, hX, mirror_invol hP X⟩⟩

lemma mirror_image_invol {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) (L : Set Plane) :
    mirror a b P '' (mirror a b P '' L) = L := by
  ext X; rw [mem_mirror hP, mem_mirror hP, mirror_invol hP]

/-- The factor with which the normal vector is subtracted. -/
noncomputable def σ (a b : ℝ) (P : Plane) (u v : ℝ) : ℝ :=
  (u * (P 0 / a ^ 2) + v * (P 1 / b ^ 2)) / κ a b P

/-- The mirror image of a line is the line whose normal vector is the mirror image of `(u, v)`. -/
lemma mirror_Line {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) (u v w : ℝ) :
    mirror a b P '' Line u v w = Line (u - 2 * σ a b P u v * (P 0 / a ^ 2))
      (v - 2 * σ a b P u v * (P 1 / b ^ 2)) (w - 2 * σ a b P u v) := by
  have hk := (κ_pos hP).ne'
  ext X
  rw [mem_mirror hP, mirror_apply hP]
  change u * (X 0 - _) + v * (X 1 - _) = w ↔ _ = _
  have : u * (X 0 - 2 * ((h a b P X - 1) / κ a b P) * (P 0 / a ^ 2))
      + v * (X 1 - 2 * ((h a b P X - 1) / κ a b P) * (P 1 / b ^ 2)) - w
      = (u - 2 * σ a b P u v * (P 0 / a ^ 2)) * X 0 + (v - 2 * σ a b P u v * (P 1 / b ^ 2)) * X 1
        - (w - 2 * σ a b P u v) := by
    unfold σ h; field_simp; ring
  rw [← sub_eq_zero, this, sub_eq_zero]

/-- The normal vector keeps its length. -/
lemma mirror_unit {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) (u v : ℝ) :
    (u - 2 * σ a b P u v * (P 0 / a ^ 2)) ^ 2 + (v - 2 * σ a b P u v * (P 1 / b ^ 2)) ^ 2
      = u ^ 2 + v ^ 2 := by
  have hk := (κ_pos hP).ne'
  have e : σ a b P u v * κ a b P = u * (P 0 / a ^ 2) + v * (P 1 / b ^ 2) := div_mul_cancel₀ _ hk
  unfold κ at e
  linear_combination 4 * σ a b P u v * e

/-! ### Chords and bounces -/

/-- A line has at most one point on the ellipse beside a given one. -/
lemma second_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q R : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (hR : R ∈ ellipse a b) (neQ : Q ≠ P) (neR : R ≠ P)
    (e : R ∈ thru P Q) : R = Q := by
  obtain ⟨r, h0, h1⟩ := mem_thru.1 e
  have eP : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have eQ : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
  have eR : R 0 ^ 2 / a ^ 2 + R 1 ^ 2 / b ^ 2 = 1 := hR
  have k : 0 < (Q 0 - P 0) ^ 2 / a ^ 2 + (Q 1 - P 1) ^ 2 / b ^ 2 := by
    have := ne2 neQ
    by_contra! H
    have n0 : 0 ≤ (Q 0 - P 0) ^ 2 / a ^ 2 := by positivity
    have n1 : 0 ≤ (Q 1 - P 1) ^ 2 / b ^ 2 := by positivity
    have z0 : (Q 0 - P 0) ^ 2 / a ^ 2 = 0 := by linarith
    have z1 : (Q 1 - P 1) ^ 2 / b ^ 2 = 0 := by linarith
    rw [div_eq_zero_iff, or_iff_left (by positivity)] at z0 z1
    linarith
  rw [h0, h1] at eR
  have : r * (r - 1) * ((Q 0 - P 0) ^ 2 / a ^ 2 + (Q 1 - P 1) ^ 2 / b ^ 2) = 0 := by
    linear_combination eR - (1 - r) * eP - r * eQ
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right k.ne') with r0 | r1
  · exact absurd (ext2 (by rw [h0, r0]; ring) (by rw [h1, r0]; ring)) neR
  · have : r = 1 := by linarith
    exact ext2 (by rw [h0, this]; ring) (by rw [h1, this]; ring)

/-- The points of a chord that lie inside the ellipse are between the ends. -/
lemma between {a b : ℝ} {P Q X : Plane} (hP : P ∈ ellipse a b) (hQ : Q ∈ ellipse a b)
    (hX : X ∈ thru P Q) (hi : X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 < 1) : X ∈ openSegment ℝ P Q := by
  obtain ⟨r, h0, h1⟩ := mem_thru.1 hX
  have eP : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have eQ : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
  have k : 0 ≤ (Q 0 - P 0) ^ 2 / a ^ 2 + (Q 1 - P 1) ^ 2 / b ^ 2 := by positivity
  rw [h0, h1] at hi
  have e : r * (1 - r) * ((Q 0 - P 0) ^ 2 / a ^ 2 + (Q 1 - P 1) ^ 2 / b ^ 2)
      = 1 - ((P 0 + r * (Q 0 - P 0)) ^ 2 / a ^ 2 + (P 1 + r * (Q 1 - P 1)) ^ 2 / b ^ 2) := by
    linear_combination (1 - r) * eP + r * eQ
  have p : 0 < r * (1 - r) := pos_of_mul_pos_left (by rw [e]; linarith) k
  have r0 : 0 < r := by by_contra! H; nlinarith
  have r1 : 0 < 1 - r := pos_of_mul_pos_right p r0.le
  refine ⟨1 - r, r, r1, r0, by ring, ext2 ?_ ?_⟩
  · rw [h0]; change (1 - r) * P 0 + r * Q 0 = _; ring
  · rw [h1]; change (1 - r) * P 1 + r * Q 1 = _; ring

lemma segment_sub_thru {P Q X : Plane} (hX : X ∈ segment ℝ P Q) : X ∈ thru P Q := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hX
  refine mem_thru.2 ⟨t, ?_, ?_⟩
  · change s * P 0 + t * Q 0 = _; linear_combination P 0 * hst
  · change s * P 1 + t * Q 1 = _; linear_combination P 1 * hst

/-- The next bounce is determined by the last two. -/
lemma bounce_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q R R' : Plane} (hQ : Q ∈ ellipse a b)
    (hR : R ∈ ellipse a b) (hR' : R' ∈ ellipse a b) (ne : R ≠ Q) (ne' : R' ≠ Q)
    (h : Bounce a b P Q R) (h' : Bounce a b P Q R') : R' = R :=
  second_unique ha hb hQ hR hR' ne ne' (by
    have : thru Q R = thru Q R' := h.trans h'.symm
    rw [this]; exact right_mem _ _)

/-- For two different points of the ellipse the second one is on the inner side of the tangent at
the first one. -/
lemma inner_side {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (ne : Q ≠ P) : h a b P Q < 1 := by
  have eP : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have eQ : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
  have k : 0 < (Q 0 - P 0) ^ 2 / a ^ 2 + (Q 1 - P 1) ^ 2 / b ^ 2 := by
    have : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
      by_contra! H
      exact ne (ext2 (by linarith [H.1]) (by linarith [H.2]))
    rcases this with n | n <;> positivity
  have : (Q 0 - P 0) ^ 2 / a ^ 2 + (Q 1 - P 1) ^ 2 / b ^ 2 = 2 - 2 * h a b P Q := by
    unfold h; linear_combination eP + eQ
  linarith

/-- The direction after a bounce is a positive multiple of the mirror image of the direction before. -/
lemma bounce_dir {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q R : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (hR : R ∈ ellipse a b) (nP : P ≠ Q) (nR : R ≠ Q) (hb' : Bounce a b P Q R) :
    ∃ r : ℝ, 0 < r ∧
      R 0 - Q 0 = r * ((Q 0 - P 0) - 2 * ((1 - h a b Q P) / κ a b Q) * (Q 0 / a ^ 2)) ∧
      R 1 - Q 1 = r * ((Q 1 - P 1) - 2 * ((1 - h a b Q P) / κ a b Q) * (Q 1 / b ^ 2)) := by
  have hk := κ_pos hQ
  have m : mirror a b Q R ∈ thru P Q := by
    rw [← mem_mirror hQ, ← hb']; exact right_mem _ _
  rw [thru_comm, mirror_apply hQ] at m
  obtain ⟨s, h0, h1⟩ := mem_thru.1 m
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have iP := inner_side ha hb hQ hP nP
  have iR := inner_side ha hb hQ hR nR
  have eQ : h a b Q Q = 1 := self_mem hQ
  -- compare the normal components
  have e : (h a b Q R - 1) = -s * (h a b Q P - 1) := by
    set t := (h a b Q R - 1) / κ a b Q with ht
    have t1 : t * κ a b Q = h a b Q R - 1 := div_mul_cancel₀ _ hk.ne'
    simp only [h, κ] at t1 eQ ⊢
    linear_combination (-(Q 0 / a ^ 2)) * h0 - (Q 1 / b ^ 2) * h1 - 2 * t1 - (1 - s) * eQ
  have s0 : s < 0 := by
    by_contra! H
    nlinarith
  refine ⟨-s, by linarith, ?_, ?_⟩
  · rw [e] at h0; linear_combination h0
  · rw [e] at h1; linear_combination h1

/-- For a bounce it is enough that the mirror image of `R` lies on the line `PQ`. -/
lemma bounce_of {a b : ℝ} {P Q R : Plane} (hQ : Q ∈ ellipse a b) (ne : Q ≠ P) (neR : R ≠ Q)
    (m : mirror a b Q R ∈ thru P Q) : Bounce a b P Q R := by
  obtain ⟨u, v, w, n, e⟩ := exists_unit ne
  have n' := mirror_unit hQ u v
  have m1 : R ∈ mirror a b Q '' thru P Q := (mem_mirror hQ _ _).2 m
  have m2 : Q ∈ mirror a b Q '' thru P Q := by
    rw [mem_mirror hQ, mirror_self hQ]; exact right_mem _ _
  unfold Bounce
  rw [e, mirror_Line hQ] at m1 m2 ⊢
  exact thru_eq neR (by rw [n', n]; exact one_pos) m2 m1

/-- A ball that comes from `P` to `Q` has a next bounce. -/
lemma exists_bounce {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (ne : Q ≠ P) : ∃ R ∈ ellipse a b, R ≠ Q ∧ Bounce a b P Q R := by
  have hk := κ_pos hQ
  have i := inner_side ha hb hQ hP ne.symm
  have eQ : h a b Q Q = 1 := self_mem hQ
  have eQ' : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
  set t := (1 - h a b Q P) / κ a b Q with ht
  have t1 : t * κ a b Q = 1 - h a b Q P := div_mul_cancel₀ _ hk.ne'
  set d₀ := (Q 0 - P 0) - 2 * t * (Q 0 / a ^ 2) with hd₀
  set d₁ := (Q 1 - P 1) - 2 * t * (Q 1 / b ^ 2) with hd₁
  have nd : Q 0 / a ^ 2 * d₀ + Q 1 / b ^ 2 * d₁ = -(1 - h a b Q P) := by
    simp only [h, κ] at t1 eQ ⊢
    rw [hd₀, hd₁]; linear_combination eQ - 2 * t1
  have qd : 0 < d₀ ^ 2 / a ^ 2 + d₁ ^ 2 / b ^ 2 := by
    have : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
      by_contra! H
      rw [H.1, H.2] at nd; linarith
    rcases this with n | n <;> positivity
  set r := 2 * (1 - h a b Q P) / (d₀ ^ 2 / a ^ 2 + d₁ ^ 2 / b ^ 2) with hr
  have r0 : 0 < r := div_pos (by linarith) qd
  have r1 : r * (d₀ ^ 2 / a ^ 2 + d₁ ^ 2 / b ^ 2) = 2 * (1 - h a b Q P) := div_mul_cancel₀ _ qd.ne'
  let R : Plane := !₂[Q 0 + r * d₀, Q 1 + r * d₁]
  have R0 : R 0 = Q 0 + r * d₀ := rfl
  have R1 : R 1 = Q 1 + r * d₁ := rfl
  have neR : R ≠ Q := by
    intro e
    rw [e] at R0 R1
    have e0 : d₀ = 0 := by
      have : r * d₀ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left r0.ne'
    have e1 : d₁ = 0 := by
      have : r * d₁ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left r0.ne'
    rw [e0, e1] at qd; simp at qd
  refine ⟨R, ?_, neR, ?_⟩
  · change R 0 ^ 2 / a ^ 2 + R 1 ^ 2 / b ^ 2 = 1
    rw [R0, R1]
    linear_combination eQ' + r * r1 + 2 * r * nd
  · refine bounce_of hQ ne neR ?_
    rw [mirror_apply hQ]
    have hR : h a b Q R - 1 = -r * (1 - h a b Q P) := by
      have : h a b Q R = h a b Q Q + r * (Q 0 / a ^ 2 * d₀ + Q 1 / b ^ 2 * d₁) := by
        unfold h; rw [R0, R1]; ring
      rw [this, eQ, nd]; ring
    rw [hR, mul_div_assoc, ← ht]
    refine mem_thru.2 ⟨1 + r, ?_, ?_⟩
    · change R 0 - 2 * (-r * t) * (Q 0 / a ^ 2) = _
      rw [R0, hd₀]; ring
    · change R 1 - 2 * (-r * t) * (Q 1 / b ^ 2) = _
      rw [R1, hd₁]; ring

/-- A ball that starts along a chord runs on for ever. -/
theorem exists_path {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (ne : Q ≠ P) : ∃ X : ℕ → Plane, IsPath a b X ∧ X 0 = P ∧ X 1 = Q := by
  let C := {c : Plane × Plane // c.1 ∈ ellipse a b ∧ c.2 ∈ ellipse a b ∧ c.2 ≠ c.1}
  choose R hR nR bR using fun c : C => exists_bounce ha hb c.2.1 c.2.2.1 c.2.2.2
  let f : C → C := fun c => ⟨(c.1.2, R c), c.2.2.1, hR c, nR c⟩
  let s : ℕ → C := fun i => f^[i] ⟨(P, Q), hP, hQ, ne⟩
  have hs (i) : s (i + 1) = f (s i) := Function.iterate_succ_apply' f i _
  have h1 (i) : (s i).1.2 = (s (i + 1)).1.1 := by rw [hs]
  refine ⟨fun i => (s i).1.1, ⟨fun i => (s i).2.1, fun i => ?_, fun i => ?_⟩, rfl, (h1 0).symm⟩
  · rw [← h1]; exact (s i).2.2.2
  · change Bounce a b (s i).1.1 (s (i + 1)).1.1 (s (i + 1 + 1)).1.1
    rw [← h1 (i + 1), hs i]; exact bR (s i)

end Arche.Lessons.Next.N10Table.SharedB
