import Mathlib.Geometry.Euclidean.Triangle
import Arche.Lessons.Triangles.Centres
import Arche.Lessons.PlaneGeometry.Heron

/-! Certificates for `geo.shapes.from-sides.proof` and `x.geo.shapes.twins.solution`.
The plane is `ℂ`. A triangle is given by three points that are not on one line. -/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Sides
open Complex
open Arche.Lessons.Triangles.Centres (Triangle det triangle_iff strict)

/-- The triangle `A B C` has the sides `a = |BC|`, `b = |CA|`, `c = |AB|`. -/
def HasSides (A B C : ℂ) (a b c : ℝ) : Prop := dist B C = a ∧ dist C A = b ∧ dist A B = c

/-- The area of the triangle `A B C`. -/
def area (A B C : ℂ) : ℝ := |det A B C| / 2

/-- The product `D`. -/
def D (a b c : ℝ) : ℝ := (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

/-! ### Which three numbers are the sides of a triangle -/

/-- Step 1. The product `D` is positive if and only if its last three factors are. -/
lemma D_pos_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < D a b c ↔ 0 < -a + b + c ∧ 0 < a - b + c ∧ 0 < a + b - c := by
  have hp : 0 < a + b + c := by positivity
  constructor
  · intro h
    unfold D at h
    rw [mul_assoc, mul_assoc, mul_pos_iff_of_pos_left hp] at h
    -- two factors are not negative at once: the sums of two of them are `2a`, `2b`, `2c`
    have two : ∀ {x y z : ℝ}, 0 < x * (y * z) → 0 < x + y → 0 < x + z → 0 < y + z → 0 < x := by
      intro x y z h h1 h2 h3
      by_contra hx
      have hx0 : x ≠ 0 := left_ne_zero_of_mul h.ne'
      have hx' : x < 0 := lt_of_le_of_ne (not_lt.1 hx) hx0
      have hy : 0 < y := by linarith
      have hz : 0 < z := by linarith
      exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hx'.le (mul_pos hy hz).le))
    refine ⟨two h (by linarith) (by linarith) (by linarith),
      two (y := -a + b + c) (z := a + b - c) (by linarith) (by linarith) (by linarith)
        (by linarith),
      two (y := -a + b + c) (z := a - b + c) (by linarith) (by linarith) (by linarith)
        (by linarith)⟩
  · rintro ⟨h1, h2, h3⟩
    exact mul_pos (mul_pos (mul_pos hp h1) h2) h3

lemma D_eq (a b c : ℝ) : D a b c = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
  unfold D; ring

lemma sq_dist (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [dist_eq, ← normSq_eq_norm_sq, normSq_apply]; simp; ring

/-- Step 2, the triangle is constructed: `A = 0`, `B = c`, `C = p + q i`. -/
lemma construct {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : 0 < D a b c) :
    ∃ A B C : ℂ, Triangle A B C ∧ HasSides A B C a b c := by
  set p := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c) with hp
  set q := √(D a b c) / (2 * c) with hq
  have hqpos : 0 < q := by have := Real.sqrt_pos.2 h; positivity
  have hq2 : q ^ 2 = D a b c / (4 * c ^ 2) := by
    rw [hq, div_pow, Real.sq_sqrt h.le]; ring
  have pq : p ^ 2 + q ^ 2 = b ^ 2 := by
    rw [hq2, D_eq, hp]; field_simp; ring
  have pc : 2 * p * c = b ^ 2 + c ^ 2 - a ^ 2 := by rw [hp]; field_simp
  refine ⟨0, c, ⟨p, q⟩, ?_, ?_, ?_, ?_⟩
  · rw [triangle_iff]; simp [det]; exact ⟨hc.ne', hqpos.ne'⟩
  · refine (pow_left_inj₀ dist_nonneg ha.le two_ne_zero).1 ?_
    rw [sq_dist]; simp; linear_combination pq - pc
  · refine (pow_left_inj₀ dist_nonneg hb.le two_ne_zero).1 ?_
    rw [sq_dist]; simp; linear_combination pq
  · refine (pow_left_inj₀ dist_nonneg hc.le two_ne_zero).1 ?_
    rw [sq_dist]; simp

/-- Step 2. There is a triangle with the sides `a, b, c` if and only if `D > 0`. -/
lemma exists_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ A B C : ℂ, Triangle A B C ∧ HasSides A B C a b c) ↔ 0 < D a b c := by
  refine ⟨?_, construct ha hb hc⟩
  rintro ⟨A, B, C, hT, rfl, rfl, rfl⟩
  rw [D_pos_iff ha hb hc]
  have h1 := strict hT
  have h2 := strict hT.rot
  have h3 := strict hT.rot.rot
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Heron's formula (geo.plane.heron, already certified), in the form `16 F² = D`. -/
lemma heron {A B C : ℂ} {a b c : ℝ} (h : HasSides A B C a b c) :
    16 * area A B C ^ 2 = D a b c := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  have k := PlaneGeometry.Heron.heron (B - A) (C - A)
  have e1 : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq]
  have e2 : ‖C - A‖ = dist C A := by rw [dist_eq]
  have e3 : ‖B - A - (C - A)‖ = dist B C := by rw [dist_eq]; congr 1; ring
  simp only [e1, e2, e3] at k
  unfold area D det
  linear_combination 16 * k

/-- The geometric mean of three positive numbers is at most the arithmetic mean, with equality
exactly for equal numbers. -/
lemma mean {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * z ≤ ((x + y + z) / 3) ^ 3 ∧
      (x * y * z = ((x + y + z) / 3) ^ 3 ↔ x = y ∧ y = z) := by
  have key : 54 * (((x + y + z) / 3) ^ 3 - x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
        6 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have h1 : 0 ≤ 6 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by positivity
  have hs : 0 < x + y + z := by positivity
  have h2 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  refine ⟨by linarith, fun e => ?_, ?_⟩
  · have h3 : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left hs.ne'
    have h5 : (x - y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have h6 : (y - z) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- Step 4. The bound for the area. -/
lemma area_bound {A B C : ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hT : Triangle A B C) (h : HasSides A B C a b c) :
    area A B C ≤ (a + b + c) ^ 2 / (12 * √3) ∧
      (area A B C = (a + b + c) ^ 2 / (12 * √3) ↔ a = b ∧ b = c) := by
  set p := a + b + c with hp
  have hppos : 0 < p := by positivity
  obtain ⟨f1, f2, f3⟩ := (D_pos_iff ha hb hc).1 ((exists_iff ha hb hc).1 ⟨A, B, C, hT, h⟩)
  -- `16 F² = p (p - 2a) (p - 2b) (p - 2c)`, and the last three factors have the sum `p`
  have hF : 16 * area A B C ^ 2 = p * ((p - 2 * a) * (p - 2 * b) * (p - 2 * c)) := by
    rw [heron h, D, hp]; ring
  obtain ⟨le, eq⟩ := mean (x := p - 2 * a) (y := p - 2 * b) (z := p - 2 * c)
    (by linarith) (by linarith) (by linarith)
  have sum : p - 2 * a + (p - 2 * b) + (p - 2 * c) = p := by rw [hp]; ring
  rw [sum] at le eq
  have hF0 : 0 ≤ area A B C := by unfold area; positivity
  have hB0 : 0 ≤ p ^ 2 / (12 * √3) := by positivity
  have hB : 16 * (p ^ 2 / (12 * √3)) ^ 2 = p * (p / 3) ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  constructor
  · refine (pow_le_pow_iff_left₀ hF0 hB0 two_ne_zero).1 ?_
    have := mul_le_mul_of_nonneg_left le hppos.le
    linarith
  · rw [← pow_left_inj₀ hF0 hB0 two_ne_zero]
    have e : area A B C ^ 2 = (p ^ 2 / (12 * √3)) ^ 2 ↔
        (p - 2 * a) * (p - 2 * b) * (p - 2 * c) = (p / 3) ^ 3 := by
      constructor
      · intro g; apply mul_left_cancel₀ hppos.ne'; rw [← hF, ← hB, g]
      · intro g; rw [g] at hF; linarith
    rw [e, eq]
    constructor <;> rintro ⟨g1, g2⟩ <;> constructor <;> linarith

/-- **geo.shapes.from-sides.proof**. -/
theorem from_sides {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -- (a)
    ((∃ A B C : ℂ, Triangle A B C ∧ HasSides A B C a b c) ↔ 0 < D a b c) ∧
    -- (b)
    (D a b c = (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2)) ∧
    -- (c)
    ∀ A B C : ℂ, Triangle A B C → HasSides A B C a b c →
      area A B C ≤ (a + b + c) ^ 2 / (12 * √3) ∧
      (area A B C = (a + b + c) ^ 2 / (12 * √3) ↔ a = b ∧ b = c) :=
  ⟨exists_iff ha hb hc, by rw [D_eq]; ring, fun _ _ _ hT h => area_bound ha hb hc hT h⟩

/-! ### Two rods and a third -/

/-- The rods `PQ` and `PR` with the lengths `a`, `b` are joined at the hinge `P`, and their free ends
have the distance `t`. The rods may lie on one line. -/
def Rods (P Q R : ℂ) (a b t : ℝ) : Prop := dist P Q = a ∧ dist P R = b ∧ dist Q R = t

lemma Rods.sides {P Q R : ℂ} {a b t : ℝ} (h : Rods P Q R a b t) : HasSides P Q R t b a :=
  ⟨h.2.2, by rw [dist_comm]; exact h.2.1, h.1⟩

/-- Step 1. The four factors of Heron's formula, multiplied in pairs. -/
lemma rods_area {P Q R : ℂ} {a b t : ℝ} (h : Rods P Q R a b t) :
    16 * area P Q R ^ 2 = 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - t ^ 2) ^ 2 := by
  rw [heron h.sides, D_eq]; ring

lemma area_nonneg (P Q R : ℂ) : 0 ≤ area P Q R := by unfold area; positivity

/-- The rods form a triangle exactly for `|a - b| < t < a + b`. -/
lemma rods_exist {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ P Q R : ℂ, Rods P Q R a b t ∧ area P Q R ≠ 0) ↔ |a - b| < t ∧ t < a + b := by
  have tri : ∀ P Q R : ℂ, area P Q R ≠ 0 ↔ Triangle P Q R := by
    intro P Q R; rw [triangle_iff]; unfold area; simp
  constructor
  · rintro ⟨P, Q, R, h, hF⟩
    have hT := (tri _ _ _).1 hF
    have ht : 0 < t := by rw [← h.2.2]; exact dist_pos.2 hT.rot.ne
    obtain ⟨g1, g2, g3⟩ := (D_pos_iff ht hb ha).1 ((exists_iff ht hb ha).1 ⟨P, Q, R, hT, h.sides⟩)
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨h1, h2⟩
    have ht : 0 < t := (abs_nonneg _).trans_lt h1
    obtain ⟨g1, g2⟩ := abs_lt.1 h1
    obtain ⟨P, Q, R, hT, e1, e2, e3⟩ := (exists_iff ht hb ha).2
      ((D_pos_iff ht hb ha).2 ⟨by linarith, by linarith, by linarith⟩)
    exact ⟨P, Q, R, ⟨e3, by rw [dist_comm]; exact e2, e1⟩, (tri _ _ _).2 hT⟩

/-- Step 3. When two different distances give the same area, not equal to `0`. -/
lemma same_area {a b t t' : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : t ≠ t') :
    (∃ F ≠ 0, (∃ P Q R : ℂ, Rods P Q R a b t ∧ area P Q R = F) ∧
      ∃ P Q R : ℂ, Rods P Q R a b t' ∧ area P Q R = F) ↔
    (|a - b| < t ∧ t < a + b) ∧ (|a - b| < t' ∧ t' < a + b) ∧
      t ^ 2 + t' ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
  constructor
  · rintro ⟨F, hF, ⟨P, Q, R, h, rfl⟩, P', Q', R', h', e⟩
    have i := (rods_exist ha hb).1 ⟨P, Q, R, h, hF⟩
    have i' := (rods_exist ha hb).1 ⟨P', Q', R', h', by rwa [e]⟩
    refine ⟨i, i', ?_⟩
    have ht : 0 < t := (abs_nonneg _).trans_lt i.1
    have ht' : 0 < t' := (abs_nonneg _).trans_lt i'.1
    have k := rods_area h
    have k' := rods_area h'
    rw [e] at k'
    have sq : (a ^ 2 + b ^ 2 - t ^ 2) ^ 2 = (a ^ 2 + b ^ 2 - t' ^ 2) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with g | g
    · exact absurd ((pow_left_inj₀ ht.le ht'.le two_ne_zero).1 (by linarith)) hne
    · linarith
  · rintro ⟨i, i', e⟩
    obtain ⟨P, Q, R, h, hF⟩ := (rods_exist ha hb).2 i
    obtain ⟨P', Q', R', h', hF'⟩ := (rods_exist ha hb).2 i'
    refine ⟨_, hF, ⟨P, Q, R, h, rfl⟩, P', Q', R', h', ?_⟩
    refine (pow_left_inj₀ (area_nonneg _ _ _) (area_nonneg _ _ _) two_ne_zero).1 ?_
    have k := rods_area h
    have k' := rods_area h'
    have s : a ^ 2 + b ^ 2 - t ^ 2 = -(a ^ 2 + b ^ 2 - t' ^ 2) := by linarith
    rw [s, neg_sq] at k
    linarith

/-- The angle at the hinge, by the theorem of the cosine. -/
lemma hinge {P Q R : ℂ} {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Rods P Q R a b t) :
    EuclideanGeometry.angle Q P R = Real.arccos ((a ^ 2 + b ^ 2 - t ^ 2) / (2 * a * b)) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  have k := EuclideanGeometry.law_cos Q P R
  rw [dist_comm Q P, dist_comm R P] at k
  have : (dist P Q ^ 2 + dist P R ^ 2 - dist Q R ^ 2) / (2 * dist P Q * dist P R) =
      Real.cos (EuclideanGeometry.angle Q P R) := by
    rw [div_eq_iff (by positivity)]; linear_combination -k
  rw [this, Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_le_pi _ _ _)]

/-- **x.geo.shapes.twins.solution**. -/
theorem twins {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -- (a) the rods with `a = b = 5` form a triangle with the area 12 for `t = 6` and for `t = 8`
    (∀ t : ℝ, t = 6 ∨ t = 8 → (∃ P Q R : ℂ, Rods P Q R 5 5 t) ∧
      ∀ P Q R : ℂ, Rods P Q R 5 5 t → area P Q R = 12) ∧
    -- (b)
    (∀ t t' : ℝ, t ≠ t' →
      ((∃ F ≠ 0, (∃ P Q R : ℂ, Rods P Q R a b t ∧ area P Q R = F) ∧
        ∃ P Q R : ℂ, Rods P Q R a b t' ∧ area P Q R = F) ↔
      (|a - b| < t ∧ t < a + b) ∧ (|a - b| < t' ∧ t' < a + b) ∧
        t ^ 2 + t' ^ 2 = 2 * (a ^ 2 + b ^ 2))) ∧
    -- and then the two angles at the hinge add up to 180 degrees
    (∀ t t' : ℝ, t ^ 2 + t' ^ 2 = 2 * (a ^ 2 + b ^ 2) → ∀ P Q R P' Q' R' : ℂ,
      Rods P Q R a b t → Rods P' Q' R' a b t' →
      EuclideanGeometry.angle Q P R + EuclideanGeometry.angle Q' P' R' = Real.pi) ∧
    -- (c) the largest area occurs exactly for `t = √(a² + b²)`, and then the angle is right
    (∀ t : ℝ, (∃ P Q R : ℂ, Rods P Q R a b t ∧
      ∀ (t' : ℝ) (P' Q' R' : ℂ), Rods P' Q' R' a b t' → area P' Q' R' ≤ area P Q R) ↔
      t = √(a ^ 2 + b ^ 2)) ∧
    ∀ P Q R : ℂ, Rods P Q R a b (√(a ^ 2 + b ^ 2)) →
      EuclideanGeometry.angle Q P R = Real.pi / 2 := by
  refine ⟨?_, fun t t' h => same_area ha hb h, ?_, ?_, ?_⟩
  · -- Step 2
    intro t ht
    constructor
    · obtain ⟨P, Q, R, h, -⟩ := (rods_exist (a := 5) (b := 5) (t := t) (by norm_num)
        (by norm_num)).2 (by rcases ht with rfl | rfl <;> norm_num)
      exact ⟨P, Q, R, h⟩
    · intro P Q R h
      have k := rods_area h
      refine (pow_left_inj₀ (area_nonneg _ _ _) (by norm_num) two_ne_zero).1 ?_
      rcases ht with rfl | rfl <;> linarith
  · intro t t' e P Q R P' Q' R' h h'
    have s : a ^ 2 + b ^ 2 - t' ^ 2 = -(a ^ 2 + b ^ 2 - t ^ 2) := by linarith
    rw [hinge ha hb h, hinge ha hb h', s, neg_div, Real.arccos_neg]; ring
  · -- Step 4
    intro t
    set m := √(a ^ 2 + b ^ 2) with hm
    have hm2 : m ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
    have hab : 0 < a * b := by positivity
    have inside : |a - b| < m ∧ m < a + b :=
      ⟨abs_lt_of_sq_lt_sq (by rw [hm2]; nlinarith) hm0.le,
        lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hm2]; nlinarith)⟩
    constructor
    · rintro ⟨P, Q, R, h, hmax⟩
      obtain ⟨P', Q', R', h', -⟩ := (rods_exist ha hb).2 inside
      have k := rods_area h
      have k' := rods_area h'
      have le := pow_le_pow_left₀ (area_nonneg _ _ _) (hmax _ _ _ _ h') 2
      rw [hm2] at k'
      have z : (a ^ 2 + b ^ 2 - t ^ 2) ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      have z' := pow_eq_zero_iff two_ne_zero |>.1 z
      have ht : 0 ≤ t := by rw [← h.2.2]; exact dist_nonneg
      exact (pow_left_inj₀ ht hm0.le two_ne_zero).1 (by rw [hm2]; linarith)
    · rintro rfl
      obtain ⟨P, Q, R, h, -⟩ := (rods_exist ha hb).2 inside
      refine ⟨P, Q, R, h, fun t' P' Q' R' h' => ?_⟩
      refine (pow_le_pow_iff_left₀ (area_nonneg _ _ _) (area_nonneg _ _ _) two_ne_zero).1 ?_
      have k := rods_area h
      have k' := rods_area h'
      rw [hm2] at k
      linarith [sq_nonneg (a ^ 2 + b ^ 2 - t' ^ 2)]
  · intro P Q R h
    rw [hinge ha hb h, Real.sq_sqrt (by positivity)]; simp

end Arche.Lessons.Next.N10Shapes.Sides
