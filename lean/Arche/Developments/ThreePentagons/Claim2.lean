import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Sym2
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic

set_option autoImplicit false

open Real EuclideanGeometry

namespace Arche.Developments.ThreePentagons.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.motions.solids.three-pentagons`, stated in the section "All
gaps together". All angles are in degrees.
-/

/-- A closed surface put together from finitely many polygons. `V`, `E`, `F` are the corners, the edges
and the faces after the gluing. The face `f` is a polygon with `k f` corners, and it has as many sides.
Each corner of a face lies at one element of `V`, and each side of a face is glued to one element of `E`,
so that every edge is a side exactly twice. The angles of a face with `k` corners have the sum
`180 (k - 2)`. -/
structure ClosedSurface (V E F : Type) [Fintype F] [DecidableEq E] where
  k : F → ℕ
  three : ∀ f, 3 ≤ k f
  vertex : (Σ f, Fin (k f)) → V
  side : (Σ f, Fin (k f)) → E
  two : ∀ e, (Finset.univ.filter fun x => side x = e).card = 2
  angle : (Σ f, Fin (k f)) → ℝ
  sum : ∀ f, ∑ i, angle ⟨f, i⟩ = 180 * ((k f : ℝ) - 2)

section General
variable {V E F : Type} [Fintype F] [DecidableEq V] [DecidableEq E]

/-- The gap at a point: 360 minus the sum of all angles of faces there. -/
def gap (S : ClosedSurface V E F) (v : V) : ℝ :=
  360 - ∑ x, if S.vertex x = v then S.angle x else 0

variable [Fintype V] [Fintype E]

omit [DecidableEq V] [Fintype V] in
/-- Each edge is counted twice among the sides of the faces. -/
theorem sides (S : ClosedSurface V E F) : ∑ f, S.k f = 2 * Fintype.card E := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (Finset.univ : Finset E))
    (f := S.side) (fun _ _ => by simp)
  simp only [S.two, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin,
    smul_eq_mul] at h
  rw [h, mul_comm]

/-- The sum of all gaps: add up all angles face by face. -/
theorem sum_gap (S : ClosedSurface V E F) :
    ∑ v, gap S v = 360 * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F) := by
  have all : ∑ v, ∑ x, (if S.vertex x = v then S.angle x else 0) =
      360 * ((Fintype.card E : ℝ) - Fintype.card F) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_sigma]
    simp only [S.sum]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have h : ∑ f, (S.k f : ℝ) = 2 * Fintype.card E := by exact_mod_cast sides S
    rw [h]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  simp only [gap]
  rw [Finset.sum_sub_distrib, all]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- All faces have `p` corners and equal angles, and `q` of them are at each point. -/
structure Even (S : ClosedSurface V E F) (p q : ℕ) : Prop where
  corners : ∀ f, S.k f = p
  angles : ∀ x, S.angle x = 180 - 360 / p
  meet : ∀ v, (Finset.univ.filter fun x => S.vertex x = v).card = q

omit [Fintype V] [Fintype E] in
theorem gap_even {S : ClosedSurface V E F} {p q : ℕ} (h : Even S p q) (v : V) :
    gap S v = 360 - q * (180 - 360 / p) := by
  simp only [gap, h.angles]
  rw [← Finset.sum_filter, Finset.sum_const, h.meet, nsmul_eq_mul]

/-- The gap at one corner knows all numbers. -/
theorem numbers {S : ClosedSurface V E F} {p q : ℕ} (h : Even S p q) (hp : 3 ≤ p)
    (euler : (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2) :
    (Fintype.card V : ℝ) * (360 - q * (180 - 360 / p)) = 720 ∧
    (Fintype.card V : ℝ) = 720 / (360 - q * (180 - 360 / p)) ∧
    (Fintype.card F : ℝ) = q * Fintype.card V / p ∧
    (Fintype.card E : ℝ) = q * Fintype.card V / 2 := by
  have P : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have eu : (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F = 2 := by exact_mod_cast euler
  have total := sum_gap S
  simp only [gap_even h, eu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have total' : (Fintype.card V : ℝ) * (360 - q * (180 - 360 / p)) = 720 := by
    rw [total]; norm_num
  -- the corners of the faces, counted by faces, by edges and by points
  have byFace : Fintype.card (Σ f, Fin (S.k f)) = Fintype.card F * p := by
    simp [h.corners]
  have byEdge : Fintype.card (Σ f, Fin (S.k f)) = 2 * Fintype.card E := by
    simp [sides S]
  have byPoint : Fintype.card (Σ f, Fin (S.k f)) = Fintype.card V * q := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (Finset.univ : Finset V))
      (f := S.vertex) (fun _ _ => by simp)
    simpa only [h.meet, Finset.sum_const, Finset.card_univ, smul_eq_mul] using this
  have a : (Fintype.card F : ℝ) * p = Fintype.card V * q := by exact_mod_cast byFace.symm.trans byPoint
  have b : (2 : ℝ) * Fintype.card E = Fintype.card V * q := by exact_mod_cast byEdge.symm.trans byPoint
  refine ⟨total', ?_, ?_, by linarith⟩
  · refine (eq_div_iff fun z => ?_).2 total'
    rw [z, mul_zero] at total'; norm_num at total'
  · rw [eq_div_iff P]; linarith

/-- A row of the table: the gap `g` and the numbers of corners, edges and faces. -/
def Row (p q g v e f : ℕ) : Prop :=
  360 - (q : ℝ) * (180 - 360 / p) = g ∧ (v : ℤ) - e + f = 2 ∧
  ∀ (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
    (S : ClosedSurface V E F), Even S p q →
    (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2 →
    (∀ x, gap S x = g) ∧ Fintype.card V = v ∧ Fintype.card E = e ∧ Fintype.card F = f

theorem row {p q g v e f : ℕ} (hp : 3 ≤ p) (g0 : g ≠ 0)
    (hg : 360 - (q : ℝ) * (180 - 360 / p) = g) (hv : v * g = 720) (he : 2 * e = q * v)
    (hf : p * f = q * v) (eu : (v : ℤ) - e + f = 2) : Row p q g v e f := by
  refine ⟨hg, eu, fun V E F _ _ _ _ _ S h euler => ?_⟩
  obtain ⟨a, -, c, d⟩ := numbers h hp euler
  have P : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [hg] at a
  have a' : Fintype.card V * g = 720 := by exact_mod_cast a
  have V' : Fintype.card V = v := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero g0) (a'.trans hv.symm)
  rw [V'] at c d
  refine ⟨fun x => (gap_even h x).trans hg, V', ?_, ?_⟩
  · have : (2 : ℝ) * Fintype.card E = q * v := by rw [d]; ring
    have : 2 * Fintype.card E = q * v := by exact_mod_cast this
    omega
  · have : (p : ℝ) * Fintype.card F = q * v := by rw [c]; field_simp
    have : p * Fintype.card F = q * v := by exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_left (by omega) (this.trans hf.symm)

end General

/-! ### The square ring -/

/-- An angle in degrees. -/
noncomputable def degrees (x : ℝ) : ℝ := x * (180 / π)

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The sixteen corners of the frame: one of the four directions, on the outside or not, at the top or
not. -/
abbrev Corner := Fin 4 × Bool × Bool

/-- The corner in space. The outer square has the side `2a`, the inner one `2b`, the height is `2h`. -/
noncomputable def point (a b h : ℝ) (c : Corner) : Space :=
  !₂[(if c.2.1 then a else b) * ![1, -1, -1, 1] c.1, (if c.2.1 then a else b) * ![1, 1, -1, -1] c.1,
    if c.2.2 then h else -h]

/-- The sixteen quadrangles of the frame: four walls outside, four walls inside, and the top and the
bottom, each of them cut into four trapezoids. The four corners are given in their order. -/
def quad (f : Fin 4 × Fin 4) : Fin 4 → Corner :=
  ![![(f.2, true, true), (f.2 + 1, true, true), (f.2 + 1, true, false), (f.2, true, false)],
    ![(f.2, false, true), (f.2 + 1, false, true), (f.2 + 1, false, false), (f.2, false, false)],
    ![(f.2, true, true), (f.2 + 1, true, true), (f.2 + 1, false, true), (f.2, false, true)],
    ![(f.2, true, false), (f.2 + 1, true, false), (f.2 + 1, false, false), (f.2, false, false)]] f.1

/-- The two triangles into which a diagonal cuts a quadrangle. -/
def tri (t : (Fin 4 × Fin 4) × Bool) : Fin 3 → Corner :=
  if t.2 then ![quad t.1 0, quad t.1 1, quad t.1 2] else ![quad t.1 0, quad t.1 2, quad t.1 3]

/-- The edges of the frame, as pairs of corners. -/
abbrev QuadEdge := {e : Sym2 Corner // ∃ f j, s(quad f j, quad f (j + 1)) = e}
abbrev TriEdge := {e : Sym2 Corner // ∃ t j, s(tri t j, tri t (j + 1)) = e}

/-- The angles of the quadrangles: the walls are rectangles, the trapezoids have the angles 45 at the
outer corners and 135 at the inner ones. -/
def value (f : Fin 4 × Fin 4) (j : Fin 4) : ℤ :=
  if f.1 = 0 ∨ f.1 = 1 then 90 else ![45, 45, 135, 135] j

/-- The product of the vectors from `y` to `x` and to `z`. -/
def dot (x y z : Space) : ℝ :=
  (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) + (x 2 - y 2) * (z 2 - y 2)

theorem angle_dot (x y z : Space) : ∠ x y z = arccos (dot x y z / √(dot x y x * dot z y z)) := by
  have ip (u w : Space) : inner ℝ (u -ᵥ y) (w -ᵥ y) = dot u y w := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, dot, mul_comm]
  have n (u : Space) : ‖u -ᵥ y‖ = √(dot u y u) := by
    rw [← ip, real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
  have pos : 0 ≤ dot x y x := by
    unfold dot
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, ip, n, n, sqrt_mul pos]

theorem angle_90 {x y z : Space} (h : dot x y z = 0) : degrees (∠ x y z) = 90 := by
  have := pi_ne_zero
  rw [angle_dot, h, zero_div, arccos_zero, degrees]; field_simp; norm_num

theorem angle_45 {x y z : Space} (h : 0 < dot x y z)
    (e : dot x y x * dot z y z = 2 * dot x y z ^ 2) : degrees (∠ x y z) = 45 := by
  have hπ := pi_pos
  have : dot x y z / √(dot x y x * dot z y z) = cos (π / 4) := by
    rw [e, sqrt_mul (by norm_num), sqrt_sq h.le, cos_pi_div_four]
    have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp; linarith
  rw [angle_dot, this, arccos_cos (by positivity) (by linarith), degrees]; field_simp; norm_num

theorem angle_135 {x y z : Space} (h : dot x y z < 0)
    (e : dot x y x * dot z y z = 2 * dot x y z ^ 2) : degrees (∠ x y z) = 135 := by
  have hπ := pi_pos
  have : dot x y z / √(dot x y x * dot z y z) = - cos (π / 4) := by
    rw [e, ← neg_sq, sqrt_mul (by norm_num), sqrt_sq (by linarith), cos_pi_div_four]
    have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have := h.ne
    field_simp; linarith
  rw [angle_dot, this, arccos_neg, arccos_cos (by positivity) (by linarith), degrees]
  field_simp; norm_num

section Ring
variable {a b h : ℝ}

/-- The angles of the quadrangles, computed from the points in space. -/
theorem quad_angle (hb : 0 < b) (hab : b < a) (f : Fin 4 × Fin 4) (j : Fin 4) :
    degrees (∠ (point a b h (quad f (j - 1))) (point a b h (quad f j)) (point a b h (quad f (j + 1)))) =
      value f j := by
  have d : 0 < a - b := by linarith
  have h1 : 0 < a * (a - b) := by nlinarith
  have h2 : 0 < b * (a - b) := by nlinarith
  obtain ⟨m, i⟩ := f
  fin_cases m
  · exact (angle_90 (by fin_cases i <;> fin_cases j <;> simp [dot, point, quad])).trans
      (by simp [value])
  · exact (angle_90 (by fin_cases i <;> fin_cases j <;> simp [dot, point, quad])).trans
      (by simp [value])
  all_goals
    fin_cases j
    · refine (angle_45 ?_ ?_).trans (by simp [value]) <;> fin_cases i <;>
        simp [dot, point, quad] <;> nlinarith
    · refine (angle_45 ?_ ?_).trans (by simp [value]) <;> fin_cases i <;>
        simp [dot, point, quad] <;> nlinarith
    · refine (angle_135 ?_ ?_).trans (by simp [value]) <;> fin_cases i <;>
        simp [dot, point, quad] <;> nlinarith
    · refine (angle_135 ?_ ?_).trans (by simp [value]) <;> fin_cases i <;>
        simp [dot, point, quad] <;> nlinarith

/-- The square ring as a closed surface, with its true angles in space. -/
noncomputable def ring (hb : 0 < b) (hab : b < a) (h : ℝ) :
    ClosedSurface Corner QuadEdge (Fin 4 × Fin 4) where
  k _ := 4
  three _ := by norm_num
  vertex x := quad x.1 x.2
  side x := ⟨s(quad x.1 x.2, quad x.1 (x.2 + 1)), x.1, x.2, rfl⟩
  two := by decide +kernel
  angle x := degrees (∠ (point a b h (quad x.1 (x.2 - 1))) (point a b h (quad x.1 x.2))
    (point a b h (quad x.1 (x.2 + 1))))
  sum f := by
    have s : ∀ f, ∑ j, value f j = 360 := by decide
    calc _ = ∑ j, (value f j : ℝ) := Finset.sum_congr rfl fun j _ => quad_angle hb hab f j
      _ = ((∑ j, value f j : ℤ) : ℝ) := by push_cast; rfl
      _ = _ := by rw [s]; norm_num

theorem point_ne (hb : 0 < b) (hab : b < a) (t : (Fin 4 × Fin 4) × Bool) :
    point a b h (tri t 0) ≠ point a b h (tri t 1) := by
  intro e
  have e0 := congrArg (fun x : Space => x 0) e
  have e1 := congrArg (fun x : Space => x 1) e
  have e2 := congrArg (fun x : Space => x 2) e
  obtain ⟨⟨m, i⟩, s⟩ := t
  revert e0 e1 e2
  clear e
  fin_cases m <;> fin_cases i <;> cases s <;> simp [point, tri, quad] <;> intros <;> linarith

/-- The square ring, cut into triangles. -/
noncomputable def cutRing (hb : 0 < b) (hab : b < a) (h : ℝ) :
    ClosedSurface Corner TriEdge ((Fin 4 × Fin 4) × Bool) where
  k _ := 3
  three _ := le_rfl
  vertex x := tri x.1 x.2
  side x := ⟨s(tri x.1 x.2, tri x.1 (x.2 + 1)), x.1, x.2, rfl⟩
  two := by decide +kernel
  angle x := degrees (∠ (point a b h (tri x.1 (x.2 + 2))) (point a b h (tri x.1 x.2))
    (point a b h (tri x.1 (x.2 + 1))))
  sum f := by
    have e := angle_add_angle_add_angle_eq_pi (point a b h (tri f 2)) (point_ne (h := h) hb hab f).symm
    have := pi_ne_zero
    rw [Fin.sum_univ_three]
    change degrees (∠ (point a b h (tri f 2)) (point a b h (tri f 0)) (point a b h (tri f 1))) +
      degrees (∠ (point a b h (tri f 0)) (point a b h (tri f 1)) (point a b h (tri f 2))) +
      degrees (∠ (point a b h (tri f 1)) (point a b h (tri f 2)) (point a b h (tri f 0))) = _
    have r : ∠ (point a b h (tri f 2)) (point a b h (tri f 0)) (point a b h (tri f 1)) +
      ∠ (point a b h (tri f 0)) (point a b h (tri f 1)) (point a b h (tri f 2)) +
      ∠ (point a b h (tri f 1)) (point a b h (tri f 2)) (point a b h (tri f 0)) = π := by
      rw [← e]
      simp only [EuclideanGeometry.angle_comm]
      ring
    simp only [degrees, ← add_mul, r]
    push_cast; field_simp; norm_num

theorem ring_gap (hb : 0 < b) (hab : b < a) (c : Corner) :
    gap (ring hb hab h) c = if c.2.1 then 90 else -90 := by
  have s : ∀ c : Corner, 360 - ∑ x : (_ : Fin 4 × Fin 4) × Fin 4,
      (if quad x.1 x.2 = c then value x.1 x.2 else 0) = if c.2.1 then 90 else -90 := by
    decide +kernel
  have s' := congrArg (Int.cast : ℤ → ℝ) (s c)
  push_cast at s'
  rw [← s', gap]
  refine congrArg (fun t : ℝ => 360 - t) (Finset.sum_congr rfl fun x _ => ?_)
  exact if_congr Iff.rfl (quad_angle hb hab x.1 x.2) rfl

end Ring

/-- The claim `m2`. -/
theorem certificate :
    -- the sum of all gaps, for every closed surface put together from polygons; `2E` is the sum of
    -- the numbers of corners of the faces
    (∀ (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
      (S : ClosedSurface V E F),
      ∑ f, S.k f = 2 * Fintype.card E ∧
      ∑ v, gap S v = 360 * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F) ∧
      ((Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2 → ∑ v, gap S v = 720)) ∧
    -- all faces with `p` corners and equal angles, and `q` at each point: the numbers `V`, `F`, `E`
    (∀ (p q : ℕ) (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
      (S : ClosedSurface V E F), 3 ≤ p → Even S p q →
      (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2 →
      (∀ v, gap S v = 360 - q * (180 - 360 / p)) ∧
      (Fintype.card V : ℝ) = 720 / (360 - q * (180 - 360 / p)) ∧
      (Fintype.card F : ℝ) = q * Fintype.card V / p ∧
      (Fintype.card E : ℝ) = q * Fintype.card V / 2) ∧
    -- the five rows of the table: `p`, `q`, the gap, corners, edges, faces
    (Row 3 3 180 4 6 4 ∧ Row 3 4 120 6 12 8 ∧ Row 4 3 90 8 12 6 ∧ Row 3 5 60 12 30 20 ∧
      Row 5 3 36 20 30 12) ∧
    -- the square ring of any size: eight outer corners with the gap 90, eight inner ones with -90
    (Fintype.card {c : Corner // c.2.1 = true} = 8 ∧ Fintype.card {c : Corner // c.2.1 = false} = 8 ∧
      ∀ (a b h : ℝ) (hb : 0 < b) (hab : b < a), 0 < h →
        Function.Injective (point a b h) ∧
        (∀ c, gap (ring hb hab h) c = if c.2.1 then 90 else -90) ∧
        ∑ c, gap (ring hb hab h) c = 0 ∧
        -- and cut into triangles
        ∑ c, gap (cutRing hb hab h) c = 0) ∧
    -- `V - E + F = 0` for the division into triangles, and for that into quadrangles
    (Fintype.card Corner = 16 ∧ Fintype.card TriEdge = 48 ∧
      Fintype.card ((Fin 4 × Fin 4) × Bool) = 32 ∧ (16 : ℤ) - 48 + 32 = 0 ∧
      Fintype.card QuadEdge = 32 ∧ Fintype.card (Fin 4 × Fin 4) = 16 ∧ (16 : ℤ) - 32 + 16 = 0) := by
  have t : Fintype.card TriEdge = 48 := by decide +kernel
  have u : Fintype.card QuadEdge = 32 := by decide +kernel
  have c1 : Fintype.card {c : Corner // c.2.1 = true} = 8 := by decide +kernel
  have c2 : Fintype.card {c : Corner // c.2.1 = false} = 8 := by decide +kernel
  have c3 : Fintype.card Corner = 16 := by decide +kernel
  have c4 : Fintype.card ((Fin 4 × Fin 4) × Bool) = 32 := by decide +kernel
  have c5 : Fintype.card (Fin 4 × Fin 4) = 16 := by decide +kernel
  refine ⟨fun V E F _ _ _ _ _ S => ⟨sides S, sum_gap S, fun e => ?_⟩,
    fun p q V E F _ _ _ _ _ S hp h e => ⟨gap_even h, (numbers h hp e).2⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨c1, c2, fun a b h hb hab hh => ⟨?_, ring_gap hb hab, ?_, ?_⟩⟩,
    c3, t, c4, by norm_num, u, c5, by norm_num⟩
  · have e' : (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F = 2 := by exact_mod_cast e
    rw [sum_gap, e']; norm_num
  · apply row <;> norm_num
  · apply row <;> norm_num
  · apply row <;> norm_num
  · apply row <;> norm_num
  · apply row <;> norm_num
  · rintro ⟨i, o, s⟩ ⟨j, o', s'⟩ e
    have e0 := congrArg (fun x : Space => x 0) e
    have e1 := congrArg (fun x : Space => x 1) e
    have e2 := congrArg (fun x : Space => x 2) e
    revert e0 e1 e2
    clear e
    cases o <;> cases o' <;> cases s <;> cases s' <;> fin_cases i <;> fin_cases j <;>
      simp [point] <;> intros <;> linarith
  · rw [sum_gap, c3, u, c5]; norm_num
  · rw [sum_gap, c3, t, c4]; norm_num

end Arche.Developments.ThreePentagons.Claim2
