import Arche.Lessons.Next.N10Shapes.Circles
import Arche.Lessons.Next.N10Shapes.Coins

/-!
# The midpoints of the arcs in any scale

`geo.shapes.arcs` for a triangle with the circumcentre `o` and the circumradius `R`, by the change of
scale that carries the circumcircle to the unit circle. `Radii.lean` and `Excentres.lean` use it.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Shared
open Complex ComplexConjugate Triangles.Centres Triangles.SquareRoots Circles
open scoped EuclideanGeometry

variable {a b c o i ja jb jc x y z w : ℂ} {R r ra rb rc : ℝ}

lemma angle_sim {k : ℂ} (hk : k ≠ 0) (m x y z : ℂ) :
    ∠ (k * x + m) (k * y + m) (k * z + m) = ∠ x y z := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_add_right_eq_sub, ← mul_sub]
  exact angle_mul_left hk _ _

/-- What `geo.shapes.arcs` says about the midpoint `m` of the arc from `b` to `c` without `a`, in a
form that does not depend on the scale. -/
structure ArcMid (a b c o i ja m : ℂ) (R : ℝ) : Prop where
  on_circle : dist m o = R
  bisects : Bisects a b c m
  mem : i ∈ line a m
  left : dist b m = dist i m
  right : dist c m = dist i m
  mid : m = (i + ja) / 2

/-- `geo.shapes.arcs` in the scale of a circle about `o` with the radius `R`. The three midpoints are
different, and seen from `o` the incentre is their sum. -/
lemma arc_mids (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hi : IsIncentre a b c i r)
    (ha : IsExcentre a b c ja ra) (hb : IsExcentre b c a jb rb) (hc : IsExcentre c a b jc rc) :
    ∃ ma mb mc, ArcMid a b c o i ja ma R ∧ ArcMid b c a o i jb mb R ∧ ArcMid c a b o i jc mc R ∧
      (ma ≠ mb ∧ mb ≠ mc ∧ mc ≠ ma) ∧ i - o = (ma - o) + (mb - o) + (mc - o) ∧
      (Perpendicular a ma mb mc ∧ Perpendicular b mb mc ma ∧ Perpendicular c mc ma mb) ∧
      dist i o < R := by
  have hR := C.pos T
  obtain ⟨k, m, hk, hkR, ho, h1, h2, h3⟩ := normalise T C
  have T' := T.sim m hk
  have hn : (0 : ℝ) < ‖k‖ := norm_pos_iff.2 hk
  have hi' := hi.sim m hk T
  obtain ⟨⟨⟨na, na', -⟩, ⟨nb, nb', -⟩, ⟨nc, nc', -⟩⟩, A⟩ :=
    arcs _ _ _ h1 h2 h3 T'.ne T'.rot.ne T'.rot.rot.ne
  obtain ⟨⟨⟨b1, b2, b3⟩, ⟨p1, p2, p3⟩, N, -, sum⟩, ⟨⟨la, ra', -⟩, ma⟩, u, v, w, hu, hv, hw,
    ⟨ea, eb, ec⟩, -⟩ := A _ _ _ _ _ _ _ na' nb' nc' hi' (ha.sim m hk T)
  obtain ⟨-, ⟨⟨lb, rb', -⟩, mb⟩, -⟩ := (arcs _ _ _ h2 h3 h1 T'.rot.ne T'.rot.rot.ne T'.ne).2
    _ _ _ _ _ _ _ nb' nc' na' hi'.rot (hb.sim m hk T.rot)
  obtain ⟨-, ⟨⟨lc, rc', -⟩, mc⟩, -⟩ := (arcs _ _ _ h3 h1 h2 T'.rot.rot.ne T'.ne T'.rot.ne).2
    _ _ _ _ _ _ _ nc' na' nb' hi'.rot.rot (hc.sim m hk T.rot.rot)
  -- every point is the image of a point in the first scale
  obtain ⟨xa, rfl⟩ : ∃ x, na = k * x + m := ⟨(na - m) / k, by field_simp; ring⟩
  obtain ⟨xb, rfl⟩ : ∃ x, nb = k * x + m := ⟨(nb - m) / k, by field_simp; ring⟩
  obtain ⟨xc, rfl⟩ : ∃ x, nc = k * x + m := ⟨(nc - m) / k, by field_simp; ring⟩
  have back : ∀ {x y z t : ℂ}, dist (k*x+m) (k*y+m) = dist (k*z+m) (k*t+m) →
      dist x y = dist z t := by
    intro x y z t e
    rw [dist_sim, dist_sim] at e
    exact mul_left_cancel₀ hn.ne' e
  have circ : ∀ {x : ℂ}, ‖k * x + m‖ = 1 → dist x o = R := by
    intro x h
    have : ‖k‖ * dist x o = 1 := by rw [← dist_sim k m, ho, dist_zero_right, h]
    rw [hkR] at this; field_simp at this; exact this
  have bis : ∀ {x y z t : ℂ}, Bisects (k*x+m) (k*y+m) (k*z+m) (k*t+m) → Bisects x y z t := by
    rintro x y z t ⟨⟨s, s', hs, hs', h⟩, g⟩
    refine ⟨⟨s, s', hs, hs', mul_left_cancel₀ hk (by linear_combination h)⟩, ?_⟩
    rwa [angle_sim hk, angle_sim hk] at g
  have half : ∀ {x y z : ℂ}, k*x+m = ((k*y+m) + (k*z+m)) / 2 → x = (y + z) / 2 := by
    intro x y z h
    exact mul_left_cancel₀ hk (by linear_combination h)
  have perp : ∀ {x y z t : ℂ}, Perpendicular (k*x+m) (k*y+m) (k*z+m) (k*t+m) →
      Perpendicular x y z t := by
    intro x y z t h
    have e : (k*x+m - (k*y+m)) * conj (k*z+m - (k*t+m)) =
        (normSq k : ℂ) * ((x - y) * conj (z - t)) := by
      rw [← mul_conj]; simp only [map_sub, map_add, map_mul]; ring
    rw [Perpendicular, e, re_ofReal_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (normSq_pos.2 hk).ne'
  have norm3 : ‖k * xa + m‖ = 1 ∧ ‖k * xb + m‖ = 1 ∧ ‖k * xc + m‖ = 1 := by
    have : ∀ {a b c n : ℂ}, IsArcMid a b c n → ‖n‖ = 1 := by
      rintro a b c n ⟨_, _, _, _, _, _, rfl⟩; exact norm_e _
    exact ⟨this na', this nb', this nc'⟩
  refine ⟨xa, xb, xc,
    ⟨circ norm3.1, bis b1, incentre_on_bisector T (bis b1) hi, back la, back ra', half ma⟩,
    ⟨circ norm3.2.1, bis b2, incentre_on_bisector T.rot (bis b2) hi.rot, back lb, back rb', half mb⟩,
    ⟨circ norm3.2.2, bis b3, incentre_on_bisector T.rot.rot (bis b3) hi.rot.rot, back lc, back rc',
      half mc⟩,
    ⟨fun h => N.ne (by rw [h]), fun h => N.rot.ne (by rw [h]), fun h => N.rot.rot.ne (by rw [h])⟩,
    mul_left_cancel₀ hk (by linear_combination sum + 2 * ho), ⟨perp p1, perp p2, perp p3⟩, ?_⟩
  have h := inside_lt h1 h2 h3 T'.ne hi'.1
  have e : ‖k * i + m‖ = dist i o / R := by
    rw [← dist_zero_right, ← ho, dist_sim, hkR]; ring
  rw [e, div_pow, div_lt_one (by positivity)] at h
  exact lt_of_pow_lt_pow_left₀ 2 hR.le h

/-- The excentres exist. -/
lemma exists_excentre (T : Triangle a b c) : ∃ j s, IsExcentre a b c j s :=
  ⟨_, _, (excentre_iff T _ _).2 ⟨rfl, rfl⟩⟩

end Arche.Lessons.Next.N10Shapes.Shared
