import Arche.Lessons.Triangles.CentresExist
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! `geo.triangles.square-roots.proof`: one signed distance for all three sides. -/

noncomputable section
namespace Arche.Lessons.Triangles.SquareRoots
open Complex ComplexConjugate Centres

lemma conj_unit {u : ℂ} (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, h]; simp

lemma unit_ne {u : ℂ} (h : ‖u‖ = 1) : u ≠ 0 := by rintro rfl; simp at h

lemma conj_inv {u : ℂ} (h : ‖u‖ = 1) : conj u = u⁻¹ :=
  eq_inv_of_mul_eq_one_right (conj_unit h)

/-- `f_a (z) = (z + b c z̄ - b - c) / (2 v w)` with `b = v²`, `c = w²`. -/
def f (v w z : ℂ) : ℂ := (z + v^2 * w^2 * conj z - v^2 - w^2) / (2 * v * w)

/-- Step 1, the form of `f_a`: it is `Re (z (vw)‾)` minus the real number `(b+c)/(2vw)`. -/
lemma f_form {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (z : ℂ) :
    f v w z = (((z * conj (v * w)).re - (v * conj w).re : ℝ) : ℂ) := by
  have v0 := unit_ne hv
  have w0 := unit_ne hw
  rw [ofReal_sub, re_eq_add_conj, re_eq_add_conj, f]
  simp only [map_mul, map_inv₀, inv_inv, conj_inv hv, conj_inv hw]
  field_simp; ring

/-- Step 1: the real number `f_a (z)`. -/
def g (v w z : ℂ) : ℝ := (z * conj (v * w)).re - (v * conj w).re

lemma f_eq_g {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (z : ℂ) : f v w z = (g v w z : ℂ) :=
  f_form hv hw z

lemma g_affine (v w p q : ℂ) (s t : ℝ) (h : s + t = 1) :
    g v w (s * p + t * q) = s * g v w p + t * g v w q := by
  obtain rfl : s = 1 - t := by linarith
  simp [g]; ring

lemma g_symm (v w z : ℂ) : g v w z = g w v z := by simp [g]; ring

/-- `f_a` vanishes at `b` and `c`. -/
lemma g_left {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : g v w (v^2) = 0 := by
  have : (g v w (v^2) : ℂ) = 0 := by
    rw [← f_eq_g hv hw, f, map_pow]
    have e := conj_unit hv
    rw [div_eq_zero_iff]; left
    linear_combination (w^2 * (v * conj v + 1)) * e
  exact_mod_cast this

lemma g_right {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : g v w (w^2) = 0 := by
  rw [g_symm, g_left hw hv]

/-- The line on which `f_a` is zero is the line `bc`. -/
lemma line_eq {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : v^2 ≠ w^2) (z : ℂ) :
    z ∈ line (v^2) (w^2) ↔ g v w z = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    have := g_affine v w (v^2) (w^2) (1 - t) t (by ring)
    rw [g_left hv hw, g_right hv hw] at this
    rw [show v^2 + t * (w^2 - v^2) = ((1 - t : ℝ) : ℂ) * v^2 + t * w^2 by push_cast; ring, this]
    ring
  · intro hz
    -- the vectors `z - b` and `c - b` are both perpendicular to `vw`
    rw [mem_line h]
    have e : ‖v * w‖ = 1 := by rw [norm_mul, hv, hw, one_mul]
    have e' : (v*w).re^2 + (v*w).im^2 = 1 := by
      have := congrArg (· ^ 2) e
      simp only [Complex.sq_norm, normSq_apply] at this
      linear_combination this
    have h1 : ((z - v^2) * conj (v * w)).re = 0 := by
      have := g_left hv hw
      rw [sub_mul, sub_re]; unfold g at *; linarith
    have h2 : ((w^2 - v^2) * conj (v * w)).re = 0 := by
      have := g_left hv hw
      have := g_right hv hw
      rw [sub_mul, sub_re]; unfold g at *; linarith
    rw [mul_re, conj_re, conj_im] at h1 h2
    unfold det
    generalize v * w = x at *
    linear_combination (-((w^2 - v^2).re * (z - v^2).im - (w^2 - v^2).im * (z - v^2).re)) * e' +
      (x.re * (z - v^2).im - x.im * (z - v^2).re) * h2 -
      (x.re * (w^2 - v^2).im - x.im * (w^2 - v^2).re) * h1

/-- Step 1: `|f_a (z)|` is the distance of `z` from the line `bc`. -/
theorem lineDist_g {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : v^2 ≠ w^2) (z : ℂ) :
    lineDist z (v^2) (w^2) = |g v w z| := by
  have e : ‖v * w‖ = 1 := by rw [norm_mul, hv, hw, one_mul]
  have hL : line (v^2) (w^2) = {x | (x * conj (v * w)).re = (v * conj w).re} := by
    ext x; rw [line_eq hv hw h, Set.mem_ofPred, g, sub_eq_zero]
  rw [lineDist, hL, infDist_level e]; rfl

/-- Step 1: `f_a` tells the two sides of the line `bc`. -/
lemma side_g {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : v^2 ≠ w^2) (p q : ℂ) :
    (SameSide (line (v^2) (w^2)) p q ↔ 0 < g v w p * g v w q) ∧
    (OppSide (line (v^2) (w^2)) p q ↔ g v w p * g v w q < 0) :=
  side_iff (line_eq hv hw h) (g_affine v w) p q

def P (u v w : ℂ) : ℂ := -(u*v + v*w + w*u)
def q (u v w : ℂ) : ℂ := (u+v)*(v+w)*(w+u)/(u*v*w)

section
variable {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
include hu hv hw

/-- Step 2: the conjugate of `p`. -/
lemma conj_P : conj (P u v w) = -(u+v+w)/(u*v*w) := by
  have := unit_ne hu; have := unit_ne hv; have := unit_ne hw
  simp only [P, map_neg, map_add, map_mul, conj_inv hu, conj_inv hv, conj_inv hw]
  field_simp; ring

/-- Step 2: `|p| = |u+v+w|`. -/
lemma norm_P : ‖P u v w‖ = ‖u+v+w‖ := by
  rw [← norm_conj, conj_P hu hv hw, norm_div, norm_neg, norm_mul, norm_mul, hu, hv, hw]; simp

/-- Step 2: `|p|² = 1 + q`; in particular `q` is real. -/
lemma sq_P : ((‖P u v w‖^2 : ℝ) : ℂ) = 1 + q u v w := by
  have := unit_ne hu; have := unit_ne hv; have := unit_ne hw
  have id : (u+v+w)*(u*v+v*w+w*u) = (u+v)*(v+w)*(w+u) + u*v*w := by ring
  rw [← normSq_eq_norm_sq, ← mul_conj, conj_P hu hv hw, P, q]
  field_simp; linear_combination id

/-- The real number `q`. -/
lemma q_real : ∃ s : ℝ, q u v w = s ∧ ‖P u v w‖^2 = 1 + s := by
  refine ⟨‖P u v w‖^2 - 1, ?_, by ring⟩
  have := sq_P hu hv hw
  push_cast at this ⊢; linear_combination -this

/-- Step 2: `f_a (p) = -q/2`. -/
lemma g_P {s : ℝ} (hs : q u v w = s) : g v w (P u v w) = -s/2 := by
  have := unit_ne hu; have := unit_ne hv; have := unit_ne hw
  have k : P u v w + v^2*w^2*conj (P u v w) - v^2 - w^2 = -((v+w)*(u+v)*(u+w))/u := by
    rw [conj_P hu hv hw, P]; field_simp; ring
  have : (g v w (P u v w) : ℂ) = ((-s/2 : ℝ) : ℂ) := by
    rw [← f_eq_g hv hw, f, k]; push_cast; rw [← hs, q]; field_simp; ring
  exact_mod_cast this

/-- Step 2: all three values are `-q/2`. -/
lemma g_all {s : ℝ} (hs : q u v w = s) : g v w (P u v w) = -s/2 ∧ g w u (P u v w) = -s/2 ∧
    g u v (P u v w) = -s/2 := by
  refine ⟨g_P hu hv hw hs, ?_, ?_⟩
  · have := g_P hv hw hu (s := s) (by rw [← hs, q, q]; congr 1 <;> ring)
    rwa [show P v w u = P u v w by unfold P; ring] at this
  · have := g_P hw hu hv (s := s) (by rw [← hs, q, q]; congr 1 <;> ring)
    rwa [show P w u v = P u v w by unfold P; ring] at this

variable (h1 : u^2 ≠ v^2) (h2 : v^2 ≠ w^2) (h3 : w^2 ≠ u^2)
include h1 h2 h3

/-- Step 3: the point `p` has the distance `|q|/2` from all three side lines. -/
lemma equidistant_P {s : ℝ} (hs : q u v w = s) :
    Equidistant (u^2) (v^2) (w^2) (P u v w) (|s|/2) := by
  obtain ⟨a, b, c⟩ := g_all hu hv hw hs
  refine ⟨?_, ?_, ?_⟩
  · rw [lineDist_g hv hw h2, a, abs_div, abs_neg]; norm_num
  · rw [lineDist_g hw hu h3, b, abs_div, abs_neg]; norm_num
  · rw [lineDist_g hu hv h1, c, abs_div, abs_neg]; norm_num

omit hv hw h1 h3 in
/-- Step 3: the change of the sign of `u` changes `p`. -/
lemma P_flip : P (-u) v w ≠ P u v w := by
  intro h
  have : 2*u*(v+w) = 0 := by unfold P at h; linear_combination h
  have hvw : v + w = 0 := by simpa [unit_ne hu] using this
  exact h2 (by linear_combination (v-w)*hvw)

/-- Step 3: the points `p` for the different signs are exactly the points with equal distances
from the side lines, that is, the incentre and the three excentres. -/
theorem four_signs (T : Triangle (u^2) (v^2) (w^2)) :
    {p | ∃ s, Equidistant (u^2) (v^2) (w^2) p s} =
      {P u v w, P (-u) v w, P u (-v) w, P u v (-w)} := by
  have nu : ‖-u‖ = 1 := by rwa [norm_neg]
  have nv : ‖-v‖ = 1 := by rwa [norm_neg]
  have nw : ‖-w‖ = 1 := by rwa [norm_neg]
  have r1 : ∀ x y z, P x y z = P y z x := by intros; unfold P; ring
  have eq : ∀ {x y z : ℂ}, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → x^2 = u^2 → y^2 = v^2 → z^2 = w^2 →
      ∃ s, Equidistant (u^2) (v^2) (w^2) (P x y z) s := by
    intro x y z hx hy hz ex ey ez
    obtain ⟨s, hs, -⟩ := q_real hx hy hz
    have := equidistant_P hx hy hz (by rwa [ex, ey]) (by rwa [ey, ez]) (by rwa [ez, ex]) hs
    rw [ex, ey, ez] at this
    exact ⟨_, this⟩
  have d1 : P u v w ≠ P (-u) v w := (P_flip hu h2).symm
  have d2 : P u v w ≠ P u (-v) w := by
    rw [r1 u v w, r1 u (-v) w]; exact (P_flip hv h3).symm
  have d3 : P u v w ≠ P u v (-w) := by
    rw [← r1 w u v, ← r1 (-w) u v]; exact (P_flip hw h1).symm
  have aux : ∀ {x y z : ℂ}, ‖x‖ = 1 → y^2 ≠ z^2 → x * (y - z) ≠ 0 := by
    intro x y z hx hyz h
    exact hyz (by linear_combination (y + z) * (mul_eq_zero.1 h).resolve_left (unit_ne hx))
  have d4 : P (-u) v w ≠ P u (-v) w := by
    intro h; apply aux hw h1; unfold P at h; linear_combination h / 2
  have d5 : P (-u) v w ≠ P u v (-w) := by
    intro h; apply aux hv h3.symm; unfold P at h; linear_combination h / 2
  have d6 : P u (-v) w ≠ P u v (-w) := by
    intro h; apply aux hu h2; unfold P at h; linear_combination h / 2
  obtain ⟨i, ia, ib, ic, _, _, _, _, -, -, -, -, -, hset, hcard⟩ := four_centres T
  rw [← hset] at hcard
  symm
  apply Set.eq_of_subset_of_ncard_le
  · rintro p (rfl | rfl | rfl | rfl)
    · exact eq hu hv hw rfl rfl rfl
    · exact eq nu hv hw (neg_sq u) rfl rfl
    · exact eq hu nv hw rfl (neg_sq v) rfl
    · exact eq hu hv nw rfl rfl (neg_sq w)
  · rw [hcard, Set.ncard_insert_of_notMem (by simp [d1, d2, d3]),
      Set.ncard_insert_of_notMem (by simp [d4, d5]), Set.ncard_pair d6]
  · rw [hset]; exact Set.toFinite _

omit hu hv hw h1 h2 h3 in
/-- Step 4: the inside of the triangle is inside the unit circle. -/
lemma inside_lt {a b c p : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a ≠ b)
    (hp : Inside a b c p) : ‖p‖^2 < 1 := by
  obtain ⟨x, y, z, hx, hy, hz, hs, rfl⟩ := hp
  have n : ∀ {t : ℂ}, ‖t‖ = 1 → t.re^2 + t.im^2 = 1 := by
    intro t ht
    have := Complex.sq_norm t
    rw [ht, normSq_apply] at this; linarith
  have hd : 0 < dist a b := dist_pos.2 h
  have e1 := dist_sq a b
  have e2 := dist_sq b c
  have e3 := dist_sq c a
  have key : ‖(x * a + y * b + z * c : ℂ)‖^2 =
      1 - x*y*dist a b^2 - y*z*dist b c^2 - z*x*dist c a^2 := by
    rw [Complex.sq_norm, normSq_apply, e1, e2, e3]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul]
    obtain rfl : x = 1 - y - z := by linarith
    linear_combination (1 - y - z) * n ha + y * n hb + z * n hc
  rw [key]
  have : 0 < x*y*dist a b^2 := by positivity
  have : 0 ≤ y*z*dist b c^2 := by positivity
  have : 0 ≤ z*x*dist c a^2 := by positivity
  linarith

/-- Step 4: if `p` is the incentre, then `q < 0`, `r = -q/2` and `|i|² = 1 - 2r`. -/
lemma step4 {r s : ℝ} (hs : q u v w = s)
    (hi : IsIncentre (u^2) (v^2) (w^2) (P u v w) r) :
    s < 0 ∧ r = -s/2 ∧ ‖P u v w‖^2 = 1 - 2*r := by
  obtain ⟨s', hs', hn⟩ := q_real hu hv hw
  obtain rfl : s = s' := by rw [hs] at hs'; exact_mod_cast hs'
  have sq : ∀ {t : ℂ}, ‖t‖ = 1 → ‖t^2‖ = 1 := fun ht => by rw [norm_pow, ht, one_pow]
  have hlt := inside_lt (sq hu) (sq hv) (sq hw) h1 hi.1
  have hneg : s < 0 := by linarith
  have hr : r = -s/2 := by
    rw [← hi.2.1, (equidistant_P hu hv hw h1 h2 h3 hs).1, abs_of_neg hneg]
  exact ⟨hneg, hr, by rw [hn, hr]; ring⟩

/-- Step 5: if `-(uv+vw+wu)` is the incentre, then `uv+wu-vw` is the excentre opposite `a`, its
radius is `q'/2`, and the square of its absolute value is `1 + q'`. -/
lemma step5 (T : Triangle (u^2) (v^2) (w^2)) {r : ℝ}
    (hi : IsIncentre (u^2) (v^2) (w^2) (P u v w) r) :
    ∃ s : ℝ, IsExcentre (u^2) (v^2) (w^2) (P (-u) v w) (s/2) ∧ ‖P (-u) v w‖^2 = 1 + s := by
  have nu : ‖-u‖ = 1 := by rwa [norm_neg]
  obtain ⟨s, hs, -⟩ := q_real hu hv hw
  obtain ⟨s', hs', hn⟩ := q_real nu hv hw
  obtain ⟨hneg, -, -⟩ := step4 hu hv hw h1 h2 h3 hs hi
  -- `f_a`, `f_b`, `f_c` at `i` are positive
  obtain ⟨ia, ib, ic⟩ := g_all hu hv hw hs
  -- the sign of `u` occurs in `f_b` and `f_c` but not in `f_a`
  obtain ⟨ja, jb, jc⟩ := g_all nu hv hw hs'
  have fl : ∀ x z, g x (-u) z = - g x u z := by intros; simp [g]; ring
  have fl' : ∀ x z, g (-u) x z = - g u x z := by intros; simp [g]; ring
  rw [fl] at jb; rw [fl'] at jc
  -- the vertices are on the same side as `i`
  have S1 := det_rot (u^2) (v^2) (w^2)
  have S2 := det_rot (w^2) (u^2) (v^2)
  obtain ⟨p1, p2, p3⟩ := (inside_iff T _).1 hi.1
  have va : 0 < g v w (u^2) := by
    have := (side_g hv hw h2 _ _).1.1 ((sameSide_iff h2 (P u v w) (u^2)).2 (by rwa [S1]))
    exact pos_of_mul_pos_right this (by rw [ia]; linarith)
  have vb : 0 < g w u (v^2) := by
    have := (side_g hw hu h3 _ _).1.1 ((sameSide_iff h3 (P u v w) (v^2)).2 (by rwa [← S2]))
    exact pos_of_mul_pos_right this (by rw [ib]; linarith)
  have vc : 0 < g u v (w^2) := by
    have := (side_g hu hv h1 _ _).1.1 ((sameSide_iff h1 (P u v w) (w^2)).2 p3)
    exact pos_of_mul_pos_right this (by rw [ic]; linarith)
  have E := equidistant_P nu hv hw (by rwa [neg_sq]) h2 (by rwa [neg_sq]) hs'
  rw [neg_sq] at E
  have hne : s' ≠ 0 := by
    rintro rfl
    rw [q, ofReal_zero, div_eq_zero_iff, or_iff_left (mul_ne_zero (mul_ne_zero (unit_ne nu)
      (unit_ne hv)) (unit_ne hw)), mul_eq_zero, mul_eq_zero] at hs'
    rcases hs' with (h | h) | h
    · exact h1 (by linear_combination (-(u + v)) * h)
    · exact h2 (by linear_combination (v - w) * h)
    · exact h3 (by linear_combination (w + u) * h)
  have hpos : 0 < s' := by
    by_contra hc
    have hs0 : s' < 0 := lt_of_le_of_ne (not_lt.1 hc) hne
    refine not_beyond T E ?_ ?_ ?_
    · rw [← S1, ← sameSide_iff h2, (side_g hv hw h2 _ _).1, ja]
      exact mul_pos (by linarith) va
    · rw [S2, ← oppSide_iff h3, (side_g hw hu h3 _ _).2]
      exact mul_neg_of_neg_of_pos (by linarith) vb
    · rw [← oppSide_iff h1, (side_g hu hv h1 _ _).2]
      exact mul_neg_of_neg_of_pos (by linarith) vc
  rw [abs_of_pos hpos] at E
  refine ⟨s', ⟨?_, ?_, ?_, E⟩, hn⟩
  · rw [(side_g hv hw h2 _ _).2, ja]
    exact mul_neg_of_neg_of_pos (by linarith) va
  · rw [(side_g hw hu h3 _ _).1]
    exact mul_pos (by linarith) vb
  · rw [(side_g hu hv h1 _ _).1]
    exact mul_pos (by linarith) vc

end

/-- Three different points of the unit circle are not on one line. -/
lemma unit_triangle {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : Triangle a b c := by
  rw [triangle_iff]
  intro h
  obtain ⟨t, rfl⟩ := (mem_line h1).2 h
  have n : ∀ {z : ℂ}, ‖z‖ = 1 → z.re^2 + z.im^2 = 1 := by
    intro z hz
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this; linarith
  have e := n hc
  have hd : 0 < dist a b ^ 2 := by have := dist_pos.2 h1; positivity
  have k : t * (t - 1) * dist a b ^ 2 = 0 := by
    rw [dist_sq]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im] at e
    linear_combination e - (1 - t) * n ha - t * n hb
  rcases mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_right hd.ne') with h | h
  · exact h3 (by simp [h])
  · exact h2 (by rw [sub_eq_zero.1 h]; simp)

/-- `geo.triangles.square-roots.proof`. Three different points of the unit circle are the vertices
of a triangle with the circumcentre `0` and the circumradius `1`; it has an incentre and three
excentres; and for these there are roots `u`, `v`, `w` with (a), (b), (c), for all three
excentres. -/
theorem square_roots (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Triangle a b c ∧ (∀ o R, IsCircumcircle a b c o R ↔ o = 0 ∧ R = 1) ∧
    (∃ i ia ib ic r ra rb rc, IsIncentre a b c i r ∧ IsExcentre a b c ia ra ∧
      IsExcentre b c a ib rb ∧ IsExcentre c a b ic rc) ∧
    ∀ i ia ib ic r ra rb rc, IsIncentre a b c i r → IsExcentre a b c ia ra →
      IsExcentre b c a ib rb → IsExcentre c a b ic rc →
      ∃ u v w : ℂ, u^2 = a ∧ v^2 = b ∧ w^2 = c ∧
        (i = -(u*v + v*w + w*u) ∧ ia = u*v + w*u - v*w ∧ ib = v*w + u*v - w*u ∧
          ic = w*u + v*w - u*v) ∧
        (‖i‖ = ‖u + v + w‖ ∧ ‖i‖^2 = 1 - 2*r) ∧
        (‖ia‖ = ‖-u + v + w‖ ∧ ‖ia‖^2 = 1 + 2*ra) ∧
        (‖ib‖ = ‖u - v + w‖ ∧ ‖ib‖^2 = 1 + 2*rb) ∧
        (‖ic‖ = ‖u + v - w‖ ∧ ‖ic‖^2 = 1 + 2*rc) := by
  have T := unit_triangle ha hb hc hab hbc hca
  have C : IsCircumcircle a b c 0 1 := by simp [IsCircumcircle, ha, hb, hc]
  refine ⟨T, fun o R => ⟨fun h => h.unique T C, fun h => by rw [h.1, h.2]; exact C⟩, ?_, ?_⟩
  · obtain ⟨i, ia, ib, ic, r, ra, rb, rc, h1, h2, h3, h4, -⟩ := four_centres T
    exact ⟨i, ia, ib, ic, r, ra, rb, rc, (h1 _ _).2 ⟨rfl, rfl⟩, (h2 _ _).2 ⟨rfl, rfl⟩,
      (h3 _ _).2 ⟨rfl, rfl⟩, (h4 _ _).2 ⟨rfl, rfl⟩⟩
  intro i ia ib ic r ra rb rc hi hia hib hic
  have root : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℂ, x^2 = z ∧ ‖x‖ = 1 := by
    intro z hz
    obtain ⟨x, hx⟩ : ∃ x : ℂ, x^2 = z :=
      ⟨z ^ ((2:ℕ) : ℂ)⁻¹, Complex.cpow_nat_inv_pow z two_ne_zero⟩
    refine ⟨x, hx, ?_⟩
    rw [← hx, norm_pow] at hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hz
  -- Step 3 and the start of step 4: choose the signs so that `p = i`
  obtain ⟨u, v, w, hu, hv, hw, rfl, rfl, rfl, rfl⟩ : ∃ u v w : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      u^2 = a ∧ v^2 = b ∧ w^2 = c ∧ P u v w = i := by
    obtain ⟨u, rfl, hu⟩ := root a ha
    obtain ⟨v, rfl, hv⟩ := root b hb
    obtain ⟨w, rfl, hw⟩ := root c hc
    have m : i ∈ {p | ∃ s, Equidistant (u^2) (v^2) (w^2) p s} := ⟨r, hi.2⟩
    rw [four_signs hu hv hw hab hbc hca T] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨u, v, w, hu, hv, hw, rfl, rfl, rfl, rfl⟩
    · exact ⟨-u, v, w, by rwa [norm_neg], hv, hw, neg_sq u, rfl, rfl, rfl⟩
    · exact ⟨u, -v, w, hu, by rwa [norm_neg], hw, rfl, neg_sq v, rfl, rfl⟩
    · exact ⟨u, v, -w, hu, hv, by rwa [norm_neg], rfl, rfl, neg_sq w, rfl⟩
  obtain ⟨s, hs, -⟩ := q_real hu hv hw
  have r1 : ∀ x y z, P x y z = P y z x := by intros; unfold P; ring
  obtain ⟨sa, ea, na⟩ := step5 hu hv hw hab hbc hca T hi
  obtain ⟨sb, eb, nb⟩ := step5 hv hw hu hbc hca hab T.rot (by rw [← r1]; exact hi.rot)
  obtain ⟨sc, ec, nc⟩ := step5 hw hu hv hca hab hbc T.rot.rot (by rw [r1]; exact hi.rot.rot)
  obtain ⟨rfl, rfl⟩ := hia.unique T ea
  obtain ⟨rfl, rfl⟩ := hib.unique T.rot eb
  obtain ⟨rfl, rfl⟩ := hic.unique T.rot.rot ec
  refine ⟨u, v, w, rfl, rfl, rfl, ⟨rfl, ?_, ?_, ?_⟩, ⟨norm_P hu hv hw,
    (step4 hu hv hw hab hbc hca hs hi).2.2⟩, ⟨norm_P (by rwa [norm_neg]) hv hw, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · unfold P; ring
  · unfold P; ring
  · unfold P; ring
  · rw [na]; ring
  · rw [norm_P (by rwa [norm_neg]) hw hu]; congr 1; ring
  · rw [nb]; ring
  · rw [norm_P (by rwa [norm_neg]) hu hv]; congr 1; ring
  · rw [nc]; ring

end Arche.Lessons.Triangles.SquareRoots
