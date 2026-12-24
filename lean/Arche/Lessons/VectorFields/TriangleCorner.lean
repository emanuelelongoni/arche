import Arche.Lessons.VectorFields.Rotation
import Arche.Lessons.VectorFields.SelfIntersection

/-! Plane geometry at a corner of a triangle, for `top.intersections.poincare-hopf.proof`: the arc
of radius `r` around a corner, and the centre of the inscribed circle. -/

open Set Complex
open scoped Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.TriangleCorner
open Rotation SelfIntersection

lemma cross_norm (u v : ℂ) : cross u v ≤ ‖u‖ * ‖v‖ := by
  rw [cross_im, ← Complex.norm_conj u, ← norm_mul]
  exact Complex.im_le_norm _

/-- The scalar product. -/
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

lemma dot_re (u v : ℂ) : dot u v = (conj u * v).re := by simp [dot]

lemma dot_norm (u v : ℂ) : dot u v ≤ ‖u‖ * ‖v‖ := by
  rw [dot_re, ← Complex.norm_conj u, ← norm_mul]
  exact Complex.re_le_norm _

lemma dot_self (u : ℂ) : dot u u = ‖u‖ * ‖u‖ := by
  rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply, dot]

lemma dot_cross (u v : ℂ) : dot u v ^ 2 + cross u v ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, dot,
    cross]
  ring

lemma mem_hull {p q q' x : ℂ} : x ∈ convexHull ℝ {p, q, q'} ↔
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = p + a * (q - p) + b * (q' - p) := by
  constructor
  · intro h
    rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at h
    obtain ⟨_, rfl, y, ⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, rfl⟩ := h
    refine ⟨d * a, d * b, by positivity, by positivity, ?_, ?_⟩
    · rw [← mul_add, hab]; linarith
    · have e1 : (c : ℂ) = 1 - d := by exact_mod_cast (by linarith : c = 1 - d)
      have e2 : (a : ℂ) = 1 - b := by exact_mod_cast (by linarith : a = 1 - b)
      simp only [real_smul]; push_cast; rw [e1, e2]; ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have cv := convex_convexHull ℝ ({p, q, q'} : Set ℂ)
    have m (y : ℂ) (hy : y ∈ ({p, q, q'} : Set ℂ)) := subset_convexHull ℝ _ hy
    have := cv.sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b]) (z := ![p, q, q'])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; fin_cases i <;> exact m _ (by simp))
    convert this using 1
    simp [Fin.sum_univ_three]
    ring

/-- The angle of the triangle at `p`, from the side to `q` counterclockwise to the side to `q'`. -/
def angle (p q q' : ℂ) : ℝ := arg ((q' - p) / (q - p))

/-- The point of the circle of radius `r` around `p` at the angle `t` from the side to `q`. -/
def arc (p q : ℂ) (r t : ℝ) : ℂ := p + r * ((q - p) / ‖q - p‖) * exp (t * I)

section
variable {p q q' : ℂ} (K : 0 < cross (q - p) (q' - p))
include K

lemma sides_ne : q - p ≠ 0 ∧ q' - p ≠ 0 := by
  constructor <;> intro h <;> simp [cross, h] at K

lemma ratio_im : 0 < ((q' - p) / (q - p)).im := by
  have h := (sides_ne K).1
  rw [Complex.div_im, ← sub_div]
  exact div_pos (by unfold cross at K; linarith) (Complex.normSq_pos.mpr h)

lemma angle_pos : 0 < angle p q q' ∧ angle p q q' < π := by
  have im := ratio_im K
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr im.le)
    fun e => im.ne' (Complex.arg_eq_zero_iff.mp e.symm).2, Complex.arg_lt_pi_iff.mpr (.inr im.ne')⟩

omit K in
lemma arc_start (r : ℝ) : arc p q r 0 = p + (r / ‖q - p‖ : ℝ) * (q - p) := by
  simp [arc]; ring

lemma arc_end (r : ℝ) : arc p q r (angle p q q') = p + (r / ‖q' - p‖ : ℝ) * (q' - p) := by
  obtain ⟨h, h'⟩ := sides_ne K
  have e := Complex.norm_mul_exp_arg_mul_I ((q' - p) / (q - p))
  have n1 : (‖q - p‖ : ℂ) ≠ 0 := by simpa using h
  have n2 : (‖q' - p‖ : ℂ) ≠ 0 := by simpa using h'
  rw [norm_div] at e
  have e' : exp (angle p q q' * I) = (q' - p) / (q - p) * (‖q - p‖ / ‖q' - p‖) := by
    rw [← e, angle]; push_cast; field_simp
  rw [arc, e']; push_cast; field_simp

lemma arc_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖arc p q r t - p‖ = r := by
  have h := norm_ne_zero_iff.mpr (sides_ne K).1
  rw [arc, add_sub_cancel_left, norm_mul, norm_mul, norm_div, norm_real, norm_real, norm_norm,
    div_self h, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hr]
  ring

omit K in
/-- The coordinates of a point of the cone at `p`, compared with its distance. -/
lemma cone_small {a b : ℝ} {x : ℂ} (hx : x = p + a * (q - p) + b * (q' - p)) :
    (a + b) * cross (q - p) (q' - p) ≤ ‖q' - q‖ * ‖x - p‖ := by
  have := cross_norm (q' - q) (-(x - p))
  rw [norm_neg] at this
  refine le_trans (le_of_eq ?_) this
  rw [hx]; simp [cross]; ring

/-- The arc lies in the triangle if `r` is less than the height at `p`. -/
lemma arc_mem {r : ℝ} (hr : 0 < r) (small : r * ‖q' - q‖ < cross (q - p) (q' - p)) {t : ℝ}
    (ht : t ∈ Icc 0 (angle p q q')) : arc p q r t ∈ convexHull ℝ {p, q, q'} := by
  obtain ⟨h, h'⟩ := sides_ne K
  obtain ⟨a0, aπ⟩ := angle_pos K
  set α := angle p q q' with hα
  have sα := Real.sin_pos_of_pos_of_lt_pi a0 aπ
  have np := norm_pos_iff.mpr h
  have np' := norm_pos_iff.mpr h'
  -- `sin α · e^{it} = sin (α - t) + sin t · e^{iα}`
  have key : (Real.sin α : ℂ) * exp (t * I) = Real.sin (α - t) + Real.sin t * exp (α * I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.sin_sub]; ring
  have e := arc_end K 1
  rw [← hα] at e
  have e1 : (q - p) / ‖q - p‖ * exp (α * I) = (q' - p) / ‖q' - p‖ := by
    have := add_left_cancel e
    push_cast at this
    rw [one_mul] at this
    rw [this]; ring
  let a : ℝ := r * Real.sin (α - t) / (Real.sin α * ‖q - p‖)
  let b : ℝ := r * Real.sin t / (Real.sin α * ‖q' - p‖)
  have s1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := α - t) (by linarith [ht.2]) (by linarith [ht.1])
  have s2 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans aπ.le)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have c1 : (Real.sin α : ℂ) ≠ 0 := ofReal_ne_zero.mpr sα.ne'
  have c2 : (‖q - p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr np.ne'
  have c3 : (‖q' - p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr np'.ne'
  have form : arc p q r t = p + a * (q - p) + b * (q' - p) := by
    have ex : exp (t * I) = (Real.sin (α - t) + Real.sin t * exp (α * I)) / Real.sin α := by
      rw [← key]; field_simp
    have : arc p q r t = p + r * Real.sin (α - t) / Real.sin α * ((q - p) / ‖q - p‖) +
        r * Real.sin t / Real.sin α * ((q - p) / ‖q - p‖ * exp (α * I)) := by
      rw [arc, ex]; ring
    rw [this, e1]
    simp only [a, b, ofReal_div, ofReal_mul]
    field_simp
  have le := cone_small form
  rw [arc_norm K hr.le] at le
  refine mem_hull.mpr ⟨a, b, ha, hb, ?_, form⟩
  have : (a + b) * cross (q - p) (q' - p) < 1 * cross (q - p) (q' - p) := by linarith
  exact (lt_of_mul_lt_mul_right this K.le).le

/-- The path `arc` runs through all points of the triangle at the distance `r` from `p`. -/
lemma arc_image {r : ℝ} (hr : 0 < r) (small : r * ‖q' - q‖ < cross (q - p) (q' - p)) :
    arc p q r '' Icc 0 (angle p q q') = {x | x ∈ convexHull ℝ {p, q, q'} ∧ ‖x - p‖ = r} := by
  obtain ⟨h, h'⟩ := sides_ne K
  obtain ⟨a0, aπ⟩ := angle_pos K
  have im := ratio_im K
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨arc_mem K hr small ht, arc_norm K hr.le t⟩
  rintro x ⟨hx, n⟩
  obtain ⟨a, b, ha, hb, _, e⟩ := mem_hull.mp hx
  set w := (q' - p) / (q - p) with hw
  have ex : x - p = (q - p) * (a + b * w) := by rw [e, hw]; field_simp; ring
  have nz : (a : ℂ) + b * w ≠ 0 := by
    intro z; rw [z, mul_zero] at ex; rw [ex, norm_zero] at n; exact hr.ne n
  have imz : 0 ≤ ((a : ℂ) + b * w).im := by simpa using mul_nonneg hb im.le
  have t0 : 0 ≤ arg ((a : ℂ) + b * w) := Complex.arg_nonneg_iff.mpr imz
  have tπ := Complex.arg_le_pi ((a : ℂ) + b * w)
  refine ⟨arg ((a : ℂ) + b * w), ⟨t0, ?_⟩, ?_⟩
  · by_contra! lt
    change arg w < _ at lt
    have a0 : 0 < arg w := a0
    have neg := Real.sin_neg_of_neg_of_neg_pi_lt (x := arg w - arg ((a : ℂ) + b * w))
      (by linarith) (by linarith)
    have nw : 0 < ‖w‖ := norm_pos_iff.mpr (fun z => by rw [z] at im; simp at im)
    have nz' := norm_pos_iff.mpr nz
    have id : a * w.im = ‖w‖ * ‖(a : ℂ) + b * w‖ * Real.sin (arg w - arg ((a : ℂ) + b * w)) := by
      rw [Real.sin_sub, show ‖w‖ * ‖(a : ℂ) + b * w‖ * (Real.sin (arg w) * Real.cos (arg (a + b * w))
        - Real.cos (arg w) * Real.sin (arg (a + b * w))) = (‖w‖ * Real.sin (arg w)) *
        (‖(a : ℂ) + b * w‖ * Real.cos (arg (a + b * w))) - (‖w‖ * Real.cos (arg w)) *
        (‖(a : ℂ) + b * w‖ * Real.sin (arg (a + b * w))) by ring,
        Complex.norm_mul_sin_arg, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg,
        Complex.norm_mul_cos_arg]
      simp; ring
    have := mul_nonneg ha im.le
    have := mul_neg_of_pos_of_neg (mul_pos nw nz') neg
    linarith
  · have np : (‖q - p‖ : ℂ) ≠ 0 := by simpa using h
    have := Complex.norm_mul_exp_arg_mul_I ((a : ℂ) + b * w)
    rw [arc, ← n, ex, norm_mul]
    push_cast
    rw [show p + ‖q - p‖ * ‖(a : ℂ) + b * w‖ * ((q - p) / ‖q - p‖) * exp (arg (a + b * w) * I)
      = p + (q - p) * (‖(a : ℂ) + b * w‖ * exp (arg (a + b * w) * I)) by field_simp, this, ← ex]
    ring

omit K in
/-- The sides at `p` are longer than twice the radius. -/
lemma radius_lt {r : ℝ} (s1 : 2 * r * ‖q - p‖ < cross (q - p) (q' - p))
    (s2 : 2 * r * ‖q' - p‖ < cross (q - p) (q' - p)) :
    2 * r < ‖q - p‖ ∧ 2 * r < ‖q' - p‖ := by
  have c := cross_norm (q - p) (q' - p)
  exact ⟨lt_of_mul_lt_mul_right (s2.trans_le c) (norm_nonneg _),
    lt_of_mul_lt_mul_right (by linarith : 2 * r * ‖q - p‖ < ‖q' - p‖ * ‖q - p‖) (norm_nonneg _)⟩

/-- *Step 2.* The centre `c` of the inscribed circle: for each `x` of the triangle the scalar
product of `c - p` with the direction of `x - p` is at least a positive number, the distance of
`p` from the points of contact. -/
lemma incentre {s : ℝ} (hs : 0 < s) : ∃ δ > 0, ∀ c : ℂ,
    s * (c - p) = ‖q' - p‖ * (q - p) + ‖q - p‖ * (q' - p) →
    ∀ x ∈ convexHull ℝ {p, q, q'}, δ * ‖x - p‖ ≤ dot (c - p) (x - p) := by
  obtain ⟨h, h'⟩ := sides_ne K
  have np := norm_pos_iff.mpr h
  have np' := norm_pos_iff.mpr h'
  have pos : 0 < ‖q - p‖ * ‖q' - p‖ + dot (q - p) (q' - p) := by
    have := dot_cross (q - p) (q' - p)
    have k := pow_pos K 2
    have : dot (q - p) (q' - p) ^ 2 < (‖q - p‖ * ‖q' - p‖) ^ 2 := by linarith
    have := abs_lt.mp (abs_lt_of_sq_lt_sq this (by positivity))
    linarith [this.1]
  refine ⟨(‖q - p‖ * ‖q' - p‖ + dot (q - p) (q' - p)) / s, div_pos pos hs, fun c hc x hx => ?_⟩
  obtain ⟨a, b, ha, hb, _, e⟩ := mem_hull.mp hx
  have tri : ‖x - p‖ ≤ a * ‖q - p‖ + b * ‖q' - p‖ := by
    have : x - p = a * (q - p) + b * (q' - p) := by rw [e]; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have id : s * dot (c - p) (x - p) =
      (a * ‖q - p‖ + b * ‖q' - p‖) * (‖q - p‖ * ‖q' - p‖ + dot (q - p) (q' - p)) := by
    have l : s * dot (c - p) (x - p) = dot (s * (c - p)) (x - p) := by simp [dot]; ring
    have x' : x - p = a * (q - p) + b * (q' - p) := by rw [e]; ring
    have d1 := dot_self (q - p)
    have d2 := dot_self (q' - p)
    rw [l, hc, x']
    have : dot (‖q' - p‖ * (q - p) + ‖q - p‖ * (q' - p)) (a * (q - p) + b * (q' - p)) =
        ‖q' - p‖ * a * dot (q - p) (q - p) + (‖q' - p‖ * b + ‖q - p‖ * a) * dot (q - p) (q' - p) +
          ‖q - p‖ * b * dot (q' - p) (q' - p) := by simp [dot]; ring
    rw [this, d1, d2]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm (dot _ _), id, mul_comm]
  exact mul_le_mul_of_nonneg_right tri pos.le

omit K in
/-- *Step 2.* The segment from the centre to a point outside the disc of radius `r` around `p`
stays outside this disc. -/
lemma stay_out {c x : ℂ} {δ r : ℝ} (hr : 0 < r) (rδ : r ≤ δ)
    (h : δ * ‖x - p‖ ≤ dot (c - p) (x - p)) (hx : r ≤ ‖x - p‖) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    r ≤ ‖c + u * (x - c) - p‖ := by
  have nx := hr.trans_le hx
  have e : dot (c + u * (x - c) - p) (x - p) = (1 - u) * dot (c - p) (x - p) +
      u * (‖x - p‖ * ‖x - p‖) := by rw [← dot_self]; simp [dot]; ring
  have c1 := dot_norm (c + u * (x - c) - p) (x - p)
  rw [e] at c1
  have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right rδ nx.le).trans h)
    (sub_nonneg.mpr hu.2)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx nx.le) hu.1
  refine le_of_mul_le_mul_right ?_ nx
  linarith

end

/-- The angles of a triangle have the sum `π`: the product of the three quotients is `-1`. -/
lemma angle_sum {p q q' : ℂ} (h1 : 0 < cross (q - p) (q' - p)) (h2 : 0 < cross (q' - q) (p - q))
    (h3 : 0 < cross (p - q') (q - q')) : angle p q q' + angle q q' p + angle q' p q = π := by
  obtain ⟨a, a'⟩ := angle_pos h1
  obtain ⟨b, b'⟩ := angle_pos h2
  obtain ⟨c, c'⟩ := angle_pos h3
  have n1 := sides_ne h1
  have n2 := sides_ne h2
  have n3 := sides_ne h3
  have P : (q' - p) / (q - p) * ((p - q) / (q' - q)) * ((q - q') / (p - q')) = -1 := by
    have e1 : p - q = -(q - p) := by ring
    have e2 : q - q' = -(q' - q) := by ring
    have e3 : p - q' = -(q' - p) := by ring
    rw [e1, e2, e3]
    have := n1.1; have := n1.2; have := n2.1
    field_simp
  have hx := Complex.norm_mul_exp_arg_mul_I ((q' - p) / (q - p))
  have hy := Complex.norm_mul_exp_arg_mul_I ((p - q) / (q' - q))
  have hz := Complex.norm_mul_exp_arg_mul_I ((q - q') / (p - q'))
  have N := congrArg norm P
  rw [norm_mul, norm_mul, norm_neg, norm_one] at N
  have E : exp ((angle p q q' + angle q q' p + angle q' p q : ℝ) * I) = exp (π * I) := by
    rw [Complex.exp_pi_mul_I, ← P, ← hx, ← hy, ← hz]
    simp only [angle]
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    have N' : (‖(q' - p) / (q - p)‖ : ℂ) * ‖(p - q) / (q' - q)‖ * ‖(q - q') / (p - q')‖ = 1 := by
      exact_mod_cast N
    linear_combination (-(exp (arg ((q' - p) / (q - p)) * I) * exp (arg ((p - q) / (q' - q)) * I) *
      exp (arg ((q - q') / (p - q')) * I))) * N'
  obtain ⟨n, hn⟩ := expEq E
  have pos := Real.pi_pos
  have lo : (-1 : ℝ) < n := by
    by_contra! h; nlinarith
  have hi : (n : ℝ) < 1 := by
    by_contra! h; nlinarith
  have : n = 0 := by
    have : -1 < n := by exact_mod_cast lo
    have : n < 1 := by exact_mod_cast hi
    omega
  rw [this] at hn
  simp at hn
  linarith

end Arche.Lessons.VectorFields.TriangleCorner
