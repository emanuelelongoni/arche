import Arche.Lessons.Triangles.Centres
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace Arche.Lessons.Triangles.MorleyInside
open Complex
open Arche.Lessons.Triangles.Centres (det Equilateral)

/-- The unit number of the angle `x`; multiplication by it is the turn by `x`. -/
def E (x : ℝ) : ℂ := Complex.exp (x * I)

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by simp [E, add_mul, Complex.exp_add]
lemma E_zero : E 0 = 1 := by simp [E]
lemma E_re (x : ℝ) : (E x).re = Real.cos x := by simp [E, Complex.exp_ofReal_mul_I_re]
lemma E_im (x : ℝ) : (E x).im = Real.sin x := by simp [E, Complex.exp_ofReal_mul_I_im]
lemma E_neg (x : ℝ) : E (-x) * E x = 1 := by rw [← E_add, neg_add_cancel, E_zero]
lemma E_ne (x : ℝ) : E x ≠ 0 := Complex.exp_ne_zero _
lemma E_norm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-! ### Triangles, angles and rays -/

/-- The triangle `XYZ` is counterclockwise with the angle `s` at `X`: the ray from `X` through `Y`
is turned by `s` into the ray through `Z`. -/
def Angle (X Y Z : ℂ) (s : ℝ) : Prop := ∃ k : ℝ, 0 < k ∧ Z - X = k * E s * (Y - X)

/-- The triangle `XYZ` is counterclockwise with the angles `s, t, u`, by the angle at `X` and the
ratio of the two sides there. -/
def Tri (X Y Z : ℂ) (s t u : ℝ) : Prop :=
  Z - X = ((Real.sin t / Real.sin u : ℝ) : ℂ) * E s * (Y - X)

/-- The ray from `x` in the direction of `v`, turned by the angle `s`. -/
def ray (x v : ℂ) (s : ℝ) : Set ℂ := {z | ∃ k : ℝ, 0 ≤ k ∧ z = x + k * E s * v}

/-- `z` is the intersection of the two rays next to the side `xy`; the ray at `x` makes the angle
`s` with the side, and the ray at `y` makes the angle `t` with it on the same side. -/
def Near (x y : ℂ) (s t : ℝ) (z : ℂ) : Prop := z ∈ ray x (y - x) s ∧ z ∈ ray y (x - y) (-t)

/-- Three numbers between `0` and `π` with the sum `π`. -/
structure Angles (s t u : ℝ) : Prop where
  s0 : 0 < s
  t0 : 0 < t
  u0 : 0 < u
  sum : s + t + u = Real.pi

namespace Angles
variable {s t u : ℝ} (h : Angles s t u)
include h
lemma rot : Angles t u s := ⟨h.t0, h.u0, h.s0, by linarith [h.sum]⟩
lemma sin1 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi h.s0 (by linarith [h.t0, h.u0, h.sum])
lemma sin2 : 0 < Real.sin t := h.rot.sin1
lemma sin3 : 0 < Real.sin u := h.rot.rot.sin1
end Angles

/-- The sides are in the ratio of the opposite sines, so each vertex may take the first place. -/
lemma Tri.rot {X Y Z : ℂ} {s t u : ℝ} (a : Angles s t u) (h : Tri X Y Z s t u) :
    Tri Y Z X t u s := by
  have s1 : (Real.sin s : ℂ) ≠ 0 := by exact_mod_cast a.sin1.ne'
  have s3 : (Real.sin u : ℂ) ≠ 0 := by exact_mod_cast a.sin3.ne'
  have id : (Real.sin t : ℂ) * (E s * E t) - Real.sin u * E t = -Real.sin s := by
    rw [← E_add, show s + t = Real.pi - u by linarith [a.sum],
      show s = Real.pi - (t + u) by linarith [a.sum]]
    apply Complex.ext <;> simp only [sub_re, sub_im, neg_re, neg_im, re_ofReal_mul, im_ofReal_mul,
      E_re, E_im, ofReal_re, ofReal_im, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_add] <;> ring
  unfold Tri at *
  simp only [ofReal_div] at h ⊢
  have e : Z - Y = (Real.sin t / Real.sin u * E s - 1) * (Y - X) := by linear_combination h
  rw [e]
  field_simp
  linear_combination (X - Y) * id

lemma Tri.angle {X Y Z : ℂ} {s t u : ℝ} (a : Angles s t u) (h : Tri X Y Z s t u) :
    Angle X Y Z s := ⟨_, div_pos a.sin2 a.sin3, h⟩

lemma Angle.trans {X Y Z W : ℂ} {s t : ℝ} (h : Angle X Y Z s) (k : Angle X Z W t) :
    Angle X Y W (s + t) := by
  obtain ⟨m, hm, e⟩ := h
  obtain ⟨n, hn, f⟩ := k
  refine ⟨n * m, mul_pos hn hm, ?_⟩
  rw [f, e, E_add]; push_cast; ring

lemma Angle.ray {X Y Z : ℂ} {s : ℝ} (h : Angle X Y Z s) : Z ∈ ray X (Y - X) s := by
  obtain ⟨m, hm, e⟩ := h
  exact ⟨m, hm.le, by rw [← e]; ring⟩

lemma Angle.ray_back {X Y Z : ℂ} {s : ℝ} (h : Angle X Y Z s) :
    Y ∈ MorleyInside.ray X (Z - X) (-s) := by
  obtain ⟨m, hm, e⟩ := h
  refine ⟨m⁻¹, by positivity, ?_⟩
  have c : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [e]; push_cast; field_simp
  linear_combination -(Y - X) * E_neg s

lemma Tri.near {X Y Z : ℂ} {s t u : ℝ} (a : Angles s t u) (h : Tri X Y Z s t u) :
    Near X Y s t Z := ⟨(h.angle a).ray, ((h.rot a).angle a.rot).ray_back⟩

/-- Two angles and the orientation determine the shape of a triangle. -/
lemma shape {X Y Z : ℂ} {s t u : ℝ} (a : Angles s t u) (n : Y ≠ X)
    (h : Angle X Y Z s) (k : Angle Y Z X t) : Tri X Y Z s t u := by
  obtain ⟨m, hm, e⟩ := h
  obtain ⟨l, hl, f⟩ := k
  have n' : Y - X ≠ 0 := sub_ne_zero.mpr n
  have id : (l * m : ℂ) * E (s + t) - l * E t = -1 := by
    apply mul_right_cancel₀ n'
    rw [E_add]
    have e' : Z - Y = (m * E s - 1) * (Y - X) := by linear_combination e
    rw [e'] at f
    linear_combination -f
  have i := congrArg im id
  rw [show s + t = Real.pi - u by linarith [a.sum]] at i
  rw [← ofReal_mul, sub_im, im_ofReal_mul, im_ofReal_mul, E_im, E_im, Real.sin_pi_sub] at i
  simp only [neg_im, one_im, neg_zero] at i
  have r : m = Real.sin t / Real.sin u := by
    rw [eq_div_iff a.sin3.ne']
    apply mul_left_cancel₀ hl.ne'
    linear_combination i
  unfold Tri
  rw [← r, e]

/-! ### Steps 1 and 2. The figure around the equilateral triangle -/

/-- `θ + 60` degrees. -/
def up (x : ℝ) : ℝ := x + Real.pi / 3

/-- Step 2. Around `p` the angles are `60`, `β + 60`, `α + 60`, and what remains between `pa` and
`pb` is `γ + 120`. The two sides at `p` have the ratio `sin β : sin α`. -/
lemma gap {p q r a b : ℂ} {α β γ : ℝ} (h : Angles (3*α) (3*β) (3*γ))
    (eq : r - p = E (Real.pi / 3) * (q - p))
    (h1 : Tri p r a (up β) (up γ) α) (h2 : Tri p b q (up α) β (up γ)) :
    Tri a b p α β (up (up γ)) := by
  have pi := Real.pi_pos
  have ha := h.s0; have hb := h.t0; have hc := h.u0; have sum := h.sum
  have big : Angles (up (up γ)) α β := ⟨by unfold up; linarith, by linarith, by linarith, by
    unfold up; linarith⟩
  refine Tri.rot big ?_
  have sa : (Real.sin α : ℂ) ≠ 0 := by exact_mod_cast big.sin2.ne'
  have sb : (Real.sin β : ℂ) ≠ 0 := by exact_mod_cast big.sin3.ne'
  have sc : (Real.sin (up γ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (x := up γ) (by unfold up; linarith)
      (by unfold up; linarith)).ne'
  have full : E (up (up γ)) * (E (up β) * (E (Real.pi / 3) * E (up α))) = 1 := by
    rw [← E_add, ← E_add, ← E_add]
    rw [show up (up γ) + (up β + (Real.pi / 3 + up α)) = 2 * Real.pi by unfold up; linarith]
    simp [E]
  unfold Tri at *
  rw [eq, h2] at h1
  rw [h1]
  simp only [ofReal_div]
  field_simp
  linear_combination -(b - p) * full

/-- Steps 1 and 2. Three triangles are put on the sides of `pqr`; the triangles in the gaps have
the angles `α, β, γ + 120` and so on. -/
lemma figure {α β γ : ℝ} (h : Angles (3*α) (3*β) (3*γ)) {p q r : ℂ}
    (eq : r - p = E (Real.pi / 3) * (q - p)) :
    ∃ a b c, Tri a p r α (up β) (up γ) ∧ Tri b q p β (up γ) (up α) ∧ Tri c r q γ (up α) (up β) ∧
      Tri a b p α β (up (up γ)) ∧ Tri b c q β γ (up (up α)) ∧ Tri c a r γ α (up (up β)) := by
  have pi := Real.pi_pos
  have ha := h.s0; have hb := h.t0; have hc := h.u0; have sum := h.sum
  have A1 : Angles (up β) (up γ) α := by constructor <;> (try unfold up) <;> linarith
  have A2 : Angles (up γ) (up α) β := by constructor <;> (try unfold up) <;> linarith
  have A3 : Angles (up α) (up β) γ := by constructor <;> (try unfold up) <;> linarith
  -- The other two angles of the equilateral triangle.
  have six : E (Real.pi / 3) * E (Real.pi / 3) = E (Real.pi / 3) - 1 := by
    rw [← E_add, show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    apply Complex.ext
    · simp only [E_re, sub_re, one_re, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    · simp only [E_im, sub_im, one_im, Real.sin_pi_sub, sub_zero]
  have eq2 : p - q = E (Real.pi / 3) * (r - q) := by
    linear_combination -E (Real.pi / 3) * eq - (q - p) * six
  have eq3 : q - r = E (Real.pi / 3) * (p - r) := by
    linear_combination E (Real.pi / 3) * eq - eq + (q - p) * six
  let a := p + ((Real.sin (up γ) / Real.sin α : ℝ) : ℂ) * E (up β) * (r - p)
  let b := q + ((Real.sin (up α) / Real.sin β : ℝ) : ℂ) * E (up γ) * (p - q)
  let c := r + ((Real.sin (up β) / Real.sin γ : ℝ) : ℂ) * E (up α) * (q - r)
  have ta : Tri p r a (up β) (up γ) α := by simp [Tri, a]
  have tb : Tri q p b (up γ) (up α) β := by simp [Tri, b]
  have tc : Tri r q c (up α) (up β) γ := by simp [Tri, c]
  exact ⟨a, b, c, (ta.rot A1).rot A1.rot, (tb.rot A2).rot A2.rot, (tc.rot A3).rot A3.rot,
    gap h eq ta (tb.rot A2), gap h.rot eq2 tb (tc.rot A3), gap h.rot.rot eq3 tc (ta.rot A1)⟩

/-! ### Step 3. The large triangle -/

/-- Step 3. Three angles `α` at `a` fit together to the angle `3α` between `ab` and `ac`. -/
lemma large {a b c p r : ℂ} {α β γ : ℝ} (h : Angles (3*α) (3*β) (3*γ))
    (h1 : Tri a b p α β (up (up γ))) (h2 : Tri a p r α (up β) (up γ))
    (h3 : Tri c a r γ α (up (up β))) : Angle a b c (3*α) := by
  have pi := Real.pi_pos
  have ha := h.s0; have hb := h.t0; have hc := h.u0; have sum := h.sum
  have A1 : Angles α β (up (up γ)) := by constructor <;> (try unfold up) <;> linarith
  have A2 : Angles α (up β) (up γ) := by constructor <;> (try unfold up) <;> linarith
  have A3 : Angles γ α (up (up β)) := by constructor <;> (try unfold up) <;> linarith
  have := ((h1.angle A1).trans (h2.angle A2)).trans ((h3.rot A3).angle A3.rot)
  rwa [show α + α + α = 3 * α by ring] at this

/-- The two rays next to a side have only one common point. -/
lemma near_unique {x y z z' : ℂ} {s t : ℝ} (n : y ≠ x) (h : 0 < Real.sin (s + t))
    (k : Near x y s t z) (k' : Near x y s t z') : z = z' := by
  obtain ⟨⟨m, -, e⟩, ⟨l, -, f⟩⟩ := k
  obtain ⟨⟨m', -, e'⟩, ⟨l', -, f'⟩⟩ := k'
  have n' : y - x ≠ 0 := sub_ne_zero.mpr n
  have q : ((m - m' : ℝ) : ℂ) * E s + ((l - l' : ℝ) : ℂ) * E (-t) = 0 := by
    apply mul_right_cancel₀ n'
    push_cast
    linear_combination e' - e + f - f'
  have q' : ((m - m' : ℝ) : ℂ) * E (s + t) + ((l - l' : ℝ) : ℂ) = 0 := by
    rw [E_add]
    linear_combination E t * q - ((l - l' : ℝ) : ℂ) * E_neg t
  have i := congrArg im q'
  rw [add_im, im_ofReal_mul, E_im, ofReal_im, add_zero, zero_im] at i
  have : m = m' := sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_right h.ne')
  rw [e, e', this]

/-! ### Step 4. The similarity to the given triangle -/

/-- The similarity `z ↦ a + l (z - a₀)` keeps the orientation and sends rays to rays. -/
def sim (a a₀ l z : ℂ) : ℂ := a + l * (z - a₀)

lemma sim_sub (a a₀ l z w : ℂ) : sim a a₀ l z - sim a a₀ l w = l * (z - w) := by
  unfold sim; ring

lemma sim_near {x y z : ℂ} {s t : ℝ} (a a₀ l : ℂ) (h : Near x y s t z) :
    Near (sim a a₀ l x) (sim a a₀ l y) s t (sim a a₀ l z) := by
  obtain ⟨⟨m, hm, e⟩, ⟨k, hk, f⟩⟩ := h
  refine ⟨⟨m, hm, ?_⟩, ⟨k, hk, ?_⟩⟩ <;> rw [sim_sub]
  · unfold sim; linear_combination l * e
  · unfold sim; linear_combination l * f

/-- The angle of a triangle in counterclockwise order. -/
def angle (x y z : ℂ) : ℝ := ((z - x) / (y - x)).arg

lemma angle_spec {x y z : ℂ} (h : 0 < det x y z) :
    0 < angle x y z ∧ angle x y z < Real.pi ∧ Angle x y z (angle x y z) := by
  have n : y - x ≠ 0 := by intro e; simp [det, e] at h
  have N : 0 < normSq (y - x) := normSq_pos.mpr n
  have i : ((z - x) / (y - x)).im = det x y z / normSq (y - x) := by
    rw [div_im, det]; ring
  have i0 : 0 < ((z - x) / (y - x)).im := by rw [i]; exact div_pos h N
  have w : (z - x) / (y - x) ≠ 0 := by intro e; simp [e] at i0
  have s : 0 < Real.sin (angle x y z) := by
    rw [angle, sin_arg]; exact div_pos i0 (norm_pos_iff.mpr w)
  have u : angle x y z ≤ Real.pi := arg_le_pi _
  have l : -Real.pi < angle x y z := neg_pi_lt_arg _
  refine ⟨?_, lt_of_le_of_ne u fun e => ?_, _, norm_pos_iff.mpr w, ?_⟩
  · by_contra c
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp c) l.le]
  · rw [e, Real.sin_pi] at s; exact lt_irrefl _ s
  · rw [E, angle, norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ n]

/-- The sum of the angles. -/
lemma angle_sum {x y z : ℂ} (h : 0 < det x y z) :
    Angles (angle x y z) (angle y z x) (angle z x y) := by
  have h2 : 0 < det y z x := by rwa [Centres.det_rot]
  have h3 : 0 < det z x y := by rwa [Centres.det_rot]
  obtain ⟨s0, s1, k, hk, e⟩ := angle_spec h
  obtain ⟨t0, t1, l, hl, f⟩ := angle_spec h2
  obtain ⟨u0, u1, m, hm, g⟩ := angle_spec h3
  refine ⟨s0, t0, u0, ?_⟩
  have n1 : y - x ≠ 0 := by intro e; simp [det, e] at h
  have n2 : z - y ≠ 0 := by intro e; simp [det, e] at h2
  have n3 : x - z ≠ 0 := by intro e; simp [det, e] at h3
  set S := angle x y z + angle y z x + angle z x y with hS
  have prod : ((k * l * m : ℝ) : ℂ) * E S = -1 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero n1 n2) n3)
    rw [hS, E_add, E_add]; push_cast
    calc _ = (k * E (angle x y z) * (y - x)) * (l * E (angle y z x) * (z - y)) *
        (m * E (angle z x y) * (x - z)) := by ring
      _ = _ := by rw [← e, ← f, ← g]; ring
  have one : k * l * m = 1 := by
    have := congrArg norm prod
    rwa [norm_mul, E_norm, mul_one, norm_real, Real.norm_of_nonneg (by positivity), norm_neg,
      norm_one] at this
  rw [one, ofReal_one, one_mul] at prod
  have c := congrArg re prod
  rw [E_re, neg_re, one_re, Real.cos_eq_neg_one_iff] at c
  obtain ⟨n, hn⟩ := c
  have pi := Real.pi_pos
  have n0 : n = 0 := by
    have a1 : (-1 : ℝ) < n := by
      by_contra c; nlinarith
    have a2 : (n : ℝ) < 1 := by
      by_contra c; nlinarith
    have b1 : (-1 : ℤ) < n := by exact_mod_cast a1
    have b2 : n < 1 := by exact_mod_cast a2
    omega
  rw [← hn, n0]; simp

/-- geo.plane.morley.proof-from-the-inside. For every triangle in counterclockwise order, with
the angles `3α, 3β, 3γ`, the rays next to each side meet in exactly one point, and the three
points are the vertices of an equilateral triangle in counterclockwise order. -/
theorem morley (a b c : ℂ) (ccw : 0 < det a b c) (α β γ : ℝ)
    (hα : 3 * α = angle a b c) (hβ : 3 * β = angle b c a) (hγ : 3 * γ = angle c a b) :
    (∃! p, Near a b α β p) ∧ (∃! q, Near b c β γ q) ∧ (∃! r, Near c a γ α r) ∧
    ∀ p q r, Near a b α β p → Near b c β γ q → Near c a γ α r →
      p ≠ q ∧ Equilateral p q r ∧ 0 < det p q r ∧ r - q = E (2 * Real.pi / 3) * (q - p) := by
  have pi := Real.pi_pos
  have ccw2 : 0 < det b c a := by rwa [Centres.det_rot]
  have h : Angles (3*α) (3*β) (3*γ) := by rw [hα, hβ, hγ]; exact angle_sum ccw
  have ha := h.s0; have hb := h.t0; have hc := h.u0; have sum := h.sum
  have ab : b ≠ a := by rintro rfl; simp [det] at ccw
  have bc : c ≠ b := by rintro rfl; simp [det] at ccw2
  have ca : a ≠ c := by rintro rfl; simp [det] at ccw2; linarith
  -- The figure is built around the triangle `0, 1, E(60)`.
  let p₀ : ℂ := 0
  let q₀ : ℂ := 1
  let r₀ : ℂ := E (Real.pi / 3)
  obtain ⟨a₀, b₀, c₀, h1, h2, h3, g1, g2, g3⟩ := figure h (p := p₀) (q := q₀) (r := r₀)
    (by simp [p₀, q₀, r₀])
  have A1 : Angles α β (up (up γ)) := by constructor <;> (try unfold up) <;> linarith
  have A2 : Angles β γ (up (up α)) := by constructor <;> (try unfold up) <;> linarith
  have A3 : Angles γ α (up (up β)) := by constructor <;> (try unfold up) <;> linarith
  have B1 : Angles α (up β) (up γ) := by constructor <;> (try unfold up) <;> linarith
  -- `a₀` and `b₀` are different, since otherwise `p₀ = a₀` and `r₀ = p₀`.
  have n₀ : b₀ ≠ a₀ := by
    intro e
    have e1 : p₀ - a₀ = 0 := by unfold Tri at g1; rw [g1, e]; simp
    have e2 : r₀ - a₀ = 0 := by unfold Tri at h1; rw [h1, e1]; simp
    exact E_ne (Real.pi / 3) (by change r₀ = 0; linear_combination e2 - e1)
  have T₀ : Tri a₀ b₀ c₀ (3*α) (3*β) (3*γ) :=
    shape h n₀ (large h g1 h1 g3) (large h.rot g2 h2 g1)
  have T : Tri a b c (3*α) (3*β) (3*γ) := shape h ab
    (by rw [hα]; exact (angle_spec ccw).2.2) (by rw [hβ]; exact (angle_spec ccw2).2.2)
  -- The similarity.
  let l := (b - a) / (b₀ - a₀)
  have hl : l * (b₀ - a₀) = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr n₀)
  have l0 : l ≠ 0 := div_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr n₀)
  let S := sim a a₀ l
  have Sa : S a₀ = a := by simp [S, sim]
  have Sb : S b₀ = b := by simp only [S, sim]; rw [hl]; ring
  have Sc : S c₀ = c := by
    unfold Tri at T T₀
    simp only [S, sim]
    rw [T₀]
    linear_combination ((Real.sin (3*β) / Real.sin (3*γ) : ℝ) : ℂ) * E (3*α) * hl - T
  have np : Near a b α β (S p₀) := by
    have := sim_near a a₀ l (g1.near A1); rwa [show sim a a₀ l = S from rfl, Sa, Sb] at this
  have nq : Near b c β γ (S q₀) := by
    have := sim_near a a₀ l (g2.near A2); rwa [show sim a a₀ l = S from rfl, Sb, Sc] at this
  have nr : Near c a γ α (S r₀) := by
    have := sim_near a a₀ l (g3.near A3); rwa [show sim a a₀ l = S from rfl, Sc, Sa] at this
  have u1 : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have u2 : 0 < Real.sin (β + γ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have u3 : 0 < Real.sin (γ + α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨⟨_, np, fun z hz => near_unique ab u1 hz np⟩, ⟨_, nq, fun z hz => near_unique bc u2 hz nq⟩,
    ⟨_, nr, fun z hz => near_unique ca u3 hz nr⟩, ?_⟩
  intro p q r hp hq hr
  obtain rfl := near_unique ab u1 hp np
  obtain rfl := near_unique bc u2 hq nq
  obtain rfl := near_unique ca u3 hr nr
  have dqp : S q₀ - S p₀ = l := by simp only [S]; rw [sim_sub]; simp [p₀, q₀]
  have turn : r₀ - q₀ = E (2 * Real.pi / 3) := by
    simp only [r₀, q₀]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    apply Complex.ext
    · simp only [E_re, sub_re, one_re, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    · simp only [E_im, sub_im, one_im, Real.sin_pi_sub, sub_zero]
  have drq : S r₀ - S q₀ = E (2 * Real.pi / 3) * l := by
    simp only [S]; rw [sim_sub, turn]; ring
  have dpr : S r₀ - S p₀ = E (Real.pi / 3) * l := by
    simp only [S]; rw [sim_sub]; simp [p₀, r₀]; ring
  refine ⟨fun e => l0 (by rw [← dqp, e, sub_self]), ⟨?_, ?_⟩, ?_, by rw [dqp, drq]⟩
  · rw [dist_comm, dist_eq, dqp, dist_comm, dist_eq, drq, norm_mul, E_norm, one_mul]
  · rw [dist_comm, dist_eq, drq, dist_eq, dpr, norm_mul, norm_mul, E_norm, E_norm]
  · unfold det
    rw [dqp, dpr, mul_re, mul_im, E_re, E_im]
    have : 0 < Real.sin (Real.pi / 3) * normSq l := mul_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (normSq_pos.mpr l0)
    rw [normSq_apply] at this
    linarith

end Arche.Lessons.Triangles.MorleyInside
