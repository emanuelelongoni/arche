import Arche.Lessons.Triangles.Pedal
import Arche.Lessons.PlaneGeometry.EulerLine

/-! `geo.triangles.simson.proof`: one direction for all differences. -/

noncomputable section
namespace Arche.Lessons.Triangles.Simson
open Complex ComplexConjugate Centres SquareRoots Pedal

/-- `h` is on the three altitudes: the lines through a vertex that are perpendicular to the
opposite side. -/
def IsOrthocentre (a b c h : ℂ) : Prop :=
  ((h - a) * conj (c - b)).re = 0 ∧ ((h - b) * conj (a - c)).re = 0 ∧
    ((h - c) * conj (b - a)).re = 0

lemma IsOrthocentre.sim {k : ℂ} (m : ℂ) {a b c h : ℂ} (H : IsOrthocentre a b c h) :
    IsOrthocentre (k*a+m) (k*b+m) (k*c+m) (k*h+m) := by
  have q : ∀ p d x y : ℂ, ((p - d) * conj (y - x)).re = 0 →
      ((k*p+m - (k*d+m)) * conj (k*y+m - (k*x+m))).re = 0 := by
    intro p d x y h2
    have : (k*p+m - (k*d+m)) * conj (k*y+m - (k*x+m)) =
        (normSq k : ℂ) * ((p - d) * conj (y - x)) := by
      rw [← mul_conj]; simp only [map_sub, map_add, map_mul]; ring
    rw [this, re_ofReal_mul, h2, mul_zero]
  exact ⟨q _ _ _ _ H.1, q _ _ _ _ H.2.1, q _ _ _ _ H.2.2⟩

/-- On the unit circle the orthocentre is `a + b + c`, by `geo.plane.euler-line`. -/
lemma ortho_unit {a b c : ℂ} (T : Triangle a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : ℂ) : IsOrthocentre a b c h ↔ h = a + b + c := by
  have N : ∀ {z : ℂ}, ‖z‖ = 1 → PlaneGeometry.EulerLine.dot (z.re, z.im) (z.re, z.im) = 1^2 := by
    intro z hz
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    simp only [PlaneGeometry.EulerLine.dot]; linarith
  have E := (PlaneGeometry.EulerLine.euler (a.re, a.im) (b.re, b.im) (c.re, c.im) 1 zero_le_one
    (N ha) (N hb) (N hc) (by
      have := triangle_iff.1 T
      simpa [PlaneGeometry.EulerLine.det, det] using this)).2.1 (h.re, h.im)
  have A : ∀ x y z : ℂ, PlaneGeometry.EulerLine.altitude (x.re, x.im) (y.re, y.im) (z.re, z.im)
      (h.re, h.im) ↔ ((h - x) * conj (z - y)).re = 0 := by
    intro x y z
    rw [← neg_eq_zero (a := ((h - x) * conj (z - y)).re)]
    simp only [PlaneGeometry.EulerLine.altitude, PlaneGeometry.EulerLine.dot, Prod.fst_sub,
      Prod.snd_sub, mul_re, sub_re, sub_im, conj_re, conj_im]
    constructor <;> intro g <;> linear_combination g
  simp only [PlaneGeometry.EulerLine.allThree, A] at E
  rw [IsOrthocentre, E]
  simp [Prod.ext_iff, Complex.ext_iff]

/-- Two numbers `x`, `y` with `x = κ x̄`, `y = κ ȳ` have the same or the opposite direction: the
point `s + y` is on the line through `s` and `s + x`. -/
lemma direction {κ x y s : ℂ} (hx0 : x ≠ 0) (hx : x = κ * conj x)
    (hy : y = κ * conj y) : s + y ∈ line s (s + x) := by
  have hc : conj x ≠ 0 := by simpa using hx0
  have real : conj (y / x) = y / x := by
    rw [map_div₀]
    have : y * conj x = conj y * x := by
      rw [hx]; nth_rewrite 1 [hy]
      simp only [map_mul, conj_conj]
      have : conj x = conj κ * x := by simpa using congrArg conj hx
      rw [this]; ring
    rw [div_eq_div_iff hc hx0]; exact this.symm
  obtain ⟨t, ht⟩ := conj_eq_iff_real.1 real
  refine ⟨t, ?_⟩
  rw [← ht, add_sub_cancel_left, div_mul_cancel₀ _ hx0]

section
variable {a b c p : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hp : ‖p‖ = 1)
include ha hb hc hp

/-- Step 2: the difference of two feet. -/
lemma diff : foot p c a - foot p b c = (a-b)*(p-c)/(2*p) ∧
    foot p c a - foot p b c = a*b*c/p * conj (foot p c a - foot p b c) := by
  have a0 := unit_ne ha
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have p0 := unit_ne hp
  have e : foot p c a - foot p b c = (a-b)*(p-c)/(2*p) := by
    rw [foot, foot, conj_inv hp]; field_simp; ring
  have e2 : conj ((a-b)*(p-c)/(2*p)) = (b-a)*(c-p)/(2*a*b*c) := by
    simp only [map_div₀, map_mul, map_sub, map_ofNat, conj_inv ha, conj_inv hb, conj_inv hc,
      conj_inv hp]
    field_simp
  refine ⟨e, ?_⟩
  rw [e, e2]; field_simp; ring

/-- Step 3: the midpoint of `p` and `a + b + c`. -/
lemma diff_mid : (p + (a+b+c))/2 - foot p b c =
    a*b*c/p * conj ((p + (a+b+c))/2 - foot p b c) := by
  have a0 := unit_ne ha
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have p0 := unit_ne hp
  have e : (p + (a+b+c))/2 - foot p b c = (a*p+b*c)/(2*p) := by
    rw [foot, conj_inv hp]; field_simp; ring
  have e2 : conj ((a*p+b*c)/(2*p)) = (b*c+a*p)/(2*a*b*c) := by
    simp only [map_div₀, map_mul, map_add, map_ofNat, conj_inv ha, conj_inv hb, conj_inv hc,
      conj_inv hp]
    field_simp
  rw [e, e2]; field_simp; ring

/-- Steps 2 and 3 on the unit circle: at most one of the differences of the feet is zero, and
the line through any two different feet contains all three and the midpoint. -/
lemma unit_line (T : Triangle a b c) :
    let d := foot p b c
    let e := foot p c a
    let f := foot p a b
    ((d ≠ e ∧ e ≠ f) ∨ (e ≠ f ∧ f ≠ d) ∨ (f ≠ d ∧ d ≠ e)) ∧
    ∀ x ∈ ({d, e, f} : Set ℂ), ∀ y ∈ ({d, e, f} : Set ℂ), x ≠ y →
      ∀ z ∈ ({d, e, f, (p + (a+b+c))/2} : Set ℂ), z ∈ line x y := by
  intro d e f
  have p0 := unit_ne hp
  set κ := a*b*c/p with hκ
  obtain ⟨e1, k1⟩ := diff ha hb hc hp
  obtain ⟨e2, k2⟩ := diff hb hc ha hp
  obtain ⟨e3, k3⟩ := diff hc ha hb hp
  have k4 := diff_mid ha hb hc hp
  rw [show b*c*a/p = κ by rw [hκ]; ring] at k2
  rw [show c*a*b/p = κ by rw [hκ]; ring] at k3
  rw [← hκ] at k1 k4
  have z1 : e = d → p = c := by
    intro h
    have : (a-b)*(p-c)/(2*p) = 0 := by rw [← e1]; exact sub_eq_zero.2 h
    simpa [p0, sub_eq_zero, T.ne] using this
  have z2 : f = e → p = a := by
    intro h
    have : (b-c)*(p-a)/(2*p) = 0 := by rw [← e2]; exact sub_eq_zero.2 h
    simpa [p0, sub_eq_zero, T.rot.ne] using this
  have z3 : d = f → p = b := by
    intro h
    have : (c-a)*(p-b)/(2*p) = 0 := by rw [← e3]; exact sub_eq_zero.2 h
    simpa [p0, sub_eq_zero, T.rot.rot.ne] using this
  constructor
  · by_cases h1 : e = d
    · refine .inr (.inl ⟨fun h => T.rot.rot.ne ?_, fun h => T.rot.ne.symm ?_⟩)
      · rw [← z1 h1, ← z2 h.symm]
      · rw [← z1 h1, ← z3 h.symm]
    · by_cases h2 : f = e
      · refine .inr (.inr ⟨fun h => T.ne ?_, fun h => h1 h.symm⟩)
        rw [← z2 h2, ← z3 h.symm]
      · exact .inl ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
  · -- every point has a difference from `d` with the common direction
    have D : ∀ z ∈ ({d, e, f, (p + (a+b+c))/2} : Set ℂ), z - d = κ * conj (z - d) := by
      rintro z (rfl | rfl | rfl | rfl)
      · simp
      · exact k1
      · have := k3
        change d - f = κ * conj (d - f) at this
        rw [map_sub] at this ⊢
        linear_combination -this
      · exact k4
    have sub : ∀ x ∈ ({d, e, f} : Set ℂ), x ∈ ({d, e, f, (p + (a+b+c))/2} : Set ℂ) := by
      rintro x (rfl | rfl | rfl) <;> simp
    intro x hx y hy hxy z hz
    have X := D x (sub x hx)
    have Y := D y (sub y hy)
    have Z := D z hz
    have := direction (κ := κ) (x := y - x) (y := z - x) (s := x) (sub_ne_zero.2 hxy.symm)
      (by rw [map_sub] at *; linear_combination Y - X)
      (by rw [map_sub] at *; linear_combination Z - X)
    simpa using this

end

lemma line_sim {k : ℂ} (hk : k ≠ 0) (m x y z : ℂ) :
    k*z+m ∈ line (k*x+m) (k*y+m) ↔ z ∈ line x y := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨t, mul_left_cancel₀ hk (by linear_combination h)⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩

/-- The three altitudes of a triangle have exactly one common point. -/
lemma exists_orthocentre {a b c : ℂ} (T : Triangle a b c) : ∃ h, IsOrthocentre a b c h := by
  obtain ⟨o, R, C, -⟩ := exists_circumcircle T
  obtain ⟨k, m, hk, -, -, h1, h2, h3⟩ := normalise T C
  have H := (ortho_unit (T.sim m hk) h1 h2 h3 _).2 rfl
  have := H.sim (k := k⁻¹) (-(k⁻¹ * m))
  have q : ∀ z, k⁻¹ * (k*z+m) + -(k⁻¹*m) = z := by intro z; field_simp; ring
  rw [q, q, q] at this
  exact ⟨_, this⟩

/-- `geo.triangles.simson.proof`, for every triangle: (a) the feet are on one line exactly for the
points `p` of the circumcircle; (b) then the feet are not all equal, and the line through any two
different feet contains all three feet and the midpoint between `p` and the orthocentre. -/
theorem simson (a b c o p d e f h : ℂ) (R : ℝ) (T : Triangle a b c)
    (C : IsCircumcircle a b c o R) (H : IsOrthocentre a b c h) (hd : IsFoot d p b c)
    (he : IsFoot e p c a) (hf : IsFoot f p a b) :
    (Collinear ℝ ({d, e, f} : Set ℂ) ↔ dist o p = R) ∧
    (dist o p = R → ¬ (d = e ∧ e = f) ∧
      ((d ≠ e ∧ e ≠ f) ∨ (e ≠ f ∧ f ≠ d) ∨ (f ≠ d ∧ d ≠ e)) ∧
      ∀ x ∈ ({d, e, f} : Set ℂ), ∀ y ∈ ({d, e, f} : Set ℂ), x ≠ y →
        d ∈ line x y ∧ e ∈ line x y ∧ f ∈ line x y ∧ (p + h)/2 ∈ line x y) := by
  refine ⟨(pedal a b c o p d e f R T C hd he hf).2.2.2.2, fun hP => ?_⟩
  obtain ⟨k, m, hk, hkR, ho, h1, h2, h3, kd, ke, kf⟩ := feet T C hd he hf
  have hp : ‖k*p+m‖ = 1 := by
    have := dist_sim k m o p
    rw [ho, dist_zero_left, hkR, hP, one_div_mul_cancel (C.pos T).ne'] at this
    exact this
  have hh := (ortho_unit (T.sim m hk) h1 h2 h3 _).1 (H.sim m)
  obtain ⟨U, V⟩ := unit_line h1 h2 h3 hp (T.sim m hk)
  rw [← kd, ← ke, ← kf] at U V
  rw [← hh, show (k*p+m + (k*h+m))/2 = k*((p+h)/2)+m by ring] at V
  have ne : ∀ x y : ℂ, k*x+m ≠ k*y+m ↔ x ≠ y := by
    intro x y
    rw [not_iff_not]
    exact ⟨fun h => mul_left_cancel₀ hk (add_right_cancel h), fun h => by rw [h]⟩
  simp only [ne] at U
  have im : ∀ x ∈ ({d, e, f} : Set ℂ), k*x+m ∈ ({k*d+m, k*e+m, k*f+m} : Set ℂ) := by
    rintro x (rfl | rfl | rfl) <;> simp
  refine ⟨?_, U, fun x hx y hy hxy => ?_⟩
  · rintro ⟨g1, g2⟩
    rcases U with u | u | u
    · exact u.1 g1
    · exact u.1 g2
    · exact u.2 g1
  · have W := V _ (im x hx) _ (im y hy) ((ne x y).2 hxy)
    exact ⟨(line_sim hk m _ _ _).1 (W _ (by simp)), (line_sim hk m _ _ _).1 (W _ (by simp)),
      (line_sim hk m _ _ _).1 (W _ (by simp)), (line_sim hk m _ _ _).1 (W _ (by simp))⟩

end Arche.Lessons.Triangles.Simson
