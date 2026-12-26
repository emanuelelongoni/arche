import Mathlib.Geometry.Euclidean.Circumcenter
import Arche.Lessons.Triangles.Centres
import Arche.Lessons.PlaneGeometry.EulerLine

/-! Certificates for `geo.shapes.three-coins.proof` and `x.geo.shapes.four-orthocentres.solution`.
The plane is `ℂ`. A triangle is given by three points that are not on one line. -/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Coins
open Complex
open Arche.Lessons.Triangles.Centres (Triangle det triangle_iff IsCircumcircle line)

/-! ### Definitions -/

/-- The scalar product of the plane. -/
def ip (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

/-- `h` is the orthocentre of the triangle `a b c`: it is on the three altitudes. -/
def IsOrthocentre (a b c h : ℂ) : Prop :=
  Triangle a b c ∧ ip (h - a) (b - c) = 0 ∧ ip (h - b) (c - a) = 0 ∧ ip (h - c) (a - b) = 0

/-- `f` is the foot of the altitude from `a` on the line `b c`. -/
def IsFoot (a b c f : ℂ) : Prop := f ∈ line b c ∧ ip (f - a) (b - c) = 0

/-- The circle around `n` with the radius `r` contains the nine points of the triangle `a b c`: the
midpoints of the sides, the feet of the altitudes, and the midpoints between the orthocentre and the
corners. -/
def IsNinePoint (a b c n : ℂ) (r : ℝ) : Prop :=
  (dist ((b + c) / 2) n = r ∧ dist ((c + a) / 2) n = r ∧ dist ((a + b) / 2) n = r) ∧
  (∀ f, IsFoot a b c f ∨ IsFoot b c a f ∨ IsFoot c a b f → dist f n = r) ∧
  ∀ h, IsOrthocentre a b c h →
    dist ((h + a) / 2) n = r ∧ dist ((h + b) / 2) n = r ∧ dist ((h + c) / 2) n = r

/-! ### Tools -/

lemma norm_sq (z : ℂ) : ‖z‖ ^ 2 = ip z z := (normSq_eq_norm_sq z).symm

lemma norm_eq_iff {z : ℂ} {r : ℝ} (hr : 0 ≤ r) : ‖z‖ = r ↔ ip z z = r ^ 2 := by
  rw [← norm_sq, pow_left_inj₀ (norm_nonneg _) hr two_ne_zero]

lemma dist_eq_iff {z w : ℂ} {r : ℝ} (hr : 0 ≤ r) : dist z w = r ↔ ip (z - w) (z - w) = r ^ 2 := by
  rw [dist_eq, norm_eq_iff hr]

lemma ip_symm_zero {x y : ℂ} : ip x y = 0 ↔ ip y x = 0 := by
  unfold ip; constructor <;> intro h <;> linarith

/-- Three different points of a circle are not on one line. -/
lemma triangle_of_circle {a b c o : ℂ} {R : ℝ} (h : IsCircumcircle a b c o R) (hab : a ≠ b)
    (hbc : b ≠ c) (hca : c ≠ a) : Triangle a b c := by
  have k : EuclideanGeometry.Cospherical ({a, b, c} : Set ℂ) := by
    refine ⟨o, R, ?_⟩
    rintro p (rfl | rfl | rfl)
    exacts [h.1, h.2.1, h.2.2]
  exact affineIndependent_iff_not_collinear_set.1
    (k.affineIndependent_of_ne hab hca.symm hbc)

instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨finrank_real_complex⟩

/-- Two different circles have at most two common points. -/
lemma two_circles {m n p q r : ℂ} {s t : ℝ} (hmn : m ≠ n) (hpq : p ≠ q)
    (p1 : dist p m = s) (q1 : dist q m = s) (r1 : dist r m = s)
    (p2 : dist p n = t) (q2 : dist q n = t) (r2 : dist r n = t) : r = p ∨ r = q :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_real_complex
    hmn hpq p1 q1 r1 p2 q2 r2

lemma exists_circumcircle {a b c : ℂ} (h : Triangle a b c) :
    ∃ o R, 0 ≤ R ∧ IsCircumcircle a b c o R := by
  let s : Affine.Simplex ℝ ℂ 2 := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.2 h⟩
  exact ⟨s.circumcenter, s.circumradius, s.circumradius_nonneg,
    s.dist_circumcenter_eq_circumradius 0, s.dist_circumcenter_eq_circumradius 1,
    s.dist_circumcenter_eq_circumradius 2⟩

/-- The Euler line and the nine-point circle (geo.plane.euler-line, already certified), moved so that
the circumcentre is any point `o`. -/
lemma euler {a b c o : ℂ} {R : ℝ} (hT : Triangle a b c) (hO : IsCircumcircle a b c o R) :
    (∀ p, IsOrthocentre a b c p ↔ p = a + b + c - 2 * o) ∧
      IsNinePoint a b c ((a + b + c - o) / 2) (R / 2) := by
  have hR : 0 ≤ R := by rw [← hO.1]; exact dist_nonneg
  have hR2 : 0 ≤ R / 2 := by positivity
  let m : ℂ → ℝ × ℝ := fun z => ((z - o).re, (z - o).im)
  have E := PlaneGeometry.EulerLine.euler (m a) (m b) (m c) R hR
    (by have := (dist_eq_iff hR).1 hO.1; simpa [PlaneGeometry.EulerLine.dot, m, ip] using this)
    (by have := (dist_eq_iff hR).1 hO.2.1; simpa [PlaneGeometry.EulerLine.dot, m, ip] using this)
    (by have := (dist_eq_iff hR).1 hO.2.2; simpa [PlaneGeometry.EulerLine.dot, m, ip] using this)
    (by
      have := triangle_iff.1 hT
      simpa [PlaneGeometry.EulerLine.det, m, det] using this)
  obtain ⟨-, orth, -, -, nine⟩ := E
  have orth' : ∀ p, IsOrthocentre a b c p ↔ p = a + b + c - 2 * o := by
    intro p
    have k := orth (m p)
    have l : PlaneGeometry.EulerLine.allThree PlaneGeometry.EulerLine.altitude (m a) (m b) (m c)
        (m p) ↔ IsOrthocentre a b c p := by
      simp only [PlaneGeometry.EulerLine.allThree, PlaneGeometry.EulerLine.altitude,
        PlaneGeometry.EulerLine.dot, IsOrthocentre, ip, m, hT, true_and, Prod.fst_sub,
        Prod.snd_sub, sub_re, sub_im, sub_sub_sub_cancel_right]
    rw [← l, k, Complex.ext_iff, Prod.ext_iff]
    simp only [m, Prod.fst_add, Prod.snd_add, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      re_ofNat, im_ofNat]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨orth', ?_⟩
  obtain ⟨⟨n1, e1, f1⟩, ⟨n2, e2, f2⟩, n3, e3, f3⟩ := nine
  simp only [PlaneGeometry.EulerLine.circle, PlaneGeometry.EulerLine.dot,
    PlaneGeometry.EulerLine.mid, m, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul, sub_re, sub_im] at n1 n2 n3 e1 e2 e3
  have foot : ∀ {u v w f : ℂ}, IsFoot u v w f →
      (∃ t : ℝ, m f = m w + t • (m v - m w)) ∧
        PlaneGeometry.EulerLine.altitude (m u) (m v) (m w) (m f) := by
    rintro u v w f ⟨⟨t, rfl⟩, h⟩
    refine ⟨⟨1 - t, ?_⟩, ?_⟩
    · ext <;> simp [m] <;> ring
    · simpa [PlaneGeometry.EulerLine.altitude, PlaneGeometry.EulerLine.dot, m, ip] using h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [dist_eq_iff hR2]; simp [ip]; linear_combination n1
  · rw [dist_eq_iff hR2]; simp [ip]; linear_combination n2
  · rw [dist_eq_iff hR2]; simp [ip]; linear_combination n3
  · intro f hf
    rw [dist_eq_iff hR2]
    have k : PlaneGeometry.EulerLine.circle ((1 / 2 : ℝ) • (m a + m b + m c)) (R / 2) (m f) := by
      rcases hf with h | h | h
      · exact f1 _ (foot h).1 (foot h).2
      · exact f2 _ (foot h).1 (foot h).2
      · exact f3 _ (foot h).1 (foot h).2
    simp only [PlaneGeometry.EulerLine.circle, PlaneGeometry.EulerLine.dot, m, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, sub_re,
      sub_im] at k
    simp [ip]; linear_combination k
  · intro h hh
    rw [(orth' h).1 hh]
    simp only [dist_eq_iff hR2]
    refine ⟨?_, ?_, ?_⟩
    · simp [ip]; linear_combination e1
    · simp [ip]; linear_combination e2
    · simp [ip]; linear_combination e3

/-- The nine-point circle is determined: it contains the three midpoints of the sides. -/
lemma ninePoint_unique {a b c n n' : ℂ} {r r' : ℝ} (hT : Triangle a b c)
    (h : IsNinePoint a b c n r) (h' : IsNinePoint a b c n' r') : n = n' ∧ r = r' := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  obtain ⟨⟨k1, k2, k3⟩, -⟩ := h'
  have e : n = n' := by
    by_contra hn
    have ne : (b + c) / 2 ≠ (c + a) / 2 := fun g => hT.ne (by linear_combination -2 * g)
    rcases two_circles hn ne h1 h2 h3 k1 k2 k3 with g | g
    · exact hT.rot.rot.ne (by linear_combination -2 * g)
    · exact hT.rot.ne (by linear_combination 2 * g)
  subst e
  exact ⟨rfl, h1.symm.trans k1⟩

/-! ### Three equal circles through one point -/

/-- Step 1. The circles of the radius `R` around `x` and `y` have exactly the common points `0` and
`x + y`. -/
lemma common {x y : ℂ} {R : ℝ} (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hxy : x ≠ y) :
    Metric.sphere x R ∩ Metric.sphere y R = {0, x + y} := by
  have o1 : dist 0 x = R := by simpa using hx
  have o2 : dist 0 y = R := by simpa using hy
  have s1 : dist (x + y) x = R := by rw [dist_eq]; simpa using hy
  have s2 : dist (x + y) y = R := by rw [dist_eq]; simpa using hx
  ext p
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p1, p2⟩
    by_cases h : x + y = 0
    · -- the centres are `x` and `-x`, and the circles touch at the midpoint
      left
      have hR : 0 ≤ R := by rw [← hx]; exact norm_nonneg _
      obtain rfl : y = -x := by linear_combination h
      rw [dist_eq_iff hR] at p1 p2
      rw [norm_eq_iff hR] at hx
      have : ‖p‖ ^ 2 = 0 := by
        rw [norm_sq]; simp [ip] at *; linarith
      simpa using this
    · exact two_circles hxy (Ne.symm h) o1 s1 p1 o2 s2 p2
  · rintro (rfl | rfl)
    exacts [⟨o1, o2⟩, ⟨s1, s2⟩]

/-- Step 3. The altitude from `x + y` contains `0`, because `⟨x + y, y - x⟩ = |y|² - |x|² = 0`. -/
lemma altitude {x y : ℂ} (z : ℂ) (h : ‖x‖ = ‖y‖) : ip (0 - (x + y)) ((y + z) - (z + x)) = 0 := by
  have k : ip x x = ip y y := by rw [← norm_sq, ← norm_sq, h]
  simp [ip] at *; linarith

/-- No angle of the triangle is right. -/
def NoRightAngle (a b c : ℂ) : Prop :=
  ip (b - a) (c - a) ≠ 0 ∧ ip (c - b) (a - b) ≠ 0 ∧ ip (a - c) (b - c) ≠ 0

lemma NoRightAngle.rot {a b c : ℂ} (h : NoRightAngle a b c) : NoRightAngle b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

lemma IsOrthocentre.rot {a b c h : ℂ} (H : IsOrthocentre a b c h) : IsOrthocentre b c a h :=
  ⟨H.1.rot, H.2.2.1, H.2.2.2, H.2.1⟩

/-- Step 4. If `h` is the orthocentre of `a b c`, then `a` is that of `h b c`. -/
lemma exchange {a b c h : ℂ} (H : IsOrthocentre a b c h) (hr : NoRightAngle a b c) :
    IsOrthocentre h b c a := by
  obtain ⟨hT, h1, h2, h3⟩ := H
  -- without a right angle `h` is not a corner
  have hb : h ≠ b := by
    rintro rfl
    apply hr.2.1
    simp [ip] at h1 ⊢; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `h, b, c` are not on one line
    intro hcol
    have hbc : b ≠ c := hT.rot.ne
    have hl : h ∈ line b c := by
      rw [Triangles.Centres.mem_line hbc]
      have : ¬ Triangle b c h := fun k => k.rot.rot hcol
      rw [triangle_iff, not_not] at this
      exact this
    obtain ⟨t, ht⟩ := hl
    have ht0 : t ≠ 0 := by
      rintro rfl; exact hb (by rw [ht]; simp)
    -- the altitude from `b` is the line `b c`, so `c a` is perpendicular to `b c`
    have e : ip (h - b) (c - a) = t * ip (c - b) (c - a) := by
      rw [ht]; simp [ip]; ring
    rw [e] at h2
    apply hr.2.2
    have := (mul_eq_zero.1 h2).resolve_left ht0
    simp [ip] at this ⊢; linarith
  · simp [ip] at h1 ⊢; linarith
  · -- the line through `b` perpendicular to `h c` is `a b`, the altitude from `c` in `a b c`
    simp [ip] at h3 ⊢; linarith
  · simp [ip] at h2 ⊢; linarith

/-- Step 5. The circumcentre of `h b c` is `b + c - o`, the radius is the same, and so is the
nine-point circle. -/
lemma same {a b c h o : ℂ} {R : ℝ} (H : IsOrthocentre a b c h) (hr : NoRightAngle a b c)
    (hO : IsCircumcircle a b c o R) :
    IsCircumcircle h b c (b + c - o) R ∧ IsNinePoint h b c ((o + h) / 2) (R / 2) := by
  have hh : h = a + b + c - 2 * o := ((euler H.1 hO).1 h).1 H
  have C : IsCircumcircle h b c (b + c - o) R := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hO.1, dist_eq, dist_eq, hh]; congr 1; ring
    · rw [← hO.2.2, dist_comm, dist_eq, dist_eq]; congr 1; ring
    · rw [← hO.2.1, dist_comm, dist_eq, dist_eq]; congr 1; ring
  refine ⟨C, ?_⟩
  -- the centre is the midpoint between the circumcentre `b + c - o` and the orthocentre `a`
  have k := (euler (exchange H hr).1 C).2
  rwa [show (h + b + c - (b + c - o)) / 2 = (o + h) / 2 by ring] at k

/-- **geo.shapes.three-coins.proof**. -/
theorem three_coins :
    -- (a)
    (∀ (x y z : ℂ) (R : ℝ), 0 < R → ‖x‖ = R → ‖y‖ = R → ‖z‖ = R → x ≠ y → y ≠ z → z ≠ x →
      (0 ∈ Metric.sphere x R ∧ 0 ∈ Metric.sphere y R ∧ 0 ∈ Metric.sphere z R) ∧
      Metric.sphere x R ∩ Metric.sphere y R = {0, x + y} ∧
      -- if `x + y = 0`, the circles touch at `0`: the distance of the centres is the sum of the radii
      (x + y = 0 → dist x y = R + R ∧ Metric.sphere x R ∩ Metric.sphere y R = {0}) ∧
      (x + y ≠ y + z ∧ y + z ≠ z + x ∧ z + x ≠ x + y) ∧
      IsCircumcircle (x + y) (y + z) (z + x) (x + y + z) R ∧
      IsOrthocentre (x + y) (y + z) (z + x) 0) ∧
    -- (b)
    ∀ a b c h : ℂ, NoRightAngle a b c → IsOrthocentre a b c h →
      (IsOrthocentre h b c a ∧ IsOrthocentre a h c b ∧ IsOrthocentre a b h c) ∧
      ∃ (R : ℝ) (o oa ob oc n : ℂ),
        (IsCircumcircle a b c o R ∧ IsCircumcircle h b c oa R ∧ IsCircumcircle a h c ob R ∧
          IsCircumcircle a b h oc R) ∧
        IsNinePoint a b c n (R / 2) ∧ IsNinePoint h b c n (R / 2) ∧
          IsNinePoint a h c n (R / 2) ∧ IsNinePoint a b h n (R / 2) := by
  constructor
  · intro x y z R hR hx hy hz hxy hyz hzx
    have C : IsCircumcircle (x + y) (y + z) (z + x) (x + y + z) R := by
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq, ← hz, ← norm_neg z]; congr 1; ring
      · rw [dist_eq, ← hx, ← norm_neg x]; congr 1; ring
      · rw [dist_eq, ← hy, ← norm_neg y]; congr 1; ring
    have d1 : x + y ≠ y + z := fun e => hzx (by linear_combination -e)
    have d2 : y + z ≠ z + x := fun e => hxy (by linear_combination -e)
    have d3 : z + x ≠ x + y := fun e => hyz (by linear_combination -e)
    refine ⟨⟨by simpa using hx, by simpa using hy, by simpa using hz⟩, common hx hy hxy, ?_,
      ⟨d1, d2, d3⟩, C, triangle_of_circle C d1 d2 d3, ?_, ?_, ?_⟩
    · intro h
      refine ⟨?_, by rw [common hx hy hxy, h]; simp⟩
      obtain rfl : y = -x := by linear_combination h
      rw [dist_eq, show x - -x = 2 * x by ring, norm_mul, hx]; simp; ring
    · exact altitude z (hx.trans hy.symm)
    · exact altitude x (hy.trans hz.symm)
    · exact altitude y (hz.trans hx.symm)
  · intro a b c h hr H
    -- the other cases differ only in the letters
    have k1 := exchange H hr
    have k2 := exchange H.rot hr.rot
    have k3 := exchange H.rot.rot hr.rot.rot
    refine ⟨⟨k1, k2.rot.rot, k3.rot⟩, ?_⟩
    obtain ⟨o, R, hR, hO⟩ := exists_circumcircle H.1
    have r1 : IsCircumcircle b c a o R := ⟨hO.2.1, hO.2.2, hO.1⟩
    have r2 : IsCircumcircle c a b o R := ⟨hO.2.2, hO.1, hO.2.1⟩
    have hh := ((euler H.1 hO).1 h).1 H
    have n0 := (euler H.1 hO).2
    rw [show (a + b + c - o) / 2 = (o + h) / 2 by rw [hh]; ring] at n0
    obtain ⟨c1, n1⟩ := same H hr hO
    obtain ⟨c2, n2⟩ := same H.rot hr.rot r1
    obtain ⟨c3, n3⟩ := same H.rot.rot hr.rot.rot r2
    have rotN : ∀ {u v w n : ℂ} {r : ℝ}, IsNinePoint u v w n r → IsNinePoint v w u n r := by
      rintro u v w n r ⟨⟨m1, m2, m3⟩, f, e⟩
      refine ⟨⟨m2, m3, m1⟩, fun g hg => f g (by tauto), fun g hg => ?_⟩
      obtain ⟨e1, e2, e3⟩ := e g hg.rot.rot
      exact ⟨e2, e3, e1⟩
    exact ⟨R, o, _, _, _, (o + h) / 2,
      ⟨hO, c1, ⟨c2.2.2, c2.1, c2.2.1⟩, ⟨c3.2.1, c3.2.2, c3.1⟩⟩, n0, n1, rotN (rotN n2), rotN n3⟩

/-! ### Four points on a circle and four orthocentres -/

/-- **x.geo.shapes.four-orthocentres.solution**. -/
theorem four_orthocentres {a b c d : ℂ} {R : ℝ} (ha : ‖a‖ = R) (hb : ‖b‖ = R) (hc : ‖c‖ = R)
    (hd : ‖d‖ = R) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) :
    -- the four orthocentres exist, and there is only one of each
    (∃! h, IsOrthocentre b c d h) ∧ (∃! h, IsOrthocentre a c d h) ∧
    (∃! h, IsOrthocentre a b d h) ∧ (∃! h, IsOrthocentre a b c h) ∧
    ∀ h₁ h₂ h₃ h₄ : ℂ, IsOrthocentre b c d h₁ → IsOrthocentre a c d h₂ → IsOrthocentre a b d h₃ →
      IsOrthocentre a b c h₄ → ∀ s, s = a + b + c + d →
      -- (a) the half turn around `s / 2`, which keeps all distances, carries `a, b, c, d` to them
      ((∀ z w, dist (Equiv.pointReflection (s / 2) z) (Equiv.pointReflection (s / 2) w) =
          dist z w) ∧
        Equiv.pointReflection (s / 2) a = h₁ ∧ Equiv.pointReflection (s / 2) b = h₂ ∧
        Equiv.pointReflection (s / 2) c = h₃ ∧ Equiv.pointReflection (s / 2) d = h₄) ∧
      -- (b) the lines through each point and the orthocentre of the other three contain `s / 2`
      ((a ≠ h₁ → s / 2 ∈ line a h₁) ∧ (b ≠ h₂ → s / 2 ∈ line b h₂) ∧ (c ≠ h₃ → s / 2 ∈ line c h₃) ∧
        (d ≠ h₄ → s / 2 ∈ line d h₄)) ∧
      -- (c) the four nine-point circles exist and contain `s / 2`
      ∀ u v w : ℂ, ((u, v, w) = (b, c, d) ∨ (u, v, w) = (a, c, d) ∨ (u, v, w) = (a, b, d) ∨
          (u, v, w) = (a, b, c)) →
        (∃ n r, IsNinePoint u v w n r) ∧ ∀ n r, IsNinePoint u v w n r → dist (s / 2) n = r := by
  have circ : ∀ {u v w : ℂ}, ‖u‖ = R → ‖v‖ = R → ‖w‖ = R → IsCircumcircle u v w 0 R := by
    intro u v w h1 h2 h3; exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
  have orth : ∀ {u v w : ℂ}, ‖u‖ = R → ‖v‖ = R → ‖w‖ = R → u ≠ v → u ≠ w → v ≠ w →
      ∀ h, IsOrthocentre u v w h ↔ h = u + v + w := by
    intro u v w h1 h2 h3 n1 n2 n3 h
    rw [(euler (triangle_of_circle (circ h1 h2 h3) n1 n3 n2.symm) (circ h1 h2 h3)).1 h]
    simp
  have o1 := orth hb hc hd hbc hbd hcd
  have o2 := orth ha hc hd hac had hcd
  have o3 := orth ha hb hd hab had hbd
  have o4 := orth ha hb hc hab hac hbc
  refine ⟨⟨_, (o1 _).2 rfl, fun h => (o1 h).1⟩, ⟨_, (o2 _).2 rfl, fun h => (o2 h).1⟩,
    ⟨_, (o3 _).2 rfl, fun h => (o3 h).1⟩, ⟨_, (o4 _).2 rfl, fun h => (o4 h).1⟩, ?_⟩
  intro h₁ h₂ h₃ h₄ H1 H2 H3 H4 s hs
  -- Step 1
  have e1 : h₁ = s - a := by rw [(o1 _).1 H1, hs]; ring
  have e2 : h₂ = s - b := by rw [(o2 _).1 H2, hs]; ring
  have e3 : h₃ = s - c := by rw [(o3 _).1 H3, hs]; ring
  have e4 : h₄ = s - d := by rw [(o4 _).1 H4, hs]; ring
  have turn : ∀ z, Equiv.pointReflection (s / 2) z = s - z := by
    intro z; rw [Equiv.pointReflection_apply]; simp only [vsub_eq_sub, vadd_eq_add]; ring
  -- Step 2: `s / 2` is the midpoint
  have mid : ∀ z, s / 2 ∈ line z (s - z) := fun z => ⟨1 / 2, by push_cast; ring⟩
  -- Step 3
  have nine : ∀ {u v w x : ℂ}, ‖u‖ = R → ‖v‖ = R → ‖w‖ = R → ‖x‖ = R → u ≠ v → u ≠ w → v ≠ w →
      s = u + v + w + x →
      (∃ n r, IsNinePoint u v w n r) ∧ ∀ n r, IsNinePoint u v w n r → dist (s / 2) n = r := by
    intro u v w x h1 h2 h3 h4 n1 n2 n3 e
    have T := triangle_of_circle (circ h1 h2 h3) n1 n3 n2.symm
    have N := (euler T (circ h1 h2 h3)).2
    refine ⟨⟨_, _, N⟩, fun n r k => ?_⟩
    obtain ⟨rfl, rfl⟩ := ninePoint_unique T k N
    rw [dist_eq, e, show (u + v + w + x) / 2 - (u + v + w - 0) / 2 = x / 2 by ring, norm_div, h4]
    simp
  refine ⟨⟨fun z w => ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [turn, turn, dist_eq, dist_eq, ← norm_neg]; congr 1; ring
  · rw [turn, e1]
  · rw [turn, e2]
  · rw [turn, e3]
  · rw [turn, e4]
  · intro _; rw [e1]; exact mid a
  · intro _; rw [e2]; exact mid b
  · intro _; rw [e3]; exact mid c
  · intro _; rw [e4]; exact mid d
  · rintro u v w (h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · exact nine hb hc hd ha hbc hbd hcd (by rw [hs]; ring)
    · exact nine ha hc hd hb hac had hcd (by rw [hs]; ring)
    · exact nine ha hb hd hc hab had hbd (by rw [hs]; ring)
    · exact nine ha hb hc hd hab hac hbc hs

end Arche.Lessons.Next.N10Shapes.Coins
