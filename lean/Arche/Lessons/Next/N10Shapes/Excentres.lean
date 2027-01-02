import Arche.Lessons.Next.N10Shapes.Shared

/-!
# The triangle of the three excentres

The solution of `x.geo.shapes.excentres`. The three midpoints of the arcs and the sum
`j = m_a + m_b + m_c` are taken from the certified `geo.shapes.arcs`, the orthocentre and the
nine-point circle from the certified `geo.plane.euler-line`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Excentres
open Complex ComplexConjugate Triangles.Centres Circles Shared

variable {a b c o i ja jb jc m m' m'' : ℂ} {R r ra rb rc : ℝ}

/-- Step 1: the arrow from `2o - i` to an excentre is twice the arrow from `o` to the midpoint of the
arc, and so it has the length `2R`. -/
lemma radius (h : ArcMid a b c o i ja m R) : dist ja (2 * o - i) = 2 * R := by
  have e : ja - (2 * o - i) = 2 * (m - o) := by rw [h.mid]; ring
  rw [dist_eq, e, norm_mul, ← dist_eq, h.on_circle]; norm_num

/-- Step 1: the excentres are different. -/
lemma excentre_ne (h : ArcMid a b c o i ja m R) (h' : ArcMid b c a o i jb m' R) (n : m ≠ m') :
    ja ≠ jb := by
  rintro rfl; exact n (h.mid.trans h'.mid.symm)

/-- The remark on the altitudes: `a` is the foot of the altitude from the excentre opposite `a`. -/
lemma foot (T : Triangle a b c) (hi : IsIncentre a b c i r) (hb : IsExcentre b c a jb rb)
    (hc : IsExcentre c a b jc rc) (h : ArcMid a b c o i ja m R) (h' : ArcMid b c a o i jb m' R)
    (h'' : ArcMid c a b o i jc m'' R) (n : jb ≠ jc) (p : Perpendicular a m m' m'') (hai : i ≠ a) :
    Coins.IsFoot ja jb jc a := by
  constructor
  · rw [mem_line n]
    -- both excentres are on the perpendicular to `a i` at `a`
    have e1 := (exterior T.rot hi.rot hb).2
    have e2 := (exterior T.rot.rot hi.rot.rot hc).1
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im] at e1 e2
    have k1 : (i.re - a.re) * det jb jc a = 0 := by
      unfold det; simp only [sub_re, sub_im]
      linear_combination (jc.im - a.im) * e1 - (jb.im - a.im) * e2
    have k2 : (i.im - a.im) * det jb jc a = 0 := by
      unfold det; simp only [sub_re, sub_im]
      linear_combination (jb.re - a.re) * e2 - (jc.re - a.re) * e1
    by_contra h0
    exact hai (Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right h0))
      (sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right h0)))
  · obtain ⟨t, ht⟩ := h.mem
    have e1 : a - ja = ((2 - t : ℝ) : ℂ) * (a - m) := by
      have := h.mid; push_cast; linear_combination 2 * this + ht
    have e2 : jb - jc = ((2 : ℝ) : ℂ) * (m' - m'') := by
      rw [h'.mid, h''.mid]; push_cast; ring
    rw [Perpendicular] at p
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im] at p
    rw [e1, e2, Coins.ip]
    simp only [re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
    linear_combination (2 - t) * 2 * p

/-- `x.geo.shapes.excentres.solution`. The excentres `ja, jb, jc` form a triangle. Its circumcircle
has the centre `o'` for which `o` is the midpoint of `i` and `o'`, and the radius `2R`; its
orthocentre is `i`; its nine-point circle is the circle about `o` with the radius `R`. The last two
parts are the remarks: this circle contains the midpoints between each two of the excentres, and the
feet of the altitudes are `a, b, c`. -/
theorem excentres (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hi : IsIncentre a b c i r)
    (ha : IsExcentre a b c ja ra) (hb : IsExcentre b c a jb rb) (hc : IsExcentre c a b jc rc) :
    Triangle ja jb jc ∧
    (∀ h, Coins.IsOrthocentre ja jb jc h ↔ h = i) ∧
    (∀ o' R', IsCircumcircle ja jb jc o' R' ↔ o = (i + o') / 2 ∧ R' = 2 * R) ∧
    (∀ n s, Coins.IsNinePoint ja jb jc n s ↔ n = o ∧ s = R) ∧
    (dist ((jb + jc) / 2) o = R ∧ dist ((jc + ja) / 2) o = R ∧ dist ((ja + jb) / 2) o = R) ∧
    (Coins.IsFoot ja jb jc a ∧ Coins.IsFoot jb jc ja b ∧ Coins.IsFoot jc ja jb c) := by
  obtain ⟨ma, mb, mc, A, B, D, ⟨n1, n2, n3⟩, sum, ⟨p1, p2, p3⟩, inside⟩ := arc_mids T C hi ha hb hc
  -- Step 1
  have K : IsCircumcircle ja jb jc (2 * o - i) (2 * R) := ⟨radius A, radius B, radius D⟩
  have m1 := excentre_ne A B n1
  have m2 := excentre_ne B D n2
  have m3 := excentre_ne D A n3
  have N : Triangle ja jb jc := Coins.triangle_of_circle K m1 m2 m3
  -- Step 2: the orthocentre, seen from the circumcentre, is the sum of the corners
  obtain ⟨orth, nine⟩ := Coins.euler N K
  have s2 : ja + jb + jc - 2 * (2 * o - i) = i := by
    linear_combination -2 * A.mid - 2 * B.mid - 2 * D.mid - 2 * sum
  -- Step 3: the centre is the midpoint of the circumcentre and the orthocentre
  have s3 : (ja + jb + jc - (2 * o - i)) / 2 = o := by linear_combination s2 / 2
  rw [s3, mul_div_cancel_left₀ R two_ne_zero] at nine
  have away : ∀ {x : ℂ}, dist x o = R → i ≠ x := by
    rintro x hx rfl; exact inside.ne hx
  refine ⟨N, fun h => by rw [orth, s2], fun o' R' => ⟨fun h => ?_, ?_⟩, fun n s => ⟨fun h => ?_, ?_⟩,
    nine.1, foot T hi hb hc A B D m2 p1 (away C.1),
    foot T.rot hi.rot hc ha B D A m3 p2 (away C.2.1),
    foot T.rot.rot hi.rot.rot ha hb D A B m1 p3 (away C.2.2)⟩
  · obtain ⟨rfl, rfl⟩ := h.unique N K
    exact ⟨by ring, rfl⟩
  · rintro ⟨h, rfl⟩
    rwa [show o' = 2 * o - i by linear_combination -2 * h]
  · exact Coins.ninePoint_unique N h nine
  · rintro ⟨rfl, rfl⟩; exact nine

end Arche.Lessons.Next.N10Shapes.Excentres
