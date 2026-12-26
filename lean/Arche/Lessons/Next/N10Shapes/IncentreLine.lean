import Arche.Lessons.Next.N10Shapes.Circles
import Arche.Lessons.Triangles.EulerDistance
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots

/-!
# The incentre and the Euler line, and why the incentre has no polynomial formula

The proofs of `geo.shapes.incentre-line` and `geo.shapes.no-formula`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.IncentreLine
open Complex ComplexConjugate Triangles.Centres Triangles.SquareRoots Triangles.Simson
open Triangles.EulerDistance Circles

variable {a b c o h i : ℂ} {R r : ℝ}

/-! ## The Euler line -/

/-- A point has the same distance from `b` and from `c` exactly if it is on the perpendicular
bisector of `b c`. -/
lemma equal_iff (z b c : ℂ) :
    dist z b = dist z c ↔ ((z - (b + c) / 2) * conj (c - b)).re = 0 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]
  simp only [mul_re, sub_re, sub_im, add_re, add_im, conj_re, conj_im, div_ofNat_re, div_ofNat_im]
  constructor <;> intro h
  · linear_combination h / 2
  · linear_combination 2 * h

/-- If the circumcentre is the orthocentre, then the triangle is equilateral. -/
lemma equilateral_of_eq (C : IsCircumcircle a b c o R) (H : IsOrthocentre a b c o) :
    Equilateral a b c := by
  have k : ∀ x y z : ℂ, dist y o = dist z o → ((o - x) * conj (z - y)).re = 0 →
      dist x y = dist x z := by
    intro x y z h1 h2
    rw [dist_comm y, dist_comm z, equal_iff] at h1
    rw [equal_iff]
    have : (x - (y + z) / 2) * conj (z - y) =
        (o - (y + z) / 2) * conj (z - y) - (o - x) * conj (z - y) := by ring
    rw [this, sub_re, h1, h2, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [dist_comm a b]; exact (k b c a (C.2.2.trans C.1.symm) H.2.1).symm
  · rw [dist_comm b c]; exact (k c a b (C.1.trans C.2.1.symm) H.2.2).symm

/-- Step 1: if two sides are equal, the three centres are on the axis of the triangle, and the axis
is the line through the circumcentre and the orthocentre. -/
lemma step1 (T : Triangle a b c) (C : IsCircumcircle a b c o R) (H : IsOrthocentre a b c h)
    (hi : IsIncentre a b c i r) (ne : o ≠ h) (s : dist a b = dist a c) : i ∈ line o h := by
  have hbc := T.rot.ne
  -- the circumcentre, the orthocentre and the incentre are on the axis
  have ho : dist o b = dist o c := by rw [dist_comm o, dist_comm o, C.2.1, C.2.2]
  have ha := (equal_iff a b c).1 s
  have hh : ((h - (b + c) / 2) * conj (c - b)).re = 0 := by
    rw [show (h - (b + c) / 2) * conj (c - b) =
      (h - a) * conj (c - b) + (a - (b + c) / 2) * conj (c - b) by ring, add_re, H.1, ha, add_zero]
  have ii : ((i - (b + c) / 2) * conj (c - b)).re = 0 := by
    have K : 0 < dist b c + dist c a + dist a b := by
      have := dist_pos.2 hbc; positivity
    have k0 : ((dist b c + dist c a + dist a b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast K.ne'
    have : i - (b + c) / 2 =
        ((dist b c / (dist b c + dist c a + dist a b) : ℝ) : ℂ) * (a - (b + c) / 2) := by
      rw [((incentre_iff T i r).1 hi).1, dist_comm c a, ← s]
      rw [dist_comm c a, ← s] at k0
      push_cast at k0 ⊢; field_simp; ring
    rw [this, mul_assoc, re_ofReal_mul, ha, mul_zero]
  rw [equal_iff] at ho
  -- the axis is one line
  rw [mem_line ne]
  have n0 : (c - b).re ^ 2 + (c - b).im ^ 2 ≠ 0 := by
    have := dist_pos.2 hbc
    rw [dist_comm] at this
    have e := dist_sq c b
    simp only [sub_re, sub_im]
    rw [← e]; positivity
  simp only [mul_re, sub_re, sub_im, conj_re, conj_im] at ho hh ii n0
  have h1 : (h.re - o.re) * (c.re - b.re) + (h.im - o.im) * (c.im - b.im) = 0 := by
    linear_combination hh - ho
  have h2 : (i.re - o.re) * (c.re - b.re) + (i.im - o.im) * (c.im - b.im) = 0 := by
    linear_combination ii - ho
  apply (mul_eq_zero.1 (?_ : ((c.re - b.re) ^ 2 + (c.im - b.im) ^ 2) * det o h i = 0)).resolve_left n0
  simp only [det, sub_re, sub_im]
  linear_combination ((c.re - b.re) * (i.im - o.im) - (c.im - b.im) * (i.re - o.re)) * h1 -
    ((c.re - b.re) * (h.im - o.im) - (c.im - b.im) * (h.re - o.re)) * h2

/-- Step 2: the condition in terms of the square roots. -/
lemma step2 {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (i0 : -(u * v + v * w + w * u) ≠ 0) (h0 : u ^ 2 + v ^ 2 + w ^ 2 ≠ 0) :
    -(u * v + v * w + w * u) ∈ line 0 (u ^ 2 + v ^ 2 + w ^ 2) ↔
      (u + v + w) ^ 3 * (u * v * w) = (u * v + v * w + w * u) ^ 3 := by
  have u0 := unit_ne hu
  have v0 := unit_ne hv
  have w0 := unit_ne hw
  set e1 := u + v + w with h1
  set e2 := u * v + v * w + w * u with h2
  set e3 := u * v * w with h3
  have e30 : e3 ≠ 0 := mul_ne_zero (mul_ne_zero u0 v0) w0
  have e20 : e2 ≠ 0 := neg_ne_zero.1 i0
  have c1 : conj e1 = e2 / e3 := by
    rw [h1, map_add, map_add, conj_inv hu, conj_inv hv, conj_inv hw, h2, h3]; field_simp; ring
  have c2 : conj e2 = e1 / e3 := by
    rw [h2]
    simp only [map_add, map_mul, conj_inv hu, conj_inv hv, conj_inv hw]
    rw [h1, h3]; field_simp; ring
  have e10 : e1 ≠ 0 := by
    intro h; rw [h, map_zero] at c1; exact div_ne_zero e20 e30 c1.symm
  -- the midpoint `n` of `o` and `h`, and the distance `n - i`
  have hn : u ^ 2 + v ^ 2 + w ^ 2 = 2 * (e1 ^ 2 / 2 - e2) := by rw [h1, h2]; ring
  -- the three points are on one line exactly if `e₂ / e₁²` is real
  have real : -e2 ∈ line 0 (u ^ 2 + v ^ 2 + w ^ 2) ↔ ∃ s : ℝ, e2 / e1 ^ 2 = s := by
    constructor
    · rintro ⟨t, ht⟩
      rw [hn] at ht
      have ht' : (2 * t - 1 : ℂ) * e2 = t * e1 ^ 2 := by linear_combination ht
      have t0 : (2 * t - 1 : ℂ) ≠ 0 := by
        intro h
        rw [h, zero_mul, eq_comm, mul_eq_zero, or_iff_left (pow_ne_zero 2 e10)] at ht'
        rw [ht'] at h; norm_num at h
      refine ⟨t / (2 * t - 1), ?_⟩
      push_cast
      rw [div_eq_div_iff (pow_ne_zero 2 e10) t0]; linear_combination ht'
    · rintro ⟨s, hs⟩
      rw [div_eq_iff (pow_ne_zero 2 e10)] at hs
      have s0 : (1 - 2 * s : ℂ) ≠ 0 := by
        intro h; apply h0; rw [hn, hs]; linear_combination e1 ^ 2 * h
      refine ⟨-s / (1 - 2 * s), ?_⟩
      have k : -s / (1 - 2 * s) * (1 - 2 * s) = (-s : ℂ) := div_mul_cancel₀ _ s0
      rw [hn, hs]; push_cast; linear_combination -(e1 ^ 2) * k
  have cq : conj (e2 / e1 ^ 2) = e1 * e3 / e2 ^ 2 := by
    rw [map_div₀, map_pow, c1, c2]; field_simp
  rw [real, ← conj_eq_iff_real, cq, div_eq_div_iff (pow_ne_zero 2 e20) (pow_ne_zero 2 e10)]
  constructor <;> intro h <;> linear_combination h

/-- Step 3: the condition factors. -/
lemma factor (u v w : ℂ) : (u + v + w) ^ 3 * (u * v * w) - (u * v + v * w + w * u) ^ 3 =
    (u ^ 2 - v * w) * (v ^ 2 - w * u) * (w ^ 2 - u * v) := by ring

/-- Step 3: a factor that is zero gives two equal sides. -/
lemma equal_sides (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a ^ 2 = b * c) :
    dist a b = dist c a := by
  have a0 := unit_ne ha
  have b0 := unit_ne hb
  have q : a / b = c / a := by rw [div_eq_div_iff b0 a0]; linear_combination h
  calc dist a b = ‖a / b - 1‖ := by
        rw [dist_eq, show a - b = (a / b - 1) * b by field_simp, norm_mul, hb, mul_one]
    _ = ‖c / a - 1‖ := by rw [q]
    _ = dist c a := by
        rw [dist_eq, show c - a = (c / a - 1) * a by field_simp, norm_mul, ha, mul_one]

/-- `geo.shapes.incentre-line.proof`. The circumcentre and the orthocentre are different, and the
incentre is on the line through them exactly if two sides are equal. -/
theorem incentre_line (a b c o h i : ℂ) (R r : ℝ) (T : Triangle a b c)
    (C : IsCircumcircle a b c o R) (H : IsOrthocentre a b c h) (hi : IsIncentre a b c i r)
    (E : ¬ Equilateral a b c) :
    o ≠ h ∧ (i ∈ line o h ↔ dist a b = dist b c ∨ dist b c = dist c a ∨ dist c a = dist a b) := by
  have ne : o ≠ h := by rintro rfl; exact E (equilateral_of_eq C H)
  refine ⟨ne, ?_, ?_⟩
  · intro hl
    -- the circumcentre is `0` and the circumradius is `1`
    obtain ⟨k, m, hk, hkR, ho, h1, h2, h3⟩ := normalise T C
    have T' := T.sim m hk
    have hi' := hi.sim m hk T
    have hh := (ortho_unit T' h1 h2 h3 _).1 (H.sim m)
    have hl' : k * i + m ∈ line 0 (k * h + m) := by
      obtain ⟨t, ht⟩ := hl
      exact ⟨t, by rw [ht]; linear_combination (1 - t) * ho⟩
    have i0 : k * i + m ≠ 0 := by
      intro h0
      have : i = o := mul_left_cancel₀ hk (by linear_combination h0 - ho)
      obtain ⟨d1, -, -, d2⟩ := euler_distance a b c o i _ R r _ T C hi
        ((excentre_iff T _ _).2 ⟨rfl, rfl⟩)
      have hR := C.pos T
      rw [this, dist_self] at d1
      exact E (d2.1 (by nlinarith))
    have h0 : k * h + m ≠ 0 := by
      intro h0; exact ne (mul_left_cancel₀ hk (by linear_combination ho - h0))
    obtain ⟨⟨⟨ma, ma', -⟩, ⟨mb, mb', -⟩, ⟨mc, mc', -⟩⟩, A⟩ :=
      arcs _ _ _ h1 h2 h3 T'.ne T'.rot.ne T'.rot.rot.ne
    obtain ⟨ja, ra, hja⟩ : ∃ ja ra, IsExcentre (k*a+m) (k*b+m) (k*c+m) ja ra :=
      ⟨_, _, (excentre_iff T' _ _).2 ⟨rfl, rfl⟩⟩
    obtain ⟨-, -, u, v, w, hu, hv, hw, -, hj, -⟩ := A _ _ _ _ _ _ _ ma' mb' mc' hi' hja
    have root : ∀ {t z : ℂ}, t ^ 2 = z → ‖z‖ = 1 → ‖t‖ = 1 := fun h g => by
      rw [← h, norm_pow] at g
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 g
    rw [hj] at i0 hl'
    rw [hh, ← hu, ← hv, ← hw] at h0 hl'
    have cond := (step2 (root hu h1) (root hv h2) (root hw h3) i0 h0).1 hl'
    have f := factor u v w
    rw [cond, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at f
    have back : ∀ {x y z t : ℂ}, dist (k*x+m) (k*y+m) = dist (k*z+m) (k*t+m) →
        dist x y = dist z t := by
      intro x y z t e
      rw [dist_sim, dist_sim] at e
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 hk) e
    have sq : ∀ {x y z : ℂ}, x ^ 2 - y * z = 0 → (x ^ 2) ^ 2 = y ^ 2 * z ^ 2 := by
      intro x y z e; linear_combination (x ^ 2 + y * z) * e
    rcases f with (f | f) | f
    · have := sq f
      rw [hu, hv, hw] at this
      exact .inr (.inr (back (equal_sides h1 h2 this)).symm)
    · have := sq f
      rw [hu, hv, hw] at this
      exact .inl (back (equal_sides h2 h3 this)).symm
    · have := sq f
      rw [hu, hv, hw] at this
      exact .inr (.inl (back (equal_sides h3 h1 this)).symm)
  · have O1 : IsOrthocentre b c a h := ⟨H.2.1, H.2.2, H.1⟩
    have O2 : IsOrthocentre c a b h := ⟨H.2.2, H.1, H.2.1⟩
    rintro (s | s | s)
    · exact step1 T.rot C.rot O1 hi.rot ne (by rw [dist_comm b a]; exact s.symm)
    · exact step1 T.rot.rot C.rot.rot O2 hi.rot.rot ne (by rw [dist_comm c b]; exact s.symm)
    · exact step1 T C H hi ne (by rw [dist_comm a c]; exact s.symm)

/-! ## No polynomial formula -/

/-- Step 1: the incentre of the triangle `u²`, `1`, `-1`. -/
lemma special {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi / 2) {j : ℂ} {r : ℝ}
    (hj : IsIncentre (e t ^ 2) 1 (-1) j r) :
    j = (1 + I) * e t - I := by
  have hπ := Real.pi_pos
  have ea : e (2 * t) = e t ^ 2 := by rw [pow_two, ← e_add]; congr 1; ring
  have eb : e 0 = 1 := by simp [e]
  have eb' : e (2 * Real.pi) = 1 := by have := e_two_pi 0; rwa [zero_add, eb] at this
  have ec : e Real.pi = -1 := by rw [e]; exact exp_pi_mul_I
  have ei : e (Real.pi / 2) = I := by rw [e]; push_cast; exact exp_pi_div_two_mul_I
  have ea' : e (2 * t + 2 * Real.pi) = e t ^ 2 := by rw [e_two_pi, ea]
  -- the midpoints of the three arcs
  have mc := arcMid_e (α := Real.pi) (β := 2 * Real.pi) (γ := 2 * t + 2 * Real.pi) (by linarith)
    (by linarith) (by linarith)
  have mb := arcMid_e (α := 0) (β := 2 * t) (γ := Real.pi) (by linarith) (by linarith) (by linarith)
  have ma := arcMid_e (α := 2 * t) (β := Real.pi) (γ := 2 * Real.pi) (by linarith) (by linarith)
    (by linarith)
  have vc : e ((2 * Real.pi + (2 * t + 2 * Real.pi)) / 2) = e t := by
    rw [show (2 * Real.pi + (2 * t + 2 * Real.pi)) / 2 = t + 2 * Real.pi by ring, e_two_pi]
  have vb : e ((2 * t + Real.pi) / 2) = I * e t := by
    rw [show (2 * t + Real.pi) / 2 = Real.pi / 2 + t by ring, e_add, ei]
  have va : e ((Real.pi + 2 * Real.pi) / 2) = -I := by
    rw [show (Real.pi + 2 * Real.pi) / 2 = Real.pi + Real.pi / 2 by ring, e_add, ei, ec, neg_one_mul]
  rw [ec, eb', ea', vc] at mc
  rw [eb, ec, ea, vb] at mb
  rw [eb', ec, ea, va] at ma
  have D := det_pos (α := 0) (β := 2 * t) (γ := Real.pi) (by linarith) (by linarith) (by linarith)
  rw [eb, ec, ea] at D
  have T : Triangle (1 : ℂ) (e t ^ 2) (-1) := triangle_iff.2 D.ne'
  have T' := unit_triangle (by rw [norm_pow, norm_e, one_pow]) (by simp) (by simp) T.ne.symm
    T.rot.rot.ne.symm T.rot.ne.symm
  have A := (arcs (e t ^ 2) 1 (-1) (by rw [norm_pow, norm_e, one_pow]) (by simp) (by simp) T.ne.symm
    T.rot.rot.ne.symm T.rot.ne.symm).2 _ _ _ j _ r _ ma.swap mb.swap mc.swap hj
    ((excentre_iff T' _ _).2 ⟨rfl, rfl⟩)
  rw [A.1.2.2.2.2]; ring

/-- Step 2: in `f(u², 1, -1, u⁻², 1, -1)` only even powers of `u` occur, with coefficients that do
not depend on `u`: after multiplication by a power `u^(2K)` it is a polynomial in `u²`. -/
lemma even_powers (f : MvPolynomial (Fin 6) ℂ) : ∃ (K : ℕ) (p : Polynomial ℂ), ∀ u : ℂ, u ≠ 0 →
    u ^ (2 * K) * MvPolynomial.eval ![u ^ 2, 1, -1, (u ^ 2)⁻¹, 1, -1] f = p.eval (u ^ 2) := by
  induction f using MvPolynomial.induction_on with
  | C z => exact ⟨0, Polynomial.C z, by simp⟩
  | add f g hf hg =>
    obtain ⟨K, p, hp⟩ := hf
    obtain ⟨L, q, hq⟩ := hg
    refine ⟨K + L, Polynomial.X ^ L * p + Polynomial.X ^ K * q, fun u hu => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      map_add, ← hp u hu, ← hq u hu]
    ring
  | mul_X f n hf =>
    obtain ⟨K, p, hp⟩ := hf
    have gen : ∀ (q : Polynomial ℂ), (∀ u : ℂ, u ≠ 0 →
        u ^ 2 * (![u ^ 2, 1, -1, (u ^ 2)⁻¹, 1, -1] : Fin 6 → ℂ) n = q.eval (u ^ 2)) →
        ∃ (K : ℕ) (p : Polynomial ℂ), ∀ u : ℂ, u ≠ 0 → u ^ (2 * K) * MvPolynomial.eval
          ![u ^ 2, 1, -1, (u ^ 2)⁻¹, 1, -1] (f * MvPolynomial.X n) = p.eval (u ^ 2) := by
      intro q hq
      refine ⟨K + 1, p * q, fun u hu => ?_⟩
      rw [Polynomial.eval_mul, ← hp u hu, ← hq u hu, map_mul, MvPolynomial.eval_X]; ring
    fin_cases n
    · exact gen (Polynomial.X ^ 2) fun u hu => by simp; ring
    · exact gen Polynomial.X fun u hu => by simp
    · exact gen (-Polynomial.X) fun u hu => by simp
    · exact gen 1 fun u hu => by simp [hu]
    · exact gen Polynomial.X fun u hu => by simp
    · exact gen (-Polynomial.X) fun u hu => by simp

/-- `geo.shapes.no-formula.proof`: no polynomial in the three vertices of the unit circle and their
conjugates gives the incentre. -/
theorem no_formula : ¬ ∃ f : MvPolynomial (Fin 6) ℂ, ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
    a ≠ b → b ≠ c → c ≠ a → ∀ (i : ℂ) (r : ℝ), IsIncentre a b c i r →
      MvPolynomial.eval ![a, b, c, conj a, conj b, conj c] f = i := by
  rintro ⟨f, hf⟩
  obtain ⟨K, p, hp⟩ := even_powers f
  -- the polynomial that is zero for infinitely many `u`
  set P : Polynomial ℂ := Polynomial.expand ℂ 2 p -
    (Polynomial.C (1 + I) * Polynomial.X ^ (2 * K + 1) - Polynomial.C I * Polynomial.X ^ (2 * K))
    with hP
  have hπ := Real.pi_pos
  have zero : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), P.eval (e t) = 0 := by
    rintro t ⟨t0, t1⟩
    have D := det_pos (α := 0) (β := 2 * t) (γ := Real.pi) (by linarith) (by linarith) (by linarith)
    have ea : e (2 * t) = e t ^ 2 := by rw [pow_two, ← e_add]; congr 1; ring
    rw [ea, show e 0 = 1 by simp [e], show e Real.pi = -1 by rw [e]; exact exp_pi_mul_I] at D
    have T : Triangle (1 : ℂ) (e t ^ 2) (-1) := triangle_iff.2 D.ne'
    have nu : ‖e t ^ 2‖ = 1 := by rw [norm_pow, norm_e, one_pow]
    have T' := unit_triangle nu (by simp) (by simp) T.ne.symm T.rot.rot.ne.symm T.rot.ne.symm
    have hj := (incentre_iff T' _ _).2 ⟨rfl, rfl⟩
    have h1 := hf _ _ _ nu (by simp) (by simp) T.ne.symm T.rot.rot.ne.symm T.rot.ne.symm _ _ hj
    rw [special t0 t1 hj, conj_inv nu, map_one, map_neg, map_one] at h1
    have h2 := hp _ (unit_ne (norm_e t))
    rw [h1] at h2
    simp only [hP, Polynomial.eval_sub, Polynomial.expand_eval, ← h2, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have inj : Set.InjOn e (Set.Ioo 0 (Real.pi / 2)) := by
    intro s hs t ht h
    have h1 : Real.cos s = Real.cos t := by
      have := congrArg re h
      rwa [e, e, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at this
    exact Real.injOn_cos ⟨hs.1.le, by linarith [hs.2]⟩ ⟨ht.1.le, by linarith [ht.2]⟩ h1
  have P0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Set.Ioo_infinite (by positivity : (0 : ℝ) < Real.pi / 2)).image inj).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact zero t ht
  -- the coefficient of the odd power
  have co := congrArg (fun q : Polynomial ℂ => q.coeff (2 * K + 1)) P0
  simp only [hP, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, Polynomial.coeff_expand two_pos] at co
  rw [ite_eq_right (show ¬ 2 ∣ 2 * K + 1 by omega), ite_eq_right (show ¬ 2 * K + 1 = 2 * K by omega)]
    at co
  have := congrArg re co
  simp at this

end Arche.Lessons.Next.N10Shapes.IncentreLine
