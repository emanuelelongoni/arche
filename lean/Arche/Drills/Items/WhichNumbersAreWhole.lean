import Mathlib
import Arche.Lessons.First.W8Whole.Powers
import Arche.Lessons.QuadraticIdeals.Integers

/-! Certificates for the fixed drills of `dev.nt.whole.powers.which-numbers-are-whole`.

`IsIntegral ℤ z` says that `z` is a root of a polynomial with integer coefficients and leading
coefficient `1`; this is what the drills call *whole* (see `whole_def`). `√` is the real square root,
and `(√13 : ℝ)` inside a complex number is that real number. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhichNumbersAreWhole

open Polynomial Arche.Lessons.First.W7Extensions.OneElement
open Arche.Lessons.First.W8Whole.Minimal Arche.Lessons.First.W8Whole.Powers

/-- The definition of *whole* in the words of the drills. -/
theorem whole_def (z : ℂ) :
    IsIntegral ℤ z ↔ ∃ p : ℤ[X], p.leadingCoeff = 1 ∧ aeval z p = 0 := Iff.rfl

/-- A rational number is whole only if it is an integer. -/
theorem whole_rat (r : ℚ) : IsIntegral ℤ (r : ℂ) ↔ ∃ n : ℤ, r = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Arche.Lessons.Characters.Integers.integers.2.2 r h
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    simpa using int_whole n

/-- `X² - pX + q`. -/
noncomputable def quad (p q : ℚ) : ℚ[X] := X ^ 2 - C p * X + C q

theorem quad_monic (p q : ℚ) : (quad p q).Monic := by unfold quad; monicity!

theorem quad_natDegree (p q : ℚ) : (quad p q).natDegree = 2 := by unfold quad; compute_degree!

/-- If `z` is not rational and `z² - pz + q = 0`, then `X² - pX + q` divides every rational
polynomial that vanishes at `z`. -/
theorem quad_generates {z : ℂ} {p q : ℚ} (h : z ^ 2 - p * z + q = 0)
    (hz : ∀ r : ℚ, (r : ℂ) ≠ z) : Generates z (quad p q) :=
  generates_quadratic (quad_monic p q) (quad_natDegree p q) (by simpa [quad] using h)
    (by simpa using hz)

/-- So it is the minimal polynomial. -/
theorem quad_minpoly {z : ℂ} {p q : ℚ} (h : z ^ 2 - p * z + q = 0)
    (hz : ∀ r : ℚ, (r : ℂ) ≠ z) : minpoly ℚ z = X ^ 2 - C p * X + C q := by
  have hg := quad_generates h hz
  have hi : IsIntegral ℚ z := ⟨_, hg.1, root hg⟩
  exact eq_of_monic_of_associated (minpoly.monic hi) hg.1
    (associated_of_dvd_dvd (minpoly.dvd ℚ z (root hg)) ((hg.2 _).1 (minpoly.aeval ℚ z)))

/-- A number that is not rational and is a root of `X² - pX + q` with rational `p`, `q` is whole
exactly if `p` and `q` are integers. -/
theorem quad_whole {z : ℂ} {p q : ℚ} (h : z ^ 2 - p * z + q = 0) (hz : ∀ r : ℚ, (r : ℂ) ≠ z) :
    IsIntegral ℤ z ↔ (∃ u : ℤ, p = u) ∧ ∃ n : ℤ, q = n := by
  constructor
  · intro hi
    have hw := step3 (quad_generates h hz) hi
    obtain ⟨a, ha⟩ := hw 1
    obtain ⟨b, hb⟩ := hw 0
    simp [quad, coeff_X, coeff_C] at ha hb
    exact ⟨⟨-a, by push_cast; linarith⟩, b, hb.symm⟩
  · rintro ⟨⟨u, rfl⟩, n, rfl⟩
    refine ⟨X ^ 2 - C u * X + C n, by monicity!, ?_⟩
    simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C,
      algebraMap_int_eq, Int.coe_castRingHom, Rat.cast_intCast] using h

/-- `a + b s` with rational `a`, `b`, where `b ≠ 0` and `s` is an irrational real number, is not
rational. -/
theorem not_rat {s : ℝ} (hs : Irrational s) (a : ℚ) {b : ℚ} (hb : b ≠ 0) (r : ℚ) :
    (r : ℂ) ≠ a + b * (s : ℂ) := by
  intro h
  have h1 : (r : ℝ) = a + b * s := by exact_mod_cast h
  refine hs ⟨(r - a) / b, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linarith

/-- The square of a real square root, read in the complex numbers. -/
theorem sq_root {d : ℝ} (hd : 0 ≤ d) : ((√d : ℝ) : ℂ) ^ 2 = d := by
  exact_mod_cast congrArg Complex.ofReal (Real.sq_sqrt hd)

theorem irr {p : ℕ} (hp : p.Prime) : Irrational √(p : ℝ) := hp.irrational_sqrt

/-- The number `x = (3 + √17)/2` is irrational, `2x - 3 = √17` and `4x² - 12x + 9 = 17`. For integers
`a`, `b` it is a root of `X² + aX + b` exactly if `a = -3` and `b = -2`; and the same pair is the only
one among the rational numbers. -/
theorem own_equation (x : ℝ) (hx : x = (3 + √17) / 2) :
    (∀ a b : ℤ, x ^ 2 + a * x + b = 0 ↔ a = -3 ∧ b = -2) ∧
    (2 * x - 3 = √17 ∧ 4 * x ^ 2 - 12 * x + 9 = 17 ∧ x ^ 2 - 3 * x - 2 = 0) ∧
    Irrational x ∧
    (∀ a b : ℚ, x ^ 2 + a * x + b = 0 → a = -3 ∧ b = -2) := by
  have h17 : √(17 : ℝ) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hi : Irrational √(17 : ℝ) := by exact_mod_cast irr (p := 17) (by norm_num)
  have e : x ^ 2 - 3 * x - 2 = 0 := by rw [hx]; linear_combination h17 / 4
  have hxi : Irrational x := by
    rintro ⟨r, hr⟩
    exact hi ⟨2 * r - 3, by push_cast; rw [hr, hx]; ring⟩
  have key : ∀ a b : ℚ, x ^ 2 + a * x + b = 0 → a = -3 ∧ b = -2 := by
    intro a b h
    have h1 : ((a : ℝ) + 3) * x = -(b + 2) := by linear_combination h - e
    have ha : a = -3 := by
      by_contra hne
      have hne' : (a : ℝ) + 3 ≠ 0 := by
        intro h0
        exact hne (by exact_mod_cast (by linarith : (a : ℝ) = -3))
      refine hxi ⟨-(b + 2) / (a + 3), ?_⟩
      push_cast
      rw [div_eq_iff hne']
      linarith
    refine ⟨ha, ?_⟩
    rw [ha] at h1
    push_cast at h1
    exact_mod_cast (by linarith : (b : ℝ) = -2)
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, ⟨by rw [hx]; ring, by linear_combination 4 * e, e⟩, hxi, key⟩
  · have := key a b (by exact_mod_cast h)
    exact_mod_cast this
  · rintro ⟨rfl, rfl⟩
    push_cast
    linarith

/-- `2X² - 7X + 3 = (2X - 1)(X - 3)`, and its rational roots are `3` and `1/2`. The root `3` is whole
and the root `1/2` is not. So neither "every rational root is whole" nor "no rational root is whole" is
true. -/
theorem two_in_front :
    (2 * X ^ 2 - 7 * X + 3 : ℤ[X]) = (2 * X - 1) * (X - 3) ∧
    (∀ r : ℚ, 2 * r ^ 2 - 7 * r + 3 = 0 ↔ r = 3 ∨ r = 1 / 2) ∧
    IsIntegral ℤ ((3 : ℚ) : ℂ) ∧ ¬ IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) ∧
    (¬ ∀ r : ℚ, 2 * r ^ 2 - 7 * r + 3 = 0 → IsIntegral ℤ (r : ℂ)) ∧
    (¬ ∀ r : ℚ, 2 * r ^ 2 - 7 * r + 3 = 0 → ¬ IsIntegral ℤ (r : ℂ)) := by
  have h3 : IsIntegral ℤ ((3 : ℚ) : ℂ) := (whole_rat 3).2 ⟨3, by norm_num⟩
  have h2 : ¬ IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) := by
    rw [whole_rat]
    rintro ⟨n, hn⟩
    have : (1 : ℚ) = 2 * n := by linarith
    have : (1 : ℤ) = 2 * n := by exact_mod_cast this
    omega
  refine ⟨by ring, fun r => ?_, h3, h2, fun h => h2 (h _ (by norm_num)),
    fun h => h _ (by norm_num) h3⟩
  rw [show 2 * r ^ 2 - 7 * r + 3 = (r - 3) * (2 * r - 1) by ring, mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- The first, the third and the fifth number are whole and the second and the fourth are not. The
equations of the explanation hold, the two minimal polynomials are the ones that it names, and they
have the coefficients `-3/2` and `-6/5`. -/
theorem mark_whole (a b c d e : ℂ)
    (ha : a = (1 + (√13 : ℝ)) / 2) (hb : b = (1 + (√7 : ℝ)) / 2)
    (hc : c = ((√2 : ℝ) + (√6 : ℝ)) / 2) (hd : d = (3 + 4 * Complex.I) / 5)
    (he : e = 1 / ((√2 : ℝ) - 1)) :
    (IsIntegral ℤ a ∧ ¬ IsIntegral ℤ b ∧ IsIntegral ℤ c ∧ ¬ IsIntegral ℤ d ∧ IsIntegral ℤ e) ∧
    a ^ 2 - a - 3 = 0 ∧
    (c ^ 2 = (8 + 2 * (√12 : ℝ)) / 4 ∧ c ^ 2 = 2 + (√3 : ℝ) ∧ (c ^ 2 - 2) ^ 2 - 3 = 0 ∧
      c ^ 4 - 4 * c ^ 2 + 1 = 0) ∧
    (e = 1 + (√2 : ℝ) ∧ e ^ 2 - 2 * e - 1 = 0) ∧
    minpoly ℚ b = X ^ 2 - X - C (3 / 2) ∧
    minpoly ℚ d = X ^ 2 - C (6 / 5) * X + 1 ∧
    d ^ 2 = (-7 + 24 * Complex.I) / 25 := by
  have s13 : ((√13 : ℝ) : ℂ) ^ 2 = 13 := by simpa using sq_root (d := 13) (by norm_num)
  have s7 : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by simpa using sq_root (d := 7) (by norm_num)
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by simpa using sq_root (d := 2) (by norm_num)
  have s3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by simpa using sq_root (d := 3) (by norm_num)
  have s6 : ((√6 : ℝ) : ℂ) = (√2 : ℝ) * (√3 : ℝ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have s12 : ((√12 : ℝ) : ℂ) = 2 * (√3 : ℝ) := by
    have : √(12 : ℝ) = 2 * √3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [this]; push_cast; ring
  have ea : a ^ 2 - a - 3 = 0 := by rw [ha]; linear_combination s13 / 4
  have ec : c ^ 2 = 2 + (√3 : ℝ) := by
    rw [hc, s6]; linear_combination (1 + (√3 : ℝ)) ^ 2 / 4 * s2 + s3 / 2
  have ec' : (c ^ 2 - 2) ^ 2 - 3 = 0 := by rw [ec]; linear_combination s3
  have h1 : ((√2 : ℝ) : ℂ) - 1 ≠ 0 := by
    intro h
    have h' : ((√2 : ℝ) : ℂ) = 1 := by linear_combination h
    rw [h'] at s2
    norm_num at s2
  have ee : e = 1 + (√2 : ℝ) := by
    rw [he, div_eq_iff h1]; linear_combination -s2
  have ee' : e ^ 2 - 2 * e - 1 = 0 := by rw [ee]; linear_combination s2
  have eb : b ^ 2 - (1 : ℚ) * b + (-(3 / 2) : ℚ) = 0 := by
    rw [hb]; push_cast; linear_combination s7 / 4
  have rb (r : ℚ) : (r : ℂ) ≠ b := by
    have := not_rat (by exact_mod_cast irr (p := 7) (by norm_num) : Irrational √(7 : ℝ))
      (1 / 2) (b := 1 / 2) (by norm_num) r
    intro h
    apply this
    rw [h, hb]; push_cast; ring
  have ed : d ^ 2 - (6 / 5 : ℚ) * d + (1 : ℚ) = 0 := by
    rw [hd]; push_cast; linear_combination 16 / 25 * Complex.I_sq
  have rd (r : ℚ) : (r : ℂ) ≠ d := by
    intro h
    have := congrArg Complex.im h
    rw [hd] at this
    norm_num at this
  refine ⟨⟨⟨X ^ 2 - X - C 3, by monicity!, by simpa using ea⟩, ?_,
    ⟨X ^ 4 - 4 * X ^ 2 + 1, by monicity!, ?_⟩, ?_,
    ⟨X ^ 2 - 2 * X - 1, by monicity!, by simpa using ee'⟩⟩, ea,
    ⟨by rw [ec, s12]; ring, ec, ec', by linear_combination ec'⟩, ⟨ee, ee'⟩, ?_, ?_, ?_⟩
  · rw [quad_whole eb rb]
    rintro ⟨-, n, hn⟩
    have : (-3 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (-3 : ℚ) = 2 * n)
    omega
  · simp
    linear_combination ec'
  · rw [quad_whole ed rd]
    rintro ⟨⟨n, hn⟩, -⟩
    have : (6 : ℤ) = 5 * n := by exact_mod_cast (by linarith : (6 : ℚ) = 5 * n)
    omega
  · rw [quad_minpoly eb rb, C_neg]; simp [sub_eq_add_neg]
  · rw [quad_minpoly ed rd]; simp
  · rw [hd]; linear_combination 16 / 25 * Complex.I_sq

/-- If `x` is rational and `x³ - x` is an integer, then `x` is an integer. More generally a rational
root of a polynomial with integer coefficients and leading coefficient `1` is an integer, and `x` is
a root of `X³ - X - c`. -/
theorem fraction_in_equation :
    (∀ x : ℚ, (∃ c : ℤ, x ^ 3 - x = c) → ∃ n : ℤ, x = n) ∧
    (∀ c : ℤ, (X ^ 3 - X - C c : ℤ[X]).Monic) ∧
    (∀ (x : ℚ) (c : ℤ), x ^ 3 - x = c → aeval x (X ^ 3 - X - C c : ℤ[X]) = 0) ∧
    (∀ (p : ℤ[X]) (x : ℚ), p.Monic → aeval x p = 0 → ∃ n : ℤ, x = n) := by
  have hm (c : ℤ) : (X ^ 3 - X - C c : ℤ[X]).Monic := by monicity!
  have hr (x : ℚ) (c : ℤ) (h : x ^ 3 - x = c) : aeval x (X ^ 3 - X - C c : ℤ[X]) = 0 := by
    simp [h]
  have key (p : ℤ[X]) (x : ℚ) (hp : p.Monic) (h : aeval x p = 0) : ∃ n : ℤ, x = n := by
    refine (whole_rat x).1 ?_
    simpa using IsIntegral.algebraMap (B := ℂ) (⟨p, hp, h⟩ : IsIntegral ℤ x)
  exact ⟨fun x ⟨c, hc⟩ => key _ x (hm c) (hr x c hc), hm, hr, key⟩

/-- The smallest integers `c ≥ 1` are `1`, `3` and `6`. In more detail: the first number is a root of
`X² - X - 1`; an integer multiple `c(2/3 + √2)` is a root of `X² - (4c/3)X - 14c²/9` and is whole
exactly if `3` divides `c`; an integer multiple `c/√12` is whole exactly if `c²/12` is an integer, and
exactly if `6` divides `c`. The third number is a root of `12X² - 1`. -/
theorem smallest_multiplier (u v w : ℂ)
    (hu : u = (1 + (√5 : ℝ)) / 2) (hv : v = 2 / 3 + (√2 : ℝ)) (hw : w = 1 / (√12 : ℝ)) :
    (IsLeast {c : ℤ | 1 ≤ c ∧ IsIntegral ℤ (c * u)} 1 ∧
      IsLeast {c : ℤ | 1 ≤ c ∧ IsIntegral ℤ (c * v)} 3 ∧
      IsLeast {c : ℤ | 1 ≤ c ∧ IsIntegral ℤ (c * w)} 6) ∧
    u ^ 2 - u - 1 = 0 ∧
    (∀ c : ℤ, (c * v) ^ 2 - 4 * c / 3 * (c * v) - 14 * c ^ 2 / 9 = 0) ∧
    (∀ c : ℤ, IsIntegral ℤ (c * v) ↔ 3 ∣ c) ∧
    (∀ c : ℤ, (c * w) ^ 2 = c ^ 2 / 12) ∧
    (∀ c : ℤ, IsIntegral ℤ (c * w) ↔ ∃ n : ℤ, (c ^ 2 / 12 : ℚ) = n) ∧
    (∀ c : ℤ, IsIntegral ℤ (c * w) ↔ 6 ∣ c) ∧
    12 * w ^ 2 - 1 = 0 := by
  have s5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by simpa using sq_root (d := 5) (by norm_num)
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by simpa using sq_root (d := 2) (by norm_num)
  have s12 : ((√12 : ℝ) : ℂ) ^ 2 = 12 := by simpa using sq_root (d := 12) (by norm_num)
  have eu : u ^ 2 - u - 1 = 0 := by rw [hu]; linear_combination s5 / 4
  have ev (c : ℤ) : (c * v) ^ 2 - 4 * c / 3 * (c * v) - 14 * c ^ 2 / 9 = 0 := by
    rw [hv]; linear_combination (c : ℂ) ^ 2 * s2
  have ew : w ^ 2 = 1 / 12 := by rw [hw, div_pow, s12, one_pow]
  have ew' (c : ℤ) : (c * w) ^ 2 = c ^ 2 / 12 := by rw [mul_pow, ew]; ring
  have wv (c : ℤ) : IsIntegral ℤ (c * v) ↔ 3 ∣ c := by
    constructor
    · intro h
      by_cases h0 : c = 0
      · simp [h0]
      have hr (r : ℚ) : (r : ℂ) ≠ c * v := by
        have := not_rat irrational_sqrt_two (c * (2 / 3)) (b := c) (by exact_mod_cast h0) r
        intro h
        apply this
        rw [h, hv]; push_cast; ring
      have e : (c * v) ^ 2 - ((4 * c / 3 : ℚ) : ℂ) * (c * v) + ((-(14 * c ^ 2 / 9) : ℚ) : ℂ) = 0 := by
        push_cast; linear_combination ev c
      obtain ⟨⟨n, hn⟩, -⟩ := (quad_whole e hr).1 h
      have : 4 * c = 3 * n := by exact_mod_cast (by linarith : (4 * c : ℚ) = 3 * n)
      omega
    · rintro ⟨k, rfl⟩
      refine ⟨X ^ 2 - C (4 * k) * X - C (14 * k ^ 2), by monicity!, ?_⟩
      have := ev (3 * k)
      simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C, algebraMap_int_eq,
        Int.coe_castRingHom]
      push_cast at this ⊢
      linear_combination this
  have ww (c : ℤ) : IsIntegral ℤ (c * w) ↔ ∃ n : ℤ, (c ^ 2 / 12 : ℚ) = n := by
    constructor
    · intro h
      refine (whole_rat _).1 ?_
      have := h.pow 2
      rw [ew'] at this
      simpa using this
    · rintro ⟨n, hn⟩
      refine ⟨X ^ 2 - C n, by monicity!, ?_⟩
      have h1 : (c : ℂ) ^ 2 / 12 = n := by exact_mod_cast congrArg (Rat.cast (K := ℂ)) hn
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, algebraMap_int_eq,
        Int.coe_castRingHom]
      rw [ew', h1, sub_self]
  have w6 (c : ℤ) : IsIntegral ℤ (c * w) ↔ 6 ∣ c := by
    rw [ww]
    constructor
    · rintro ⟨n, hn⟩
      have h : c ^ 2 = 12 * n := by exact_mod_cast (by linarith : (c ^ 2 : ℚ) = 12 * n)
      have h2 : (2 : ℤ) ∣ c := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨6 * n, by rw [h]; ring⟩
      have h3 : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨4 * n, by rw [h]; ring⟩
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨3 * k ^ 2, by push_cast; ring⟩
  refine ⟨⟨⟨⟨le_rfl, X ^ 2 - X - C 1, by monicity!, by simpa using eu⟩, fun c hc => hc.1⟩,
    ⟨⟨by norm_num, (wv 3).2 dvd_rfl⟩, fun c hc => Int.le_of_dvd (by linarith [hc.1]) ((wv c).1 hc.2)⟩,
    ⟨⟨by norm_num, (w6 6).2 dvd_rfl⟩, fun c hc => Int.le_of_dvd (by linarith [hc.1]) ((w6 c).1 hc.2)⟩⟩,
    eu, ev, wv, ew', ww, w6, by rw [ew]; norm_num⟩

/-- The three rational coordinates of the powers of a root of an irreducible cubic exist and are
unique; if one denominator is enough for all powers, all coordinates are integers and `α` is
whole. -/
theorem cubic_coordinates {p : ℚ[X]} (hp : Irreducible p) (h3 : p.natDegree = 3) {α : ℂ}
    (h0 : aeval α p = 0) :
    (∀ k : ℕ, ∃! t : ℚ × ℚ × ℚ, α ^ k = t.1 + t.2.1 * α + t.2.2 * α ^ 2) ∧
    ∀ x y z : ℕ → ℚ, (∀ k, α ^ k = x k + y k * α + z k * α ^ 2) →
      (IsIntegral ℤ α ↔ ∃ N : ℤ, 1 ≤ N ∧ ∀ k, (∃ a : ℤ, N * x k = a) ∧ (∃ b : ℤ, N * y k = b) ∧
        ∃ c : ℤ, N * z k = c) ∧
      (IsIntegral ℤ α →
        ∀ k, (∃ a : ℤ, x k = a) ∧ (∃ b : ℤ, y k = b) ∧ ∃ c : ℤ, z k = c) := by
  have hg : Generates α (p * C p.leadingCoeff⁻¹) :=
    generates_of_irreducible (monic_mul_leadingCoeff_inv hp.ne_zero)
      (irreducible_mul_leadingCoeff_inv.2 hp) (by rw [map_mul, h0, zero_mul])
  have hn : (p * C p.leadingCoeff⁻¹).natDegree = 3 := by
    rw [natDegree_mul_leadingCoeff_inv _ hp.ne_zero, h3]
  obtain ⟨-, hu, hb⟩ := whole_powers hg hn
  constructor
  · intro k
    obtain ⟨t, ht, huniq⟩ := hu k
    refine ⟨(t 0, t 1, t 2), by simpa [Fin.sum_univ_three] using ht, ?_⟩
    rintro ⟨a, b, c⟩ h
    have := huniq ![a, b, c] (by simpa [Fin.sum_univ_three] using h)
    rw [← this]
    simp
  · intro x y z h
    obtain ⟨h1, h2⟩ := hb (fun k => ![x k, y k, z k]) (fun k => by
      simpa [Fin.sum_univ_three] using h k)
    simp only [Fin.forall_fin_succ, eq_comm (a := ((_ : ℤ) : ℚ))] at h1 h2
    simpa using And.intro h1 h2

/-- `X³ - 2` is irreducible over the rational numbers. -/
theorem cubic_irreducible : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
  have hmon : (X ^ 3 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 three_ne_zero
  have hdeg : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]; norm_num) hdeg.le]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
  have hq : q ^ 3 = 2 := by
    have := (mem_roots hmon.ne_zero).1 hq
    simpa [sub_eq_zero] using this
  obtain ⟨n, rfl⟩ := fraction_in_equation.2.2.2 (X ^ 3 - C 2) q
    (monic_X_pow_sub_C 2 three_ne_zero) (by simp [hq, map_ofNat])
  have hn : n ^ 3 = 2 := by exact_mod_cast hq
  have h1 : 1 < n := by by_contra! hc; nlinarith [sq_nonneg (n + 1), sq_nonneg n]
  nlinarith [sq_nonneg (n - 1), sq_nonneg n]

/-- For every root `α` of an irreducible rational polynomial of degree `3`: the coordinates exist and
are unique, and if `10x_k, 10y_k, 10z_k` are integers for all `k`, then all `x_k, y_k, z_k` are
integers, `α` and `10α` are whole. The condition does not make `α` an integer: `α = ∛2` satisfies it.
And it says something about `α`: `α = ∛2/2` does not satisfy it. -/
theorem one_denominator :
    (∀ (p : ℚ[X]) (α : ℂ), Irreducible p → p.natDegree = 3 → aeval α p = 0 →
      (∀ k : ℕ, ∃! t : ℚ × ℚ × ℚ, α ^ k = t.1 + t.2.1 * α + t.2.2 * α ^ 2) ∧
      ∀ x y z : ℕ → ℚ, (∀ k, α ^ k = x k + y k * α + z k * α ^ 2) →
        (∀ k, (∃ a : ℤ, 10 * x k = a) ∧ (∃ b : ℤ, 10 * y k = b) ∧ ∃ c : ℤ, 10 * z k = c) →
        (∀ k, (∃ a : ℤ, x k = a) ∧ (∃ b : ℤ, y k = b) ∧ ∃ c : ℤ, z k = c) ∧
        IsIntegral ℤ α ∧ IsIntegral ℤ (10 * α) ∧ ∀ i, ∃ c : ℤ, (minpoly ℚ α).coeff i = c) ∧
    -- the condition holds for the real cube root of 2, which is not an integer
    (∃ α : ℂ, α = ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) ∧ aeval α (X ^ 3 - C 2 : ℚ[X]) = 0 ∧
      Irreducible (X ^ 3 - C 2 : ℚ[X]) ∧ (¬ ∃ n : ℤ, α = n) ∧
      ∃ x y z : ℕ → ℚ, (∀ k, α ^ k = x k + y k * α + z k * α ^ 2) ∧
        ∀ k, (∃ a : ℤ, 10 * x k = a) ∧ (∃ b : ℤ, 10 * y k = b) ∧ ∃ c : ℤ, 10 * z k = c) ∧
    -- there are roots of irreducible cubics for which it fails
    (∃ (p : ℚ[X]) (α : ℂ), Irreducible p ∧ p.natDegree = 3 ∧ aeval α p = 0 ∧
      ∀ x y z : ℕ → ℚ, (∀ k, α ^ k = x k + y k * α + z k * α ^ 2) →
        ¬ ∀ k, (∃ a : ℤ, 10 * x k = a) ∧ (∃ b : ℤ, 10 * y k = b) ∧ ∃ c : ℤ, 10 * z k = c) := by
  have hcube : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = 2 := by
    have h : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact_mod_cast congrArg Complex.ofReal h
  have hdeg : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  refine ⟨fun p α hp h3 h0 => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := cubic_coordinates hp h3 h0
    refine ⟨h1, fun x y z h h10 => ?_⟩
    obtain ⟨h4, h5⟩ := h2 x y z h
    have hw := h4.2 ⟨10, by norm_num, by exact_mod_cast h10⟩
    refine ⟨h5 hw, hw, by simpa using mul_whole (int_whole 10) hw, fun i => ?_⟩
    have hi : IsIntegral ℚ α := hw.tower_top
    obtain ⟨m, hm, -⟩ := exists_unique_generator (K := ℚ) (a := α) hi.isAlgebraic
    have e : minpoly ℚ α = m := eq_of_monic_of_associated (minpoly.monic hi) hm.1
      (associated_of_dvd_dvd (minpoly.dvd ℚ α (root hm)) ((hm.2 _).1 (minpoly.aeval ℚ α)))
    obtain ⟨c, hc⟩ := step3 hm hw i
    exact ⟨c, by rw [e, hc]⟩
  · refine ⟨_, rfl, by simp [hcube, map_ofNat, -one_div], cubic_irreducible, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      rw [hn] at hcube
      have hn : n ^ 3 = 2 := by exact_mod_cast hcube
      have h1 : 1 < n := by by_contra! hc; nlinarith [sq_nonneg (n + 1), sq_nonneg n]
      nlinarith [sq_nonneg (n - 1), sq_nonneg n]
    · obtain ⟨h1, h2⟩ := cubic_coordinates cubic_irreducible hdeg
        (α := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) (by simp [hcube, map_ofNat, -one_div])
      choose t ht _ using h1
      refine ⟨fun k => (t k).1, fun k => (t k).2.1, fun k => (t k).2.2, ht, fun k => ?_⟩
      have hw : IsIntegral ℤ (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) :=
        ⟨X ^ 3 - C 2, monic_X_pow_sub_C 2 three_ne_zero, by simp [hcube, map_ofNat, -one_div]⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := (h2 _ _ _ ht).2 hw k
      exact ⟨⟨10 * a, by simp [ha]⟩, ⟨10 * b, by simp [hb]⟩,
        10 * c, by simp [hc]⟩
  · set θ : ℂ := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)
    -- `θ/2` is a root of the minimal polynomial `X³ - 1/4`
    have hroot (q : ℚ) : q ^ 3 ≠ 1 / 4 := by
      intro hq
      have h2 : (2 * q) ^ 3 = 2 := by rw [mul_pow, hq]; norm_num
      obtain ⟨n, hn⟩ := fraction_in_equation.2.2.2 (X ^ 3 - C 2) (2 * q)
        (monic_X_pow_sub_C 2 three_ne_zero) (by simp [h2, map_ofNat])
      rw [hn] at h2
      have hn : n ^ 3 = 2 := by exact_mod_cast h2
      have h1 : 1 < n := by by_contra! hc; nlinarith [sq_nonneg (n + 1), sq_nonneg n]
      nlinarith [sq_nonneg (n - 1), sq_nonneg n]
    have hmon : (X ^ 3 - C (1 / 4) : ℚ[X]).Monic := monic_X_pow_sub_C _ three_ne_zero
    have hdeg' : (X ^ 3 - C (1 / 4) : ℚ[X]).natDegree = 3 := by compute_degree!
    have hirr : Irreducible (X ^ 3 - C (1 / 4) : ℚ[X]) := by
      rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg']; norm_num) hdeg'.le]
      refine Multiset.eq_zero_of_forall_notMem fun q hq => hroot q ?_
      have := (mem_roots hmon.ne_zero).1 hq
      simpa [sub_eq_zero] using this
    have h4 : (θ / 2) ^ 3 = ((1 / 4 : ℚ) : ℂ) := by rw [div_pow, hcube]; norm_num
    have h0 : aeval (θ / 2) (X ^ 3 - C (1 / 4) : ℚ[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, h4, eq_ratCast, sub_self]
    refine ⟨_, θ / 2, hirr, hdeg', h0, fun x y z h h10 => ?_⟩
    have hw := ((cubic_coordinates hirr hdeg' h0).2 x y z h).1.2
      ⟨10, by norm_num, by exact_mod_cast h10⟩
    have := hw.pow 3
    rw [h4, whole_rat] at this
    obtain ⟨n, hn⟩ := this
    have : (1 : ℤ) = 4 * n := by exact_mod_cast (by linarith : (1 : ℚ) = 4 * n)
    omega

/-- There is a whole number `x + y s` with rational numbers `x`, `y` that are not both integers. -/
def HasHalves (s : ℂ) : Prop :=
  ∃ x y : ℚ, IsIntegral ℤ (x + y * s) ∧ ¬ ((∃ a : ℤ, x = a) ∧ ∃ b : ℤ, y = b)

/-- Let `d ≠ 1` be an integer that is not divisible by a square greater than `1`, and `s` a complex
number with `s² = d`. A whole number `x + y s` with rational `x`, `y` that are not both integers exists
exactly if `4` divides `d - 1`. -/
theorem halves_iff (d : ℤ) (h1 : d ≠ 1) (sf : Squarefree d) (s : ℂ) (hs : s ^ 2 = d) :
    HasHalves s ↔ 4 ∣ d - 1 := by
  have h0 : d ≠ 0 := sf.ne_zero
  -- `s` is not rational
  have hr (r : ℚ) : (r : ℂ) ≠ s := by
    rintro rfl
    have hq : r ^ 2 = d := by exact_mod_cast hs
    obtain ⟨n, rfl⟩ := fraction_in_equation.2.2.2 (X ^ 2 - C d) r
      (monic_X_pow_sub_C d two_ne_zero) (by simp [hq])
    have hn : n ^ 2 = d := by exact_mod_cast hq
    have hu := Int.isUnit_iff.1 (sf n ⟨1, by rw [← hn]; ring⟩)
    apply h1
    rcases hu with rfl | rfl <;> simpa using hn.symm
  constructor
  · rintro ⟨x, y, hi, hne⟩
    by_contra h4
    by_cases hy : y = 0
    · subst hy
      apply hne
      refine ⟨(whole_rat x).1 (by simpa using hi), 0, by simp⟩
    have hz (r : ℚ) : (r : ℂ) ≠ x + y * s := by
      intro h
      have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
      refine hr ((r - x) / y) ?_
      push_cast
      rw [h]
      field_simp
      ring
    have e : ((x : ℂ) + y * s) ^ 2 - ((2 * x : ℚ) : ℂ) * (x + y * s) + ((x ^ 2 - d * y ^ 2 : ℚ) : ℂ)
        = 0 := by
      push_cast; linear_combination (y : ℂ) ^ 2 * hs
    obtain ⟨⟨u, hu⟩, n, hn⟩ := (quad_whole e hz).1 hi
    have hb := (Arche.Lessons.QuadraticIdeals.Integers.integers d h0 sf x y).2.1.1 ⟨u, n, hu, hn⟩
    rw [Arche.Lessons.QuadraticIdeals.Integers.basis, ite_eq_right (by omega)] at hb
    obtain ⟨a, b, ha, hb⟩ := hb
    exact hne ⟨⟨a, ha⟩, b, hb⟩
  · rintro ⟨k, hk⟩
    refine ⟨1 / 2, 1 / 2, ⟨X ^ 2 - X - C k, by monicity!, ?_⟩, ?_⟩
    · have hk' : (d : ℂ) - 1 = 4 * k := by exact_mod_cast hk
      simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, algebraMap_int_eq,
        Int.coe_castRingHom]
      push_cast
      linear_combination hs / 4 + hk' / 4
    · rintro ⟨⟨a, ha⟩, -⟩
      have : (1 : ℤ) = 2 * a := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * a)
      omega

/-- Let `s` be a complex square root of `d`, either of the two. Whole numbers `x + y s` with rational
`x`, `y` that are not both integers exist for `d = -7` and `d = 17`, and not for `6`, `-5` and `-1`.
None of the five numbers is divisible by a square greater than `1`, and for every such `d ≠ 1` they
exist exactly if `4` divides `d - 1`. -/
theorem which_have_halves :
    ((∀ s : ℂ, s ^ 2 = -7 → HasHalves s) ∧ (∀ s : ℂ, s ^ 2 = 6 → ¬ HasHalves s) ∧
      (∀ s : ℂ, s ^ 2 = -5 → ¬ HasHalves s) ∧ (∀ s : ℂ, s ^ 2 = 17 → HasHalves s) ∧
      (∀ s : ℂ, s ^ 2 = -1 → ¬ HasHalves s)) ∧
    (∀ d ∈ ({-7, 6, -5, 17, -1} : Finset ℤ), ∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) ∧
    (∀ d : ℤ, d ≠ 1 → (∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) →
      ∀ s : ℂ, s ^ 2 = d → (HasHalves s ↔ 4 ∣ d - 1)) := by
  have hsf (d : ℤ) (h : ∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) : Squarefree d := by
    intro x hx
    have h0 : d ≠ 0 := by rintro rfl; exact h 2 (by norm_num) (dvd_zero _)
    have hx0 : x ≠ 0 := by rintro rfl; exact h0 (by simpa using hx)
    have h' : ¬ 1 < |x| := fun hlt => h |x| hlt (by rw [sq_abs, sq]; exact hx)
    have := abs_pos.2 hx0
    exact Int.isUnit_iff_abs_eq.2 (by omega)
  have key (d : ℤ) (h1 : d ≠ 1) (h : ∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) (s : ℂ)
      (hs : s ^ 2 = d) : HasHalves s ↔ 4 ∣ d - 1 := halves_iff d h1 (hsf d h) s hs
  have five : ∀ d ∈ ({-7, 6, -5, 17, -1} : Finset ℤ), ∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d := by
    intro d hd n hn hdvd
    have hle : n ^ 2 ≤ 17 := by
      have h2 := Int.natAbs_le_of_dvd_ne_zero hdvd (by rintro rfl; simp at hd)
      have h3 : d.natAbs ≤ 17 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
      have := sq_nonneg n
      omega
    have hn4 : n ≤ 4 := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    interval_cases n <;> omega
  refine ⟨⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩,
    five, key⟩
  · exact (key (-7) (by norm_num) (five _ (by decide)) s (by simpa using hs)).2 (by decide)
  · exact fun h => absurd
      ((key 6 (by norm_num) (five _ (by decide)) s (by simpa using hs)).1 h) (by decide)
  · exact fun h => absurd
      ((key (-5) (by norm_num) (five _ (by decide)) s (by simpa using hs)).1 h) (by decide)
  · exact (key 17 (by norm_num) (five _ (by decide)) s (by simpa using hs)).2 (by decide)
  · exact fun h => absurd
      ((key (-1) (by norm_num) (five _ (by decide)) s (by simpa using hs)).1 h) (by decide)

/-- With `ω = (1 + √21)/2` and integers `a`, `b`, the equation `(5 + 3√21)/2 = a + bω` holds exactly
if `a = 1` and `b = 3`. The coefficient of `√21` in `a + bω` is `b/2`. -/
theorem in_the_basis (ω : ℝ) (hω : ω = (1 + √21) / 2) :
    (∀ a b : ℤ, (5 + 3 * √21) / 2 = a + b * ω ↔ a = 1 ∧ b = 3) ∧
    (∀ a b : ℤ, a + b * ω = (a + b / 2) + b / 2 * √21) := by
  have h2 (a b : ℤ) : a + b * ω = (a + b / 2) + b / 2 * √21 := by rw [hω]; ring
  have hi : Irrational √(21 : ℝ) := by
    have : ¬ IsSquare (21 : ℕ) := by
      rintro ⟨r, hr⟩
      have : r ≤ 4 := by nlinarith
      interval_cases r <;> omega
    exact_mod_cast irrational_sqrt_natCast_iff.2 this
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, h2⟩
  · rw [h2] at h
    have hb : b = 3 := by
      by_contra hne
      have hne' : (b : ℝ) - 3 ≠ 0 := by
        intro h0
        exact hne (by exact_mod_cast (by linarith : (b : ℝ) = 3))
      refine hi ⟨(5 - 2 * a - b) / (b - 3), ?_⟩
      push_cast
      rw [div_eq_iff hne']
      linarith
    subst hb
    push_cast at h
    exact ⟨by exact_mod_cast (by linarith : (a : ℝ) = 1), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [hω]; push_cast; ring

end Arche.Drills.Items.WhichNumbersAreWhole
