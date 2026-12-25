import Arche.Drills.Claims.ShortestEquation

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/fld.extensions.minimal-polynomial.yaml`.

`minpoly K a` is Mathlib's minimal polynomial: if some polynomial over `K`, not `0`, vanishes at `a`
(`IsIntegral K a`), it is the polynomial of least degree with leading coefficient `1` that vanishes at
`a`; otherwise it is `0`. The value `f(a)` is `aeval a f`, and `K⟮a⟯` is the smallest field that contains
`K` and `a`.
-/

namespace Arche.Drills.Items.ShortestEquation

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions
open Arche.Drills.Claims Arche.Drills.Claims.ShortestEquation

universe u v

noncomputable section

/-! ### Is it the shortest? -/

/-- A product of two polynomials of degree at least `1` is not irreducible. -/
theorem product_splits {K : Type u} [Field K] {p g h : K[X]} (e : p = g * h) (hg : g.natDegree ≠ 0)
    (hh : h.natDegree ≠ 0) : ¬Irreducible p := fun irr =>
  (irr.isUnit_or_isUnit e).elim (fun u => hg (natDegree_eq_zero_of_isUnit u))
    (fun u => hh (natDegree_eq_zero_of_isUnit u))

/-- A cubic `X³ + bX + c` with whole `b` and `c`, where `b` and `c` are odd, has no rational root. -/
theorem no_rational_root (b c : ℤ) (hb : Odd b) (hc : Odd c) (x : ℚ) : x ^ 3 + b * x + c ≠ 0 := by
  intro h
  have ix : IsIntegral ℤ x := by
    refine ⟨X ^ 3 + C b * X + C c, by monicity!, ?_⟩
    rw [← aeval_def]
    simpa using h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ix
  have hn : n ^ 3 + b * n + c = 0 := by
    simp only [eq_intCast] at h
    exact_mod_cast h
  have odd : Odd (n ^ 3 + b * n + c) := by
    rcases Int.even_or_odd n with e | o
    · exact ((e.pow_of_ne_zero three_ne_zero).add (e.mul_left b)).add_odd hc
    · exact (o.pow.add_odd (hb.mul o)).add_odd hc
  rw [hn] at odd
  exact absurd odd (by decide)

theorem plus_irreducible : Irreducible (X ^ 3 + X + 1 : ℚ[X]) :=
  no_root_irreducible _ (Or.inr (by compute_degree!)) fun x hx =>
    no_rational_root 1 1 odd_one odd_one x (by simpa using hx)

theorem minus_irreducible : Irreducible (X ^ 3 - X - 1 : ℚ[X]) :=
  no_root_irreducible _ (Or.inr (by compute_degree!)) fun x hx =>
    no_rational_root (-1) (-1) (by decide) (by decide) x (by
      simp only [eval_sub, eval_pow, eval_X, eval_one] at hx
      push_cast
      linear_combination hx)

/-- A polynomial over `ℚ` of degree at least `1` with leading coefficient `1` is the minimal polynomial of
some complex number exactly when it is irreducible, and then it is that of each of its complex roots. -/
theorem minimal_iff (p : ℚ[X]) (monic : p.Monic) (deg : p.natDegree ≠ 0) :
    ((∃ z : ℂ, minpoly ℚ z = p) ↔ Irreducible p) ∧
    (Irreducible p ↔ ∀ z : ℂ, aeval z p = 0 → minpoly ℚ z = p) := by
  have ex : ∃ z : ℂ, aeval z p = 0 :=
    IsAlgClosed.exists_aeval_eq_zero ℂ p fun h => deg (natDegree_eq_of_degree_eq_some h)
  have irr (z : ℂ) (h : minpoly ℚ z = p) : Irreducible p := by
    have : IsIntegral ℚ z := by
      by_contra n
      exact monic.ne_zero (h ▸ minpoly.eq_zero n)
    exact h ▸ minpoly.irreducible this
  have all (h : Irreducible p) (z : ℂ) (hz : aeval z p = 0) : minpoly ℚ z = p :=
    by_irreducible monic h hz
  obtain ⟨w, hw⟩ := ex
  exact ⟨⟨fun ⟨z, h⟩ => irr z h, fun h => ⟨w, all h w hw⟩⟩, all, fun h => irr w (h w hw)⟩

/-- Drill `fld.extensions.minimal-polynomial/which-are-minimal`. `X² - 3` and `X³ + X + 1` are minimal
polynomials over `ℚ` of complex numbers. `X² - 9 = (X - 3)(X + 3)`, `X³ - 8`, which has the factor `X - 2`,
and `X⁴ + X² = X²(X² + 1)` are not. A polynomial of degree at least `1` with leading coefficient `1` is the
minimal polynomial of each of its complex roots exactly when it is irreducible. -/
theorem which_are_minimal :
    ((¬∃ z : ℂ, minpoly ℚ z = X ^ 2 - 9) ∧ (∃ z : ℂ, minpoly ℚ z = X ^ 2 - 3) ∧
      (¬∃ z : ℂ, minpoly ℚ z = X ^ 3 - 8) ∧ (∃ z : ℂ, minpoly ℚ z = X ^ 3 + X + 1) ∧
      ¬∃ z : ℂ, minpoly ℚ z = X ^ 4 + X ^ 2) ∧
    ((X ^ 2 - 9 : ℚ[X]) = (X - 3) * (X + 3) ∧ (X - 2 : ℚ[X]) ∣ X ^ 3 - 8 ∧
      (X ^ 4 + X ^ 2 : ℚ[X]) = X ^ 2 * (X ^ 2 + 1)) ∧
    (∀ x : ℚ, x ^ 3 + x + 1 ≠ 0) ∧
    (∀ p : ℚ[X], p.Monic → p.natDegree ≠ 0 →
      (Irreducible p ↔ ∀ z : ℂ, aeval z p = 0 → minpoly ℚ z = p)) := by
  have f1 : (X ^ 2 - 9 : ℚ[X]) = (X - 3) * (X + 3) := by ring
  have f2 : (X ^ 3 - 8 : ℚ[X]) = (X - 2) * (X ^ 2 + 2 * X + 4) := by ring
  have f3 : (X ^ 4 + X ^ 2 : ℚ[X]) = X ^ 2 * (X ^ 2 + 1) := by ring
  have deg {p : ℚ[X]} {n : ℕ} (h : p.natDegree = n + 1) : p.natDegree ≠ 0 := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨f1, ⟨_, f2⟩, f3⟩,
    fun x h => no_rational_root 1 1 odd_one odd_one x (by simpa using h),
    fun p m d => (minimal_iff p m d).2⟩
  · rw [(minimal_iff _ (by monicity!) (deg (n := 1) (by compute_degree!))).1]
    exact product_splits f1 (deg (n := 0) (by compute_degree!)) (deg (n := 0) (by compute_degree!))
  · rw [(minimal_iff _ (by monicity!) (deg (n := 1) (by compute_degree!))).1]
    exact C_nat ℚ 3 ▸ FalseFinite.irreducible_X_pow_sub Nat.prime_three two_ne_zero
  · rw [(minimal_iff _ (by monicity!) (deg (n := 2) (by compute_degree!))).1]
    exact product_splits f2 (deg (n := 0) (by compute_degree!)) (deg (n := 1) (by compute_degree!))
  · rw [(minimal_iff _ (by monicity!) (deg (n := 2) (by compute_degree!))).1]
    exact plus_irreducible
  · rw [(minimal_iff _ (by monicity!) (deg (n := 3) (by compute_degree!))).1]
    exact product_splits f3 (deg (n := 1) (by compute_degree!)) (deg (n := 1) (by compute_degree!))

theorem one_add_minpoly : minpoly ℚ (1 + √2 : ℝ) = (X - 1) ^ 2 - 2 := by
  have h2 := FourNumbers.sq2
  have e : ((X - 1) ^ 2 - 2 : ℚ[X]) = X ^ 2 - 2 * X - 1 := by ring
  have ns := FourNumbers.ns2
  rw [e]
  refine by_irreducible (by monicity!) (no_root_irreducible _ (Or.inl (by compute_degree!))
    fun x hx => ns ⟨x - 1, ?_⟩) ?_
  · simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at hx
    linear_combination -hx
  · simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination h2

/-- Drill `fld.extensions.minimal-polynomial/degree-of-a-number`. The minimal polynomials over `ℚ` of
`1 + √2`, the real cube root of `5`, `√(3 + 2√2) = 1 + √2` and `√2 · √8 = 4` are `(X - 1)² - 2`, `X³ - 5`,
`(X - 1)² - 2` and `X - 4`. Their degrees are `2`, `3`, `2`, `1`. -/
theorem degree_of_a_number (s : ℝ) (hs : s ^ 3 = 5) :
    (minpoly ℚ (1 + √2 : ℝ) = (X - 1) ^ 2 - 2 ∧ minpoly ℚ s = X ^ 3 - 5 ∧
      √(3 + 2 * √2) = 1 + √2 ∧ minpoly ℚ √(3 + 2 * √2 : ℝ) = (X - 1) ^ 2 - 2 ∧
      √2 * √(8 : ℝ) = 4 ∧ minpoly ℚ (√2 * √(8 : ℝ)) = X - 4) ∧
    (minpoly ℚ (1 + √2 : ℝ)).natDegree = 2 ∧ (minpoly ℚ s).natDegree = 3 ∧
    (minpoly ℚ √(3 + 2 * √2 : ℝ)).natDegree = 2 ∧ (minpoly ℚ (√2 * √(8 : ℝ))).natDegree = 1 := by
  have h2 := FourNumbers.sq2
  have r : √(3 + 2 * √2) = 1 + √2 := by
    rw [show 3 + 2 * √2 = (1 + √2) ^ 2 by linear_combination -h2]
    exact Real.sqrt_sq (by positivity)
  have e : √2 * √(8 : ℝ) = 4 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 * 8 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have m5 : minpoly ℚ s = X ^ 3 - 5 :=
    C_nat ℚ 5 ▸ root_minpoly Nat.prime_five three_ne_zero (x := s) (by simpa using hs)
  have m4 : minpoly ℚ (4 : ℝ) = X - 4 := by
    rw [← map_ofNat (algebraMap ℚ ℝ) 4, minpoly.eq_X_sub_C, map_ofNat]
  have d2 : ((X - 1) ^ 2 - 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine ⟨⟨one_add_minpoly, m5, r, by rw [r, one_add_minpoly], e, by rw [e, m4]⟩,
    by rw [one_add_minpoly, d2], by rw [m5]; compute_degree!, by rw [r, one_add_minpoly, d2],
    by rw [e, m4]; compute_degree!⟩

/-- Drill `fld.extensions.minimal-polynomial/conjugate`. If a polynomial `f` over `ℚ` vanishes at
`√2 + √3`, it is a multiple of `X⁴ - 10X² + 1`, and it vanishes at `√2 - √3` as well. The converse holds
too. And `(√2 - √3)² = 5 - 2√6`. -/
theorem conjugate (f : ℚ[X]) :
    (aeval (√2 + √(3 : ℝ)) f = 0 → aeval (√2 - √(3 : ℝ)) f = 0) ∧
    (aeval (√2 - √(3 : ℝ)) f = 0 → aeval (√2 + √(3 : ℝ)) f = 0) ∧
    (aeval (√2 + √(3 : ℝ)) f = 0 ↔ X ^ 4 - 10 * X ^ 2 + 1 ∣ f) ∧
    (√2 - √(3 : ℝ)) ^ 2 = 5 - 2 * √6 ∧
    aeval (√2 - √(3 : ℝ)) (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) = 0 := by
  have h2 := FourNumbers.sq2
  have h3 := FourNumbers.sq3
  have root : aeval (√2 - √(3 : ℝ)) (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination (√2 ^ 2 - 4 * √2 * √3 + 6 * √3 ^ 2 - 8) * h2 +
      (√3 ^ 2 - 4 * √2 * √3 + 5) * h3
  have irr : Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) := by
    rw [← sum_minpoly]
    refine minpoly.irreducible ⟨X ^ 4 - 10 * X ^ 2 + 1, by monicity!, ?_⟩
    have := minpoly.aeval ℚ (√2 + √(3 : ℝ))
    rwa [sum_minpoly] at this
  have other : minpoly ℚ (√2 - √(3 : ℝ)) = X ^ 4 - 10 * X ^ 2 + 1 :=
    by_irreducible (by monicity!) irr root
  have same : aeval (√2 + √(3 : ℝ)) f = 0 ↔ aeval (√2 - √(3 : ℝ)) f = 0 := by
    rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, sum_minpoly, other]
  refine ⟨same.1, same.2, by rw [← minpoly.dvd_iff, sum_minpoly], ?_, root⟩
  rw [FourNumbers.root6]
  linear_combination h2 + h3

/-! ### Calculate with an unknown number -/

/-- A polynomial that vanishes at `a` and is shorter than the minimal polynomial is `0`. -/
theorem short_zero {a : ℝ} {p f : ℚ[X]} (h : minpoly ℚ a = p) (root : aeval a f = 0)
    (deg : f.natDegree < p.natDegree) : f = 0 := by
  by_contra f0
  have := natDegree_le_of_dvd (minpoly.dvd ℚ a root) f0
  rw [h] at this
  omega

/-- Drill `fld.extensions.minimal-polynomial/golden-power`. Let `a² = a + 1` for a real number `a`. Then
`a⁶ = pa + q` with rational `p`, `q` only for `p = 8`, `q = 5`, and `1/a² = pa + q` only for `p = -1`,
`q = 2`; and with these numbers both are true. Also `a⁵ = 5a + 3` and `1/a = a - 1`. -/
theorem golden_power (a : ℝ) (h : a ^ 2 = a + 1) :
    (∀ p q : ℚ, a ^ 6 = p * a + q ↔ p = 8 ∧ q = 5) ∧
    (∀ p q : ℚ, 1 / a ^ 2 = p * a + q ↔ p = -1 ∧ q = 2) ∧
    a ^ 5 = 5 * a + 3 ∧ 1 / a = a - 1 := by
  obtain ⟨-, -, a5, ai⟩ := riddle.1 a h
  have a0 : a ≠ 0 := by rintro rfl; norm_num at h
  have a6 : a ^ 6 = 8 * a + 5 := by linear_combination a * a5 + 5 * h
  have a2 : 1 / a ^ 2 = -a + 2 := by
    rw [← one_div_pow, ai]
    linear_combination h
  have both (x y : ℚ) (e : (x : ℝ) * a + y = 0) : x = 0 ∧ y = 0 := by
    have z : C x * X + C y = 0 := short_zero (golden (x := a) (by linear_combination h))
      (by simpa using e) (by
        rw [show (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 by compute_degree!]
        exact natDegree_linear_le.trans_lt one_lt_two)
    exact ⟨by simpa using congrArg (fun q : ℚ[X] => q.coeff 1) z, by simpa using congrArg (fun q : ℚ[X] => q.coeff 0) z⟩
  refine ⟨fun p q => ⟨fun e => ?_, ?_⟩, fun p q => ⟨fun e => ?_, ?_⟩, a5, ai⟩
  · obtain ⟨x, y⟩ := both (p - 8) (q - 5) (by push_cast; linear_combination a6 - e)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simpa using a6
  · obtain ⟨x, y⟩ := both (p + 1) (q - 2) (by push_cast; linear_combination a2 - e)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simpa using a2

/-- Drill `fld.extensions.minimal-polynomial/inverse`. Let `b` be a real number with `b³ = b + 1`. Then
`1/b = u + vb + wb²` with rational `u`, `v`, `w` exactly for `u = -1`, `v = 0`, `w = 1`. The polynomial
`X³ - X - 1` has no rational root and is irreducible over `ℚ`. -/
theorem inverse (b : ℝ) (h : b ^ 3 = b + 1) :
    (∀ u v w : ℚ, 1 / b = u + v * b + w * b ^ 2 ↔ u = -1 ∧ v = 0 ∧ w = 1) ∧
    (∀ x : ℚ, x ^ 3 - x - 1 ≠ 0) ∧ Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  have b0 : b ≠ 0 := by rintro rfl; norm_num at h
  have bi : 1 / b = b ^ 2 - 1 := by
    rw [div_eq_iff b0]
    linear_combination -h
  have m : minpoly ℚ b = X ^ 3 - X - 1 :=
    by_irreducible (by monicity!) minus_irreducible (by simp [h])
  refine ⟨fun u v w => ⟨fun e => ?_, ?_⟩, fun x hx => ?_, minus_irreducible⟩
  · have z : C (w - 1) * X ^ 2 + C v * X + C (u + 1) = 0 := short_zero m
      (by
        simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
        push_cast
        linear_combination bi - e) (by
        rw [show (X ^ 3 - X - 1 : ℚ[X]).natDegree = 3 by compute_degree!]
        exact natDegree_quadratic_le.trans_lt (by norm_num))
    have z0 := congrArg (fun q : ℚ[X] => q.coeff 0) z
    have z1 := congrArg (fun q : ℚ[X] => q.coeff 1) z
    have z2 := congrArg (fun q : ℚ[X] => q.coeff 2) z
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at z0 z1 z2
    norm_num at z0 z1 z2
    exact ⟨by linarith, z1, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [bi]
    push_cast
    ring
  · exact no_rational_root (-1) (-1) (by decide) (by decide) x (by push_cast; linear_combination hx)

/-- Drill `fld.extensions.minimal-polynomial/no-root`. Let `a ≥ 0` be the real number with `a⁴ = 4`. The
first line is true: `a` is a root of `X⁴ - 4`. So is the second: no rational number has the square `2` or
`-2`, and `X⁴ - 4` has no rational root. The third is false: `X⁴ - 4 = (X² - 2)(X² + 2)` is not irreducible
over `ℚ`. The fourth is true for all fields. Indeed `a = √2`, and its minimal polynomial is `X² - 2`, not
`X⁴ - 4`. -/
theorem no_root (a : ℝ) (pos : 0 ≤ a) (h : a ^ 4 = 4) :
    aeval a (X ^ 4 - 4 : ℚ[X]) = 0 ∧
    ((∀ x : ℚ, x ^ 2 ≠ 2 ∧ x ^ 2 ≠ -2) ∧ ∀ x : ℚ, x ^ 4 - 4 ≠ 0) ∧
    ((X ^ 4 - 4 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) ∧ ¬Irreducible (X ^ 4 - 4 : ℚ[X])) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (b : L) (p : K[X]), p.Monic →
      Irreducible p → aeval b p = 0 → minpoly K b = p) ∧
    a = √2 ∧ minpoly ℚ a = X ^ 2 - 2 ∧ minpoly ℚ a ≠ X ^ 4 - 4 := by
  have f : (X ^ 4 - 4 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) := by ring
  have d1 : (X ^ 2 - 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have d2 : (X ^ 2 + 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have d4 : (X ^ 4 - 4 : ℚ[X]).natDegree = 4 := by compute_degree!
  have sq (x : ℚ) : x ^ 2 ≠ 2 ∧ x ^ 2 ≠ -2 :=
    ⟨fun hx => FourNumbers.ns2 ⟨x, by rw [← hx, pow_two]⟩, fun hx => by nlinarith [sq_nonneg x]⟩
  have a2 : a ^ 2 = 2 := by nlinarith [sq_nonneg a]
  have e : a = √2 := ((Real.sqrt_eq_iff_eq_sq (by norm_num) pos).2 a2.symm).symm
  have m : minpoly ℚ a = X ^ 2 - 2 := by rw [e]; exact table.{0}.1
  refine ⟨by rw [map_sub, map_pow, aeval_X, map_ofNat, h, sub_self], ⟨sq, fun x hx => ?_⟩, ⟨f, product_splits f (by omega) (by omega)⟩,
    fun K L _ _ _ b p mo irr root => by_irreducible mo irr root, e, m, fun h4 => ?_⟩
  · rcases mul_eq_zero.1 (show (x ^ 2 - 2) * (x ^ 2 + 2) = 0 by linear_combination hx) with h | h
    · exact (sq x).1 (by linear_combination h)
    · exact (sq x).2 (by linear_combination h)
  · have := congrArg natDegree (m.symm.trans h4)
    omega

/-! ### Change the field, or leave fields -/

/-- Drill `fld.extensions.minimal-polynomial/matrices`. The shortest polynomials over `ℚ` with leading
coefficient `1` for the four matrices are `X - 1`, `(X - 1)(X - 2)`, `X²` and `X² + 1`. Their degrees are
`1`, `2`, `2`, `2`. The first and the last are irreducible, the other two are not. -/
theorem matrices :
    (minpoly ℚ (1 : Matrix (Fin 3) (Fin 3) ℚ) = X - 1 ∧
      minpoly ℚ (Matrix.diagonal ![1, 2, 2] : Matrix (Fin 3) (Fin 3) ℚ) = (X - 1) * (X - 2) ∧
      minpoly ℚ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = X ^ 2 ∧
      minpoly ℚ (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = X ^ 2 + 1) ∧
    ((minpoly ℚ (1 : Matrix (Fin 3) (Fin 3) ℚ)).natDegree = 1 ∧
      (minpoly ℚ (Matrix.diagonal ![1, 2, 2] : Matrix (Fin 3) (Fin 3) ℚ)).natDegree = 2 ∧
      (minpoly ℚ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)).natDegree = 2 ∧
      (minpoly ℚ (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)).natDegree = 2) ∧
    Irreducible (X - 1 : ℚ[X]) ∧ ¬Irreducible ((X - 1) * (X - 2) : ℚ[X]) ∧
    ¬Irreducible (X ^ 2 : ℚ[X]) ∧ Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have m1 : minpoly ℚ (1 : Matrix (Fin 3) (Fin 3) ℚ) = X - 1 := minpoly.one ℚ _
  have d1 : (X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have d2 : ((X - 1) * (X - 2) : ℚ[X]).natDegree = 2 := by compute_degree!
  have d3 : (X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have d4 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have m2 : minpoly ℚ (Matrix.diagonal ![1, 2, 2] : Matrix (Fin 3) (Fin 3) ℚ) =
      (X - 1) * (X - 2) := by
    refine quadratic (by monicity!) d2 ?_ fun x y h => ?_
    · simp only [map_mul, map_sub, aeval_X, map_one, map_ofNat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.ofNat_apply, Matrix.one_apply]
    · have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 1) 1
      simp at h0 h1
      exact ⟨by linarith, by linarith⟩
  have m3 : minpoly ℚ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = X ^ 2 := by
    refine quadratic (by monicity!) d3 ?_ fun x y h => ?_
    · simp only [map_pow, aeval_X]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two]
    · have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 0) 1
      simp at h0 h1
      exact ⟨h1, h0⟩
  have m4 : minpoly ℚ (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = X ^ 2 + 1 := by
    refine quadratic (by monicity!) d4 ?_ fun x y h => ?_
    · simp only [map_add, map_pow, aeval_X, map_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two]
    · have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 1) 0
      simp at h0 h1
      exact ⟨h1, h0⟩
  refine ⟨⟨m1, m2, m3, m4⟩, ⟨by rw [m1, d1], by rw [m2, d2], by rw [m3, d3], by rw [m4, d4]⟩,
    irreducible_of_degree_eq_one (by compute_degree!), (matrix ℚ).2.2.2.2.2,
    product_splits (pow_two X) (by simp) (by simp),
    no_root_irreducible _ (Or.inl d4) fun x hx => ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

/-- `ℚ(√2, a)` has twice the degree over `ℚ` that `a` has over `ℚ(√2)`. -/
theorem twice {a : ℝ} (ha : IsIntegral ℚ a) :
    finrank ℚ ℚ⟮√2, a⟯ = 2 * (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree := by
  rw [Problems.tower, DegreesMultiply.degree_two.2, adjoin.finrank (ha.tower_top)]

theorem three_or_six {a : ℝ} (h : (minpoly ℚ a).natDegree = 6) :
    (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree = 3 ∨ (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree = 6 := by
  have ia : IsIntegral ℚ a := by
    by_contra n
    rw [minpoly.eq_zero n] at h
    simp at h
  have t := twice ia
  have d : finrank ℚ ℚ⟮a⟯ ∣ finrank ℚ ℚ⟮√2, a⟯ := finrank_dvd_of_le_right
    (adjoin.mono ℚ _ _ (by simp))
  rw [adjoin.finrank ia, h, t] at d
  have le : (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree ≤ 6 := by
    have := natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ ℚ⟮√(2 : ℝ)⟯ a)
      ((minpoly.monic ia).map _).ne_zero
    rwa [natDegree_map, h] at this
  have pos := minpoly.natDegree_pos (ia.tower_top (A := ℚ⟮√(2 : ℝ)⟯))
  omega

/-- Drill `fld.extensions.minimal-polynomial/larger-field`. Let the real number `a` have a minimal
polynomial of degree `6` over `ℚ`, and one of degree `k` over `ℚ(√2)`. Then `k` is `3` or `6`, so it is not
`2` and not `4`. The field `ℚ(√2, a)` has degree `2k` over `ℚ`, and `6` divides `2k`. Both cases occur: `3`
for the positive sixth root of `2`, whose cube is `√2`, and `6` for that of `3`. -/
theorem larger_field :
    (∀ a : ℝ, (minpoly ℚ a).natDegree = 6 →
      ((minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree = 3 ∨ (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree = 6) ∧
      (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree ≠ 2 ∧ (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree ≠ 4 ∧
      finrank ℚ ℚ⟮√2, a⟯ = 2 * (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree ∧ 6 ∣ finrank ℚ ℚ⟮√2, a⟯) ∧
    (∃ a : ℝ, 0 < a ∧ a ^ 6 = 2 ∧ a ^ 3 = √2 ∧ (minpoly ℚ a).natDegree = 6 ∧
      (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree = 3) ∧
    (∃ a : ℝ, 0 < a ∧ a ^ 6 = 3 ∧ (minpoly ℚ a).natDegree = 6 ∧
      (minpoly ℚ⟮√(2 : ℝ)⟯ a).natDegree = 6) := by
  have six (p : ℕ) (hp : p.Prime) : ∃ a : ℝ, 0 < a ∧ a ^ 6 = p ∧ a ^ 3 = √p ∧ IsIntegral ℚ a ∧
      finrank ℚ ℚ⟮a⟯ = 6 ∧ (minpoly ℚ a).natDegree = 6 := by
    have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have pos : 0 < (p : ℝ) ^ ((6 : ℕ) : ℝ)⁻¹ := Real.rpow_pos_of_pos p0 _
    have h := Real.rpow_inv_natCast_pow p0.le (n := 6) (by norm_num)
    obtain ⟨i, d⟩ := FalseFinite.finrank_root hp (n := 6) (by norm_num) h
    refine ⟨_, pos, h, ?_, i, d, by rw [← adjoin.finrank i, d]⟩
    refine ((Real.sqrt_eq_iff_eq_sq p0.le (pow_pos pos 3).le).2 ?_).symm
    rw [← pow_mul, h]
  refine ⟨fun a h => ?_, ?_, ?_⟩
  · have ia : IsIntegral ℚ a := by
      by_contra n
      rw [minpoly.eq_zero n] at h
      simp at h
    have k := three_or_six h
    have t := twice ia
    exact ⟨k, by omega, by omega, t, by omega⟩
  · obtain ⟨a, pos, h, cube, i, d, m⟩ := six 2 Nat.prime_two
    rw [Nat.cast_ofNat] at h cube
    refine ⟨a, pos, h, cube, m, ?_⟩
    have ma := mem_adjoin_simple_self ℚ a
    have e : ℚ⟮√2, a⟯ = ℚ⟮a⟯ := by
      refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
      rintro x (rfl | rfl)
      exacts [cube ▸ pow_mem ma 3, ma]
    have t := twice i
    rw [e, d] at t
    omega
  · obtain ⟨a, pos, h, cube, i, d, m⟩ := six 3 Nat.prime_three
    rw [Nat.cast_ofNat] at h cube
    refine ⟨a, pos, h, m, (three_or_six m).resolve_left fun k => ?_⟩
    have t := twice i
    rw [k] at t
    have le : ℚ⟮√2, √(3 : ℝ)⟯ ≤ ℚ⟮√2, a⟯ := by
      refine adjoin_le_iff.2 ?_
      rintro x (rfl | rfl)
      · exact subset_adjoin ℚ _ (by simp)
      · exact cube ▸ pow_mem (subset_adjoin ℚ {√2, a} (by simp)) 3
    have dvd := finrank_dvd_of_le_right le
    obtain ⟨b, -⟩ := FourNumbers.basis
    rw [t, (finrank_eq_card_basis b).trans (Fintype.card_fin 4)] at dvd
    omega

/-- Drill `fld.extensions.minimal-polynomial/same-field`. Let `a` and `b` in `L` have the same minimal
polynomial `p` over `K`. The first two lines are true: `K(a)` and `K(b)` are copies of `K[X]` modulo `p`, and
there is an isomorphism from `K(a)` to `K(b)` that fixes `K`. The third line does not follow: if `s` is the
real cube root of `2` and `z` is any other complex number with `z³ = 2`, of which there is one, then `z` is
not real, `s` and `z` have the minimal polynomial `X³ - 2` over `ℚ`, every element of `ℚ(s)` is real, and
`ℚ(s)` and `ℚ(z)` do not have the same elements. The fourth line follows from the third. -/
theorem same_field :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b : L), IsIntegral K a →
      IsIntegral K b → minpoly K a = minpoly K b →
      Nonempty (K⟮a⟯ ≃ₐ[K] AdjoinRoot (minpoly K a)) ∧
      Nonempty (K⟮b⟯ ≃ₐ[K] AdjoinRoot (minpoly K a)) ∧ Nonempty (K⟮a⟯ ≃ₐ[K] K⟮b⟯) ∧
      ((∀ x : L, x ∈ K⟮a⟯ ↔ x ∈ K⟮b⟯) → K⟮a⟯ = K⟮b⟯)) ∧
    (∀ (s : ℝ) (z : ℂ), s ^ 3 = 2 → z ^ 3 = 2 → z ≠ s →
      (¬∃ r : ℝ, z = r) ∧ minpoly ℚ (s : ℂ) = X ^ 3 - 2 ∧ minpoly ℚ z = X ^ 3 - 2 ∧
      (∀ x ∈ ℚ⟮(s : ℂ)⟯, ∃ r : ℝ, x = r) ∧ ¬∀ x : ℂ, x ∈ ℚ⟮(s : ℂ)⟯ ↔ x ∈ ℚ⟮z⟯) ∧
    ∃ (s : ℝ) (z : ℂ), s ^ 3 = 2 ∧ z ^ 3 = 2 ∧ z ≠ s := by
  refine ⟨fun K L _ _ _ a b ha hb h => ?_, fun s z hs hz ne => ?_, ?_⟩
  · have ea := adjoinRootEquivAdjoin K ha
    have eb := adjoinRootEquivAdjoin K hb
    rw [← h] at eb
    exact ⟨⟨ea.symm⟩, ⟨eb.symm⟩, ⟨ea.symm.trans eb⟩, fun e => SetLike.ext e⟩
  · have hs' : (s : ℂ) ^ 3 = 2 := by exact_mod_cast hs
    have mini (x : ℂ) (hx : x ^ 3 = 2) : minpoly ℚ x = X ^ 3 - 2 :=
      C_nat ℚ 2 ▸ root_minpoly Nat.prime_two three_ne_zero (x := x) (by simpa using hx)
    have nr : ¬∃ r : ℝ, z = r := by
      rintro ⟨r, rfl⟩
      have hr : r ^ 3 = 2 := by exact_mod_cast hz
      exact ne (congrArg _ ((show Odd 3 by decide).strictMono_pow.injective (hr.trans hs.symm)))
    have real (x : ℂ) (hx : x ∈ ℚ⟮(s : ℂ)⟯) : ∃ r : ℝ, x = r := by
      have le : ℚ⟮(s : ℂ)⟯ ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange :=
        adjoin_simple_le_iff.2 ⟨s, rfl⟩
      obtain ⟨r, hr⟩ := le hx
      exact ⟨r, hr.symm⟩
    exact ⟨nr, mini _ hs', mini _ hz, real,
      fun h => nr (real z ((h z).2 (mem_adjoin_simple_self ℚ z)))⟩
  · obtain ⟨s, -, hs, -⟩ := DegreesMultiply.no_square_root.2.1
    have prim := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hs' : (s : ℂ) ^ 3 = 2 := by exact_mod_cast hs
    have s0 : (s : ℂ) ≠ 0 := by
      intro h
      rw [h] at hs'
      norm_num at hs'
    refine ⟨s, s * Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)), hs, (mul_pow _ _ 3).trans (by rw [hs', prim.pow_eq_one, mul_one]), fun h => ?_⟩
    exact prim.ne_one (by norm_num) (mul_left_cancel₀ s0 (h.trans (mul_one _).symm))

end

end Arche.Drills.Items.ShortestEquation
