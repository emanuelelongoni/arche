import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.content.descend.hidden-six`, stated in the section
"Where it fails".

The ring `D` of the claim is `ℤ[√-5]`. For polynomials over any domain, `IsPrimitive` says that only
units divide all coefficients.
-/

open Polynomial

/-- The ring `D` of the numbers `a + b w` with integers `a` and `b` and `w ^ 2 = -5`. The element
`a + b w` is `⟨a, b⟩`. -/
abbrev D := Zsqrtd (-5)

/-- The element `w` of `D`. -/
def w : D := ⟨0, 1⟩

/-- `D` is the ring of the complex numbers `a + b i √5` with integers `a` and `b`. -/
theorem embeds : ∃ φ : D →+* ℂ, Function.Injective φ ∧
    ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * (Complex.I * (√5 : ℝ)) := by
  have h : (Complex.I * (√5 : ℝ)) * (Complex.I * (√5 : ℝ)) = ((-5 : ℤ) : ℂ) := by
    have h5 : ((√5 : ℝ) : ℂ) * (√5 : ℝ) = 5 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination (Complex.I * Complex.I) * h5 + 5 * Complex.I_mul_I
  refine ⟨Zsqrtd.lift ⟨_, h⟩, Zsqrtd.lift_injective _ fun n hn => ?_, fun a b => ?_⟩
  · nlinarith [mul_self_nonneg n]
  · simp [Zsqrtd.lift]

/-- The size of `x = a + b w` is `a² + 5 b²`. -/
theorem size (x : D) : x.norm = x.re ^ 2 + 5 * x.im ^ 2 := by rw [Zsqrtd.norm_def]; ring

theorem size_nonneg (x : D) : 0 ≤ x.norm := by rw [size]; positivity

/-- Only `1` and `-1` have the size `1`. -/
theorem size_one {x : D} (h : x.norm = 1) : x = 1 ∨ x = -1 := by
  rw [size] at h
  have h1 : x.im = 0 := by
    by_contra h0
    have := Int.one_le_abs h0
    nlinarith [sq_abs x.im, sq_nonneg x.re]
  rw [h1] at h
  have h2 : x.re ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.1 h2 with h3 | h3
  · exact Or.inl (Zsqrtd.ext h3 h1)
  · exact Or.inr (Zsqrtd.ext h3 (by simpa using h1))

/-- No element has the size `2` or `3`. -/
theorem size_ne (x : D) : x.norm ≠ 2 ∧ x.norm ≠ 3 := by
  rw [size]
  have h : ∀ m : ℤ, 0 ≤ m → m < 5 → x.re ^ 2 + 5 * x.im ^ 2 = m → x.re ^ 2 = m := by
    intro m _ hm e
    have h1 : x.im = 0 := by
      by_contra h0
      have := Int.one_le_abs h0
      nlinarith [sq_abs x.im, sq_nonneg x.re]
    rw [h1] at e
    linarith
  have h2 : ∀ m : ℤ, 1 < m → m < 4 → x.re ^ 2 ≠ m := by
    intro m h1 h4 e
    have a1 : |x.re| < 2 := by nlinarith [sq_abs x.re, abs_nonneg x.re]
    have a2 : 1 < |x.re| := by nlinarith [sq_abs x.re, abs_nonneg x.re]
    omega
  exact ⟨fun e => h2 2 (by norm_num) (by norm_num) (h 2 (by norm_num) (by norm_num) e),
    fun e => h2 3 (by norm_num) (by norm_num) (h 3 (by norm_num) (by norm_num) e)⟩

/-- The elements with an inverse are `1` and `-1`. -/
theorem unit_iff (x : D) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    refine size_one ?_
    have := Zsqrtd.norm_eq_one_iff.2 h
    have := size_nonneg x
    omega
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

instance : NoZeroDivisors D where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero] at e
    exact e.imp (Zsqrtd.norm_eq_zero_iff (by decide) _).1 (Zsqrtd.norm_eq_zero_iff (by decide) _).1

instance : IsDomain D := NoZeroDivisors.to_isDomain D

/-- If `2` is a product in `D`, one of the factors is `1` or `-1`. -/
theorem two_split {x y : D} (h : x * y = 2) : IsUnit x ∨ IsUnit y := by
  have e : x.norm * y.norm = 4 := by rw [← Zsqrtd.norm_mul, h]; decide
  have hx := size_nonneg x
  have hy := size_nonneg y
  have nx := (size_ne x).1
  have h4 : x.norm ≤ 4 := Int.le_of_dvd (by norm_num) ⟨_, e.symm⟩
  rw [unit_iff, unit_iff]
  by_cases h1 : x.norm = 1
  · exact Or.inl (size_one h1)
  · refine Or.inr (size_one ?_)
    generalize x.norm = N at *
    interval_cases N <;> omega

theorem irreducible_two : Irreducible (2 : D) :=
  ⟨by rw [unit_iff]; decide, fun _ _ h => two_split h.symm⟩

/-- `2` divides neither `1 + w` nor `1 - w`. -/
theorem two_not_dvd : ¬ (2 : D) ∣ 1 + w ∧ ¬ (2 : D) ∣ 1 - w := by
  constructor <;>
  · rintro ⟨x, hx⟩
    have := congrArg Zsqrtd.re hx
    simp [w] at this
    omega

/-- If `q` is irreducible and does not divide `a`, then `q X + a` is primitive. -/
theorem primitive_linear {R : Type*} [CommRing R] {q a : R} (hq : Irreducible q) (ha : ¬ q ∣ a) :
    (C q * X + C a).IsPrimitive := by
  intro d hd
  have h := (C_dvd_iff_dvd_coeff _ _).1 hd
  have h0 : d ∣ a := by simpa using h 0
  have h1 : d ∣ q := by simpa [coeff_C] using h 1
  obtain ⟨e, rfl⟩ := h1
  exact (hq.isUnit_or_isUnit rfl).resolve_right fun he => ha (he.mul_right_dvd.2 h0)

/-- `2X² + 2X + 3` has no root in `D`: the whole part of a value is odd. -/
theorem no_root (x : D) : (2 * X ^ 2 + 2 * X + 3 : D[X]).eval x ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp [pow_two] at this
  omega

/-- A polynomial of degree `1` whose leading coefficient has an inverse has a root. -/
theorem has_root {a : D[X]} (h1 : a.natDegree = 1) (hu : IsUnit (a.coeff 1)) :
    ∃ x, a.eval x = 0 := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨-(↑u⁻¹ * a.coeff 0), ?_⟩
  rw [eq_X_add_C_of_natDegree_le_one h1.le, ← hu]
  simp

/-- `2X² + 2X + 3` is irreducible in `D[X]`. -/
theorem irreducible_quadratic : Irreducible (2 * X ^ 2 + 2 * X + 3 : D[X]) := by
  have e : (2 * X ^ 2 + 2 * X + 3 : D[X]) = C 2 * X ^ 2 + C 2 * X + C 3 := by
    simp only [map_ofNat]
  have h20 : (2 : D) ≠ 0 := by decide
  have deg : (2 * X ^ 2 + 2 * X + 3 : D[X]).natDegree = 2 := by
    rw [e]; exact natDegree_quadratic h20
  have c0 : (2 * X ^ 2 + 2 * X + 3 : D[X]).coeff 0 = 3 := by rw [e]; simp
  have c2 : (2 * X ^ 2 + 2 * X + 3 : D[X]).coeff 2 = 2 := by rw [e]; simp
  have ne : (2 * X ^ 2 + 2 * X + 3 : D[X]) ≠ 0 := by
    intro h; rw [h] at deg; simp at deg
  have const {a b : D[X]} (h : 2 * X ^ 2 + 2 * X + 3 = a * b) (ha : a.natDegree = 0) :
      IsUnit a := by
    rw [eq_C_of_natDegree_eq_zero ha] at h ⊢
    have hd := (C_dvd_iff_dvd_coeff _ _).1 (Dvd.intro _ h.symm)
    have h0 := hd 0
    have h2 := hd 2
    rw [c0] at h0
    rw [c2] at h2
    refine isUnit_C.2 (isUnit_of_dvd_one ?_)
    have := dvd_sub h0 h2
    rwa [show (3 : D) - 2 = 1 by norm_num] at this
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · rw [natDegree_eq_zero_of_isUnit h] at deg
    omega
  have ha0 : a ≠ 0 := by rintro rfl; exact ne (by rw [h, zero_mul])
  have hb0 : b ≠ 0 := by rintro rfl; exact ne (by rw [h, mul_zero])
  have hs : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← h, deg]
  by_cases za : a.natDegree = 0
  · exact Or.inl (const h za)
  by_cases zb : b.natDegree = 0
  · exact Or.inr (const (by rw [h, mul_comm]) zb)
  exfalso
  have a1 : a.natDegree = 1 := by omega
  have b1 : b.natDegree = 1 := by omega
  have hl : a.coeff 1 * b.coeff 1 = 2 := by
    rw [← c2, h, ← coeff_mul_add_eq_of_natDegree_le a1.le b1.le]
  rcases two_split hl with hu | hu
  · obtain ⟨x, hx⟩ := has_root a1 hu
    exact no_root x (by rw [h, eval_mul, hx, zero_mul])
  · obtain ⟨x, hx⟩ := has_root b1 hu
    exact no_root x (by rw [h, eval_mul, hx, mul_zero])

/-- First part, for the ring `D` of the numbers `a + b w` with `w² = -5`: the polynomials
`2X + 1 + w` and `2X + 1 - w` are primitive, their product is `2 (2X² + 2X + 3)`, and
`2X² + 2X + 3` is irreducible in `D[X]`. Second part, for every integral domain: if `q` is irreducible
and divides `a b` but neither `a` nor `b`, then `q X + a` and `q X + b` are primitive, `q` divides all
coefficients of their product, and so the product is not primitive. The last part says what
primitive means. -/
theorem certificate :
    (w ^ 2 = -5 ∧ (∀ x : D, ∃ a b : ℤ, x = a + b * w) ∧
      (∃ φ : D →+* ℂ, Function.Injective φ ∧
        ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * (Complex.I * (√5 : ℝ))) ∧
      (2 * X + C (1 + w)).IsPrimitive ∧ (2 * X + C (1 - w)).IsPrimitive ∧
      (2 * X + C (1 + w)) * (2 * X + C (1 - w)) = 2 * (2 * X ^ 2 + 2 * X + 3) ∧
      Irreducible (2 * X ^ 2 + 2 * X + 3 : D[X])) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (q a b : R), Irreducible q → q ∣ a * b → ¬ q ∣ a →
      ¬ q ∣ b → (C q * X + C a).IsPrimitive ∧ (C q * X + C b).IsPrimitive ∧
        (∀ n, q ∣ ((C q * X + C a) * (C q * X + C b)).coeff n) ∧
        ¬ ((C q * X + C a) * (C q * X + C b)).IsPrimitive) ∧
    ∀ (R : Type*) [CommRing R] [IsDomain R] (f : R[X]),
      f.IsPrimitive ↔ ∀ d : R, (∀ n, d ∣ f.coeff n) → IsUnit d := by
  have hw : w ^ 2 = -5 := by decide
  have hC : (C w : D[X]) ^ 2 = -5 := by rw [← C_pow, hw, C_neg]; simp only [map_ofNat]
  refine ⟨⟨hw, fun x => ⟨x.re, x.im, ?_⟩, embeds, ?_, ?_, ?_, irreducible_quadratic⟩, ?_, ?_⟩
  · ext <;> simp [w]
  · simpa only [map_ofNat] using primitive_linear irreducible_two two_not_dvd.1
  · simpa only [map_ofNat] using primitive_linear irreducible_two two_not_dvd.2
  · simp only [C_add, C_sub, C_1]
    linear_combination -hC
  · intro R _ _ q a b hq hab ha hb
    have hd : C q ∣ (C q * X + C a) * (C q * X + C b) := by
      obtain ⟨c, hc⟩ := hab
      have hc' : (C a * C b : R[X]) = C q * C c := by rw [← C_mul, hc, C_mul]
      exact ⟨C q * X ^ 2 + (C a + C b) * X + C c, by linear_combination hc'⟩
    exact ⟨primitive_linear hq ha, primitive_linear hq hb, (C_dvd_iff_dvd_coeff _ _).1 hd,
      fun h => hq.not_isUnit (h q hd)⟩
  · intro R _ _ f
    exact forall_congr' fun d => by rw [C_dvd_iff_dvd_coeff]

end Arche.Developments.HiddenSix.Claim7
