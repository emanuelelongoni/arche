import Arche.Drills.Items.ConsistentChoices
import Arche.Lessons.First.W7Embeddings.Perfect
import Arche.Lessons.First.W7Embeddings.SeparableTower
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.embeddings.perfect.roots-coincide.yaml`.

`derivative f` is the formal derivative `f'`. `SepElt K a` says that `a` is separable over `K`: it is
algebraic, and its minimal polynomial has only simple roots in every extension of `K`; `SepExt K L` says
that all elements of `L` are. `RatFunc F` is the field of fractions of polynomials with coefficients in
`F`, and `RatFunc.X` is the variable `t`.
-/

namespace Arche.Drills.Items.RootsCoincide

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.SharedCount (SepElt SepExt sepElt_iff no_root)

universe u v w

noncomputable section

/-- The element `r` of an extension `E` of `K` is a multiple root of `f`: `(X - r)²` divides `f`. -/
def Multiple {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] (f : K[X]) (r : E) : Prop :=
  (X - C r) ^ 2 ∣ f.map (algebraMap K E)

/-- The multiple roots are the common roots of `f` and `f'`. -/
theorem multiple_iff {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] {f : K[X]} {r : E} :
    Multiple f r ↔ aeval r f = 0 ∧ aeval r (derivative f) = 0 := by
  rw [Multiple, ← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map]
  constructor
  · rintro ⟨h, e⟩
    rw [e]
    simp [derivative_mul, derivative_pow]
  · rintro ⟨h0, h1⟩
    obtain ⟨h, e⟩ := dvd_iff_isRoot.2 h0
    rw [e] at h1 ⊢
    have : h.IsRoot r := by simpa [derivative_mul] using h1
    rw [sq]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.2 this)

/-! ### Which root was taken twice? -/

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/find-the-double-root`. In each line the integers
`r` and `s` with `(X - r)² (X - s)` equal to the polynomial are determined, and `r` is `1`, `-2`, `2`; the
three factorisations are part of this. Then the explanation: the three derivatives, and that `1`, `-2`,
`2` is the only real number at which the polynomial and its derivative both vanish. -/
theorem find_the_double_root :
    ((∀ r s : ℤ, (X ^ 3 - 3 * X + 2 : ℤ[X]) = (X - C r) ^ 2 * (X - C s) ↔ r = 1 ∧ s = -2) ∧
      (∀ r s : ℤ, (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X]) = (X - C r) ^ 2 * (X - C s) ↔
        r = -2 ∧ s = 3) ∧
      ∀ r s : ℤ, (X ^ 3 - 12 * X + 16 : ℤ[X]) = (X - C r) ^ 2 * (X - C s) ↔ r = 2 ∧ s = -4) ∧
    (derivative (X ^ 3 - 3 * X + 2 : ℤ[X]) = 3 * (X ^ 2 - 1) ∧
      derivative (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X]) = (3 * X - 4) * (X + 2) ∧
      derivative (X ^ 3 - 12 * X + 16 : ℤ[X]) = 3 * (X ^ 2 - 4)) ∧
    (∀ x : ℝ, (aeval x (derivative (X ^ 3 - 3 * X + 2 : ℤ[X])) = 0 ∧
      aeval x (X ^ 3 - 3 * X + 2 : ℤ[X]) = 0) ↔ x = 1) ∧
    (∀ x : ℝ, (aeval x (derivative (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X])) = 0 ∧
      aeval x (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X]) = 0) ↔ x = -2) ∧
    ∀ x : ℝ, (aeval x (derivative (X ^ 3 - 12 * X + 16 : ℤ[X])) = 0 ∧
      aeval x (X ^ 3 - 12 * X + 16 : ℤ[X]) = 0) ↔ x = 2 := by
  have d1 : derivative (X ^ 3 - 3 * X + 2 : ℤ[X]) = 3 * (X ^ 2 - 1) := by
    simp; ring
  have d2 : derivative (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X]) = (3 * X - 4) * (X + 2) := by
    simp; ring
  have d3 : derivative (X ^ 3 - 12 * X + 16 : ℤ[X]) = 3 * (X ^ 2 - 4) := by
    simp; ring
  have r1 (x : ℝ) : (aeval x (derivative (X ^ 3 - 3 * X + 2 : ℤ[X])) = 0 ∧
      aeval x (X ^ 3 - 3 * X + 2 : ℤ[X]) = 0) ↔ x = 1 := by
    rw [d1]
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat, map_one]
    exact ⟨fun ⟨h, h'⟩ => by linear_combination x * h / 6 - h' / 2, by rintro rfl; norm_num⟩
  have r2 (x : ℝ) : (aeval x (derivative (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X])) = 0 ∧
      aeval x (X ^ 3 + X ^ 2 - 8 * X - 12 : ℤ[X]) = 0) ↔ x = -2 := by
    rw [d2]
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat]
    refine ⟨fun ⟨h, h'⟩ => ?_, by rintro rfl; norm_num⟩
    rcases mul_eq_zero.1 h with h | h
    · rw [show x = 4 / 3 by linarith] at h'
      norm_num at h'
    · linarith
  have r3 (x : ℝ) : (aeval x (derivative (X ^ 3 - 12 * X + 16 : ℤ[X])) = 0 ∧
      aeval x (X ^ 3 - 12 * X + 16 : ℤ[X]) = 0) ↔ x = 2 := by
    rw [d3]
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat]
    exact ⟨fun ⟨h, h'⟩ => by linear_combination x * h / 24 - h' / 8, by rintro rfl; norm_num⟩
  -- the root that was taken twice is a common root of the polynomial and its derivative
  have twice {f : ℤ[X]} {r s : ℤ} (h : f = (X - C r) ^ 2 * (X - C s)) :
      aeval (r : ℝ) (derivative f) = 0 ∧ aeval (r : ℝ) f = 0 := by
    rw [h]
    simp [derivative_mul, derivative_pow]
  have at0 {f : ℤ[X]} {r s : ℤ} (h : f = (X - C r) ^ 2 * (X - C s)) : eval 0 f = r ^ 2 * -s := by
    rw [h]
    simp
  refine ⟨⟨fun r s => ⟨fun h => ?_, ?_⟩, fun r s => ⟨fun h => ?_, ?_⟩, fun r s => ⟨fun h => ?_, ?_⟩⟩,
    ⟨d1, d2, d3⟩, r1, r2, r3⟩
  · obtain rfl : r = 1 := by exact_mod_cast (r1 r).1 (twice h)
    have := at0 h
    simp at this
    omega
  · rintro ⟨rfl, rfl⟩
    simp
    ring
  · obtain rfl : r = -2 := by exact_mod_cast (r2 r).1 (by simpa using twice h)
    have := at0 h
    simp at this
    omega
  · rintro ⟨rfl, rfl⟩
    simp
    ring
  · obtain rfl : r = 2 := by exact_mod_cast (r3 r).1 (twice h)
    have := at0 h
    simp at this
    omega
  · rintro ⟨rfl, rfl⟩
    simp
    ring

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/multiple-root-somewhere`. The second and the third
polynomial have a multiple complex root, the first and the fourth have none. Then the explanation: over
every field the multiple roots are the common roots of `f` and `f'`; `X⁴ + 4X² + 4 = (X² + 2)²` has no
real root; the derivative `5(X⁴ - 1)` of `X⁵ - 5X + 4` vanishes at `1`, and so does the polynomial; the
derivative of `X³ - X + 1` vanishes exactly at `± 1/√3`, with the values `1 ∓ 2/(3√3)` of the polynomial,
which are not `0`; and the derivative of `X⁷ - 1` vanishes only at `0`, where the polynomial is `-1`. -/
theorem multiple_root_somewhere :
    ((¬ ∃ r : ℂ, Multiple (X ^ 3 - X + 1 : ℚ[X]) r) ∧
      (∃ r : ℂ, Multiple (X ^ 4 + 4 * X ^ 2 + 4 : ℚ[X]) r) ∧
      (∃ r : ℂ, Multiple (X ^ 5 - 5 * X + 4 : ℚ[X]) r) ∧
      ¬ ∃ r : ℂ, Multiple (X ^ 7 - 1 : ℚ[X]) r) ∧
    (∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] (f : K[X]) (r : E),
      Multiple f r ↔ aeval r f = 0 ∧ aeval r (derivative f) = 0) ∧
    ((X ^ 4 + 4 * X ^ 2 + 4 : ℚ[X]) = (X ^ 2 + 2) ^ 2 ∧
      ∀ x : ℝ, aeval x (X ^ 4 + 4 * X ^ 2 + 4 : ℚ[X]) ≠ 0) ∧
    (derivative (X ^ 5 - 5 * X + 4 : ℚ[X]) = 5 * (X ^ 4 - 1) ∧
      eval 1 (derivative (X ^ 5 - 5 * X + 4 : ℚ[X])) = 0 ∧
      eval 1 (X ^ 5 - 5 * X + 4 : ℚ[X]) = 0) ∧
    ((∀ x : ℂ, aeval x (derivative (X ^ 3 - X + 1 : ℚ[X])) = 0 ↔
        x = ((1 / √3 : ℝ) : ℂ) ∨ x = ((-(1 / √3) : ℝ) : ℂ)) ∧
      aeval (1 / √3 : ℝ) (X ^ 3 - X + 1 : ℚ[X]) = 1 - 2 / (3 * √3) ∧
      aeval (-(1 / √3) : ℝ) (X ^ 3 - X + 1 : ℚ[X]) = 1 + 2 / (3 * √3) ∧
      1 - 2 / (3 * √3) ≠ 0 ∧ 1 + 2 / (3 * √3) ≠ 0) ∧
    (∀ x : ℂ, aeval x (derivative (X ^ 7 - 1 : ℚ[X])) = 0 ↔ x = 0) ∧
    eval 0 (X ^ 7 - 1 : ℚ[X]) = -1 := by
  have s0 : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s1 : 1 < √(3 : ℝ) := by nlinarith
  have q2 : (1 / √(3 : ℝ)) ^ 2 = 1 / 3 := by rw [div_pow, s2, one_pow]
  have q : 2 / (3 * √(3 : ℝ)) = 2 / 3 * (1 / √3) := by field_simp
  have small : 2 / (3 * √(3 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have pos : 0 < 2 / (3 * √(3 : ℝ)) := by positivity
  have crit (x : ℂ) : aeval x (derivative (X ^ 3 - X + 1 : ℚ[X])) = 0 ↔
      x = ((1 / √3 : ℝ) : ℂ) ∨ x = ((-(1 / √3) : ℝ) : ℂ) := by
    have q2' : ((1 / √(3 : ℝ) : ℝ) : ℂ) ^ 2 = 1 / 3 := by
      rw [← Complex.ofReal_pow, q2]; norm_num
    rw [Complex.ofReal_neg, ← sq_eq_sq_iff_eq_or_eq_neg, q2']
    simp only [derivative_X_pow, derivative_X, derivative_one, map_add, map_sub, map_mul, map_pow,
      aeval_X, map_one, map_zero, map_natCast]
    constructor <;> intro h
    · push_cast at h; linear_combination h / 3
    · push_cast; linear_combination 3 * h
  have v1 : aeval (1 / √3 : ℝ) (X ^ 3 - X + 1 : ℚ[X]) = 1 - 2 / (3 * √3) := by
    simp only [map_add, map_sub, map_pow, aeval_X, map_one]
    linear_combination (1 / √3) * q2 + q
  have v2 : aeval (-(1 / √3) : ℝ) (X ^ 3 - X + 1 : ℚ[X]) = 1 + 2 / (3 * √3) := by
    simp only [map_add, map_sub, map_pow, aeval_X, map_one]
    linear_combination -(1 / √3) * q2 - q
  have n1 : 1 - 2 / (3 * √(3 : ℝ)) ≠ 0 := by linarith
  have n2 : 1 + 2 / (3 * √(3 : ℝ)) ≠ 0 := by linarith
  have seven (x : ℂ) : aeval x (derivative (X ^ 7 - 1 : ℚ[X])) = 0 ↔ x = 0 := by
    simp only [derivative_X_pow, derivative_one, map_sub, map_mul, map_pow, aeval_X, map_zero,
      map_natCast]
    norm_num
  have sq4 : (X ^ 4 + 4 * X ^ 2 + 4 : ℚ[X]) = (X ^ 2 + 2) ^ 2 := by ring
  have d5 : derivative (X ^ 5 - 5 * X + 4 : ℚ[X]) = 5 * (X ^ 4 - 1) := by
    simp only [derivative_mul, derivative_ofNat, derivative_X_pow, derivative_X, map_add, map_sub,
      map_natCast]
    push_cast
    ring
  have e5 : eval 1 (derivative (X ^ 5 - 5 * X + 4 : ℚ[X])) = 0 := by rw [d5]; simp
  have e5' : eval 1 (X ^ 5 - 5 * X + 4 : ℚ[X]) = 0 := by simp; norm_num
  refine ⟨⟨?_, ⟨Complex.I * (√2 : ℝ), multiple_iff.2 ?_⟩, ⟨1, multiple_iff.2 ?_⟩, ?_⟩,
    fun _ _ _ _ _ _ _ => multiple_iff, ⟨sq4, fun x h => ?_⟩, ⟨d5, e5, e5'⟩, ⟨crit, v1, v2, n1, n2⟩,
    seven, by simp⟩
  · rintro ⟨r, hr⟩
    obtain ⟨h0, h1⟩ := multiple_iff.1 hr
    have real (y : ℝ) : aeval (y : ℂ) (X ^ 3 - X + 1 : ℚ[X]) =
        ((aeval y (X ^ 3 - X + 1 : ℚ[X]) : ℝ) : ℂ) := by simp
    rcases (crit r).1 h1 with rfl | rfl
    · rw [real, v1] at h0
      exact n1 (Complex.ofReal_eq_zero.1 h0)
    · rw [real, v2] at h0
      exact n2 (Complex.ofReal_eq_zero.1 h0)
  · have : aeval (Complex.I * (√2 : ℝ)) (X ^ 2 + 2 : ℚ[X]) = 0 := by
      have h : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simp only [map_add, map_pow, aeval_X, map_ofNat, mul_pow, Complex.I_sq, h]
      norm_num
    rw [sq4]
    constructor
    · rw [map_pow, this, zero_pow two_ne_zero]
    · rw [derivative_pow, map_mul, map_mul, map_pow, this]
      simp
  · have up (f : ℚ[X]) (h : eval 1 f = 0) : aeval (1 : ℂ) f = 0 := by
      rw [← map_one (algebraMap ℚ ℂ), aeval_algebraMap_apply, coe_aeval_eq_eval, h, map_zero]
    exact ⟨up _ e5', up _ e5⟩
  · rintro ⟨r, hr⟩
    obtain ⟨h0, h1⟩ := multiple_iff.1 hr
    rw [(seven r).1 h1] at h0
    simp at h0
  · simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat] at h
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]

/-! ### When the derivative vanishes -/

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/derivative-zero-modulo-three`. The second and the
fourth polynomial have the derivative `0`, the first and the third do not. Then the explanation: over
every field of characteristic `p` the derivative is `0` exactly if `p` divides all exponents that occur,
and a term `cXᵏ` with `c ≠ 0` disappears exactly if `p` divides `k`; the two other derivatives are `2X`
and `1`; and `X³ - 1` and `X⁶ + 2X³ + 1` are cubes and so not irreducible. -/
theorem derivative_zero_modulo_three :
    (derivative (X ^ 3 + X ^ 2 : (ZMod 3)[X]) ≠ 0 ∧
      derivative (X ^ 6 + 2 * X ^ 3 + 1 : (ZMod 3)[X]) = 0 ∧
      derivative (X ^ 9 + X : (ZMod 3)[X]) ≠ 0 ∧ derivative (X ^ 3 - 1 : (ZMod 3)[X]) = 0) ∧
    (∀ (K : Type u) [Field K] (p : ℕ) [CharP K p],
      (∀ f : K[X], derivative f = 0 ↔ ∀ i, f.coeff i ≠ 0 → p ∣ i) ∧
      ∀ (c : K) (k : ℕ), c ≠ 0 → (derivative (C c * X ^ k) = 0 ↔ p ∣ k)) ∧
    (derivative (X ^ 3 + X ^ 2 : (ZMod 3)[X]) = 2 * X ∧
      derivative (X ^ 9 + X : (ZMod 3)[X]) = 1) ∧
    ((X ^ 3 - 1 : (ZMod 3)[X]) = (X - 1) ^ 3 ∧ ¬ Irreducible (X ^ 3 - 1 : (ZMod 3)[X])) ∧
    (X ^ 6 + 2 * X ^ 3 + 1 : (ZMod 3)[X]) = (X ^ 2 + 2 * X + 1) ^ 3 ∧
    ¬ Irreducible (X ^ 6 + 2 * X ^ 3 + 1 : (ZMod 3)[X]) := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have p3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : (3 : (ZMod 3)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  have d1 : derivative (X ^ 3 + X ^ 2 : (ZMod 3)[X]) = 2 * X := by
    simp only [derivative_add, derivative_X_pow, map_natCast]
    push_cast
    linear_combination X ^ 2 * h3
  have d2 : derivative (X ^ 6 + 2 * X ^ 3 + 1 : (ZMod 3)[X]) = 0 := by
    simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_X_pow, derivative_one,
      map_natCast]
    push_cast
    linear_combination (2 * X ^ 5 + 2 * X ^ 2) * h3
  have d3 : derivative (X ^ 9 + X : (ZMod 3)[X]) = 1 := by
    simp only [derivative_add, derivative_X_pow, derivative_X, map_natCast]
    push_cast
    linear_combination 3 * X ^ 8 * h3
  have d4 : derivative (X ^ 3 - 1 : (ZMod 3)[X]) = 0 := by
    simp only [derivative_sub, derivative_X_pow, derivative_one, map_natCast]
    push_cast
    linear_combination X ^ 2 * h3
  have e1 : (X ^ 3 - 1 : (ZMod 3)[X]) = (X - 1) ^ 3 := by rw [sub_pow_char, one_pow]
  have e2 : (X ^ 6 + 2 * X ^ 3 + 1 : (ZMod 3)[X]) = (X ^ 2 + 2 * X + 1) ^ 3 := by
    linear_combination -(2 * X ^ 5 + 5 * X ^ 4 + 6 * X ^ 3 + 5 * X ^ 2 + 2 * X) * h3
  refine ⟨⟨?_, d2, by rw [d3]; exact one_ne_zero, d4⟩, fun K _ p _ => ?_, ⟨d1, d3⟩,
    ⟨e1, by rw [e1]; exact not_irreducible_pow (by norm_num)⟩, e2,
    by rw [e2]; exact not_irreducible_pow (by norm_num)⟩
  · rw [d1]
    intro h
    have := congrArg (eval 1) h
    exact h2 (by simpa using this)
  · refine ⟨fun f => Arche.Multiple.vanish p, fun c k hc => (Arche.Multiple.vanish p).trans ?_⟩
    simp only [coeff_C_mul_X_pow, ne_eq, ite_eq_right_iff, not_forall]
    exact ⟨fun h => h k ⟨rfl, hc⟩, fun h i hi => hi.1 ▸ h⟩

/-- A multiple root of an irreducible polynomial forces the derivative `0`. -/
theorem derivative_zero {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] {f : K[X]}
    (hf : Irreducible f) {r : E} (h : Multiple f r) :
    (∃ c : K, c ≠ 0 ∧ f = C c * minpoly K r) ∧ f ∣ derivative f ∧
      (derivative f).degree < f.degree ∧ derivative f = 0 := by
  obtain ⟨h0, h1⟩ := multiple_iff.1 h
  have int : IsIntegral K r := IsAlgebraic.isIntegral ⟨f, hf.ne_zero, h0⟩
  obtain ⟨u, hu⟩ := (minpoly.irreducible int).associated_of_dvd hf (minpoly.dvd K r h0)
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hf' : f = C c * minpoly K r := by rw [e, mul_comm, hu]
  have dvd : f ∣ derivative f :=
    (Dvd.intro_left (u⁻¹ : K[X]ˣ).1 (by rw [← hu, mul_comm, mul_assoc]; simp)).trans
      (minpoly.dvd K r h1)
  have lt := degree_derivative_lt hf.ne_zero
  exact ⟨⟨c, hc.ne_zero, hf'⟩, dvd, lt, eq_zero_of_dvd_of_degree_lt dvd lt⟩

/-- If `c` has no `p`-th root in a field of characteristic `p`, then `Xᵖ - c` is irreducible, has the
derivative `0`, and is `(X - b)ᵖ` in an extension, where `b` is a multiple root. -/
theorem no_power {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {c : K}
    (hc : ∀ s : K, s ^ p ≠ c) :
    Irreducible (X ^ p - C c : K[X]) ∧ derivative (X ^ p - C c : K[X]) = 0 ∧
      ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (b : E),
        (X ^ p - C c : K[X]).map (algebraMap K E) = (X - C b) ^ p ∧ Multiple (X ^ p - C c) b := by
  obtain ⟨b, hb⟩ := (SplittingField.splits (X ^ p - C c : K[X])).exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C hp.out.pos]
    exact_mod_cast hp.out.ne_zero)
  have hb : b ^ p = algebraMap K _ c := by simpa [sub_eq_zero] using hb
  obtain ⟨-, e, e', -⟩ := ConsistentChoices.pure hb hc
  rw [e] at e'
  refine ⟨irreducible_X_pow_sub_C_of_prime hp.out hc, by simp [derivative_X_pow], _, inferInstance,
    inferInstance, b, e', ?_⟩
  rw [Multiple, e']
  exact pow_dvd_pow _ hp.out.two_le

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/where-the-proof-fails`. For every irreducible `f`
and every multiple root `r` in an extension the lines 1, 2 and 3 are true. Line 4 does not follow and the
claim is false: for every prime number `p` there is an irreducible polynomial of degree `p` with the
derivative `0` and a multiple root. Then the explanation: in characteristic `p` the derivative of
`Xᵖ - c` is `pXᵖ⁻¹ = 0`; an irreducible polynomial with a multiple root exists only in characteristic
`p` for a prime `p`; and in characteristic `0` every polynomial that is not constant has a derivative
other than `0`, and the claim is true. -/
theorem where_the_proof_fails :
    (∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] (f : K[X]) (r : E),
      Irreducible f → Multiple f r →
      (aeval r f = 0 ∧ aeval r (derivative f) = 0) ∧
      ((∃ c : K, c ≠ 0 ∧ f = C c * minpoly K r) ∧ f ∣ derivative f) ∧
      ((derivative f).degree < f.degree ∧ derivative f = 0) ∧
      0 < f.natDegree ∧ ∃ p : ℕ, p.Prime ∧ CharP K p) ∧
    (∀ p : ℕ, p.Prime → ∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E) (f : K[X])
      (r : E), CharP K p ∧ Irreducible f ∧ f.natDegree = p ∧ Multiple f r ∧ derivative f = 0) ∧
    (∀ (K : Type u) [Field K] (p : ℕ) [CharP K p] (c : K),
      derivative (X ^ p - C c) = C (p : K) * X ^ (p - 1) ∧ derivative (X ^ p - C c) = 0) ∧
    ∀ (K : Type u) (E : Type v) [Field K] [CharZero K] [Field E] [Algebra K E] (f : K[X]),
      (0 < f.natDegree → derivative f ≠ 0) ∧ (Irreducible f → ∀ r : E, ¬ Multiple f r) := by
  have zero (K : Type u) [Field K] [CharZero K] (f : K[X]) (h : 0 < f.natDegree) :
      derivative f ≠ 0 := fun h' => h.ne' (Polynomial.derivative_eq_zero.1 h')
  refine ⟨fun K E _ _ _ f r hf h => ?_, fun p hp => ?_, fun K _ p _ c => ?_,
    fun K E _ _ _ _ f => ⟨zero K f, fun hf r h => zero K f hf.natDegree_pos (derivative_zero hf h).2.2.2⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := derivative_zero hf h
    refine ⟨multiple_iff.1 h, ⟨h1, h2⟩, ⟨h3, h4⟩, hf.natDegree_pos, ?_⟩
    obtain ⟨p, hp⟩ := CharP.exists K
    refine ⟨p, (CharP.char_is_prime_or_zero K p).resolve_right ?_, hp⟩
    rintro rfl
    have := CharP.charP_to_charZero K
    exact zero K f hf.natDegree_pos h4
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h1, h2, E, _, _, b, -, h3⟩ := no_power (no_root p)
    exact ⟨RatFunc (ZMod p), E, inferInstance, inferInstance, inferInstance, _, b, inferInstance, h1,
      natDegree_X_pow_sub_C _, h3, h2⟩
  · have : derivative (X ^ p - C c) = C (p : K) * X ^ (p - 1) := by simp [derivative_X_pow]
    exact ⟨this, by rw [this, CharP.cast_eq_zero, C_0, zero_mul]⟩

/-! ### Is every element a power? -/

/-- `K` is perfect, in the words of the drill: no irreducible polynomial over `K` has a multiple root in
any extension of `K` (in the universe `v`). -/
def Perf (K : Type u) [Field K] : Prop :=
  ∀ f : K[X], Irreducible f → ∀ (E : Type v) [Field E] [Algebra K E] (r : E), ¬ Multiple f r

/-- This is the same as `SharedCount.Perfect`, by which every algebraic extension is separable. -/
theorem perf_of {K : Type u} [Field K] (h : SharedCount.Perfect K) : Perf.{u, v} K := by
  intro f hf E _ _ r hr
  exact (Arche.Multiple.irredSimple hf).1 (Perfect.perfect_iff.1 h f hf) (derivative_zero hf hr).2.2.2

/-- In characteristic `p` a field is perfect exactly if every element is a `p`-th power. -/
theorem perf_iff (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Perf.{u, u} K ↔ ∀ c : K, ∃ d : K, d ^ p = c := by
  refine ⟨fun h c => ?_, fun h => perf_of (Perfect.step2 p h)⟩
  by_contra! hc
  obtain ⟨hi, -, E, _, _, b, -, hb⟩ := no_power hc
  exact h _ hi E b hb

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/which-fields-are-perfect`. The rational numbers,
every field with four elements (there is one) and the fractions of polynomials with complex coefficients
are perfect, and the fractions of polynomials with coefficients modulo `3` are not. Then the
explanation: every field of characteristic `0` and every finite field is perfect, and the first and the
last field have characteristic `0`; the third has characteristic `3`, `t` has no cube root in it, and
`X³ - t` is irreducible and is `(X - b)³` in an extension. In characteristic `p` a field is perfect
exactly if every element has a `p`-th root. -/
theorem which_fields_are_perfect :
    (Perf.{0, v} ℚ ∧
      ((∀ (F : Type u) [Field F], Nat.card F = 4 → Perf.{u, v} F) ∧
        ∃ (F : Type) (_ : Field F), Nat.card F = 4) ∧
      ¬ Perf.{0, 0} (RatFunc (ZMod 3)) ∧ Perf.{0, v} (RatFunc ℂ)) ∧
    ((∀ (K : Type u) [Field K] [CharZero K], Perf.{u, v} K) ∧
      (∀ (K : Type u) [Field K] [Finite K], Perf.{u, v} K) ∧ CharZero ℚ ∧ CharZero (RatFunc ℂ)) ∧
    (CharP (RatFunc (ZMod 3)) 3 ∧ (¬ ∃ x : RatFunc (ZMod 3), x ^ 3 = RatFunc.X) ∧
      Irreducible (X ^ 3 - C RatFunc.X : (RatFunc (ZMod 3))[X]) ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra (RatFunc (ZMod 3)) E) (b : E),
        (X ^ 3 - C RatFunc.X : (RatFunc (ZMod 3))[X]).map (algebraMap _ E) = (X - C b) ^ 3 ∧
        Multiple (X ^ 3 - C RatFunc.X : (RatFunc (ZMod 3))[X]) b) ∧
    ∀ (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p],
      Perf.{u, u} K ↔ ∀ c : K, ∃ d : K, d ^ p = c := by
  have p2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have p3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cz : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  obtain ⟨hi, -, ex⟩ := no_power (no_root 3)
  refine ⟨⟨perf_of Perfect.step1, ⟨fun F _ h => ?_, GaloisField 2 2, inferInstance, ?_⟩, fun h => ?_,
    perf_of Perfect.step1⟩, ⟨fun K _ _ => perf_of Perfect.step1, fun K _ _ => perf_of Perfect.step4,
    inferInstance, cz⟩, ⟨inferInstance, fun ⟨x, hx⟩ => no_root 3 x hx, hi, ex⟩, fun K _ p _ _ =>
    perf_iff K p⟩
  · have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact perf_of Perfect.step4
  · rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  · obtain ⟨E, _, _, b, -, hb⟩ := ex
    exact h _ hi E b hb

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/roots-modulo-a-prime`. In each line there is
exactly one such integer, `3`, `4` and `2`. Then the explanation: `dᵖ ≡ d` modulo a prime number `p` for
every integer `d`, so each remainder is its own `p`-th root, and the only one; `d⁹ = (d³)³ ≡ d³ ≡ d`
modulo `3`; and `3⁵ = 243 = 48 · 5 + 3`. -/
theorem roots_modulo_a_prime :
    ((∀ d : ℤ, (0 ≤ d ∧ d ≤ 4) ∧ d ^ 5 % 5 = 3 ↔ d = 3) ∧
      (∀ d : ℤ, (0 ≤ d ∧ d ≤ 6) ∧ d ^ 7 % 7 = 4 ↔ d = 4) ∧
      ∀ d : ℤ, (0 ≤ d ∧ d ≤ 2) ∧ d ^ 9 % 3 = 2 ↔ d = 2) ∧
    (∀ p : ℕ, p.Prime → (∀ d : ℤ, d ^ p ≡ d [ZMOD p]) ∧ ∀ x y : ZMod p, y ^ p = x ↔ y = x) ∧
    (∀ d : ℤ, d ^ 9 = (d ^ 3) ^ 3 ∧ (d ^ 3) ^ 3 ≡ d ^ 3 [ZMOD 3] ∧ d ^ 3 ≡ d [ZMOD 3]) ∧
    (3 : ℤ) ^ 5 = 243 ∧ (243 : ℤ) = 48 * 5 + 3 := by
  have fermat (p : ℕ) (hp : p.Prime) (d : ℤ) : d ^ p ≡ d [ZMOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ZMod.pow_card]
  refine ⟨⟨fun d => ⟨?_, ?_⟩, fun d => ⟨?_, ?_⟩, fun d => ⟨?_, ?_⟩⟩, fun p hp => ⟨fermat p hp, ?_⟩,
    fun d => ⟨by ring, fermat 3 Nat.prime_three _, fermat 3 Nat.prime_three _⟩, by norm_num, by norm_num⟩
  any_goals (rintro rfl; norm_num)
  any_goals
    rintro ⟨⟨h0, h1⟩, h⟩
    interval_cases d <;> simp_all
  have : Fact p.Prime := ⟨hp⟩
  exact fun x y => by rw [ZMod.pow_card]

/-- The field `F` consists of the eight different sums of `1`, `x` and `x²`, with `1 + 1 = 0` and
`x³ = x + 1`. -/
structure EightElements (F : Type u) [Field F] (x : F) : Prop where
  all : ∀ z : F, z ∈ [0, 1, x, x + 1, x ^ 2, x ^ 2 + 1, x ^ 2 + x, x ^ 2 + x + 1]
  different : [0, 1, x, x + 1, x ^ 2, x ^ 2 + 1, x ^ 2 + x, x ^ 2 + x + 1].Nodup
  two : (1 : F) + 1 = 0
  cube : x ^ 3 = x + 1

/-- If a field has eight elements, and `1 + 1 = 0` and `x³ = x + 1`, then it consists of the sums. -/
theorem eight_of {F : Type u} [Field F] {x : F} (hF : Nat.card F = 8) (two : (1 : F) + 1 = 0)
    (cube : x ^ 3 = x + 1) : EightElements F x := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  have x0 : x ≠ 0 := by
    rintro rfl
    simp at cube
  have x1 : x + 1 ≠ 0 := cube ▸ pow_ne_zero 3 x0
  -- the sums other than `0` are products of `x` and `x + 1`
  have e1 : x ^ 2 + 1 ≠ 0 := by
    rw [show x ^ 2 + 1 = (x + 1) ^ 2 by linear_combination -x * two]
    exact pow_ne_zero 2 x1
  have e2 : x ^ 2 + x ≠ 0 := by
    rw [show x ^ 2 + x = x * (x + 1) by ring]
    exact mul_ne_zero x0 x1
  have e3 : x ^ 2 + x + 1 ≠ 0 := by
    rw [show x ^ 2 + x + 1 = x ^ 2 * (x + 1) by linear_combination -cube]
    exact mul_ne_zero (pow_ne_zero 2 x0) x1
  have e4 : x ^ 2 ≠ 0 := pow_ne_zero 2 x0
  have d : [0, 1, x, x + 1, x ^ 2, x ^ 2 + 1, x ^ 2 + x, x ^ 2 + x + 1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    grind
  refine ⟨fun z => ?_, d, two, cube⟩
  have : (List.toFinset [0, 1, x, x + 1, x ^ 2, x ^ 2 + 1, x ^ 2 + x, x ^ 2 + x + 1]) =
      Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup d, ← Nat.card_eq_fintype_card, hF]
    rfl
  exact List.mem_toFinset.1 (this ▸ Finset.mem_univ z)

/-- Every field with eight elements has such an element `x`. -/
theorem exists_eight {F : Type u} [Field F] (hF : Nat.card F = 8) : ∃ x : F, EightElements F x := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  have hF' : Fintype.card F = 8 := by rw [← Nat.card_eq_fintype_card, hF]
  have two : (1 : F) + 1 = 0 := by
    have h : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
    rw [hF'] at h
    exact (pow_eq_zero_iff three_ne_zero).1 (by push_cast at h; linear_combination h)
  obtain ⟨y, hy⟩ : ∃ y : F, y ∉ ({0, 1} : Finset F) := by
    by_contra! h
    have := Finset.card_le_card (fun z _ => h z : Finset.univ ⊆ ({0, 1} : Finset F))
    rw [Finset.card_univ, hF'] at this
    exact absurd (this.trans Finset.card_le_two) (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have h7 : y ^ 7 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one y hy.1
    rwa [hF'] at this
  have h : (y - 1) * ((y ^ 3 + y + 1) * (y ^ 3 + y ^ 2 + 1)) = 0 := by
    linear_combination h7 + (y ^ 4 - y ^ 3) * two
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hy.2)) with h | h
  · exact ⟨y, eight_of hF two (by linear_combination h - (y + 1) * two)⟩
  · refine ⟨y⁻¹, eight_of hF two ?_⟩
    have := hy.1
    field_simp
    linear_combination -h + (1 : F) * two

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/square-root-with-eight-elements`, for every field
that consists of the eight sums of `1`, `x` and `x²`, where `1 + 1 = 0` and `x³ = x + 1`. The square root
of `x` is `x² + x`, and it is the only one, so there is one, and neither `x + 1` nor `x²` is it. Then the
explanation: the steps of the calculation; different elements have different squares; `a⁷ = 1` for each
`a ≠ 0`, and `x = x⁸ = (x⁴)²`; and in every finite field with `pⁿ⁺¹` elements the power `a` to the `pⁿ`
is the only `p`-th root of `a`. At the end the first sentence of the question: every field with eight
elements has such an `x`, it consists of the eight sums for every `x` with these two equations, and there
is a field with eight elements. -/
theorem square_root_with_eight_elements :
    (∀ (F : Type u) [Field F] (x : F), EightElements F x →
      ((∀ z : F, z ^ 2 = x ↔ z = x ^ 2 + x) ∧ (x + 1) ^ 2 ≠ x ∧ (∃ z : F, z ^ 2 = x) ∧
        (x ^ 2) ^ 2 ≠ x) ∧
      (2 * x ^ 3 = 0 ∧ (x ^ 2 + x) ^ 2 = x ^ 4 + x ^ 2 ∧ x ^ 4 = x * x ^ 3 ∧ x * x ^ 3 = x ^ 2 + x ∧
        (x ^ 2 + x) + x ^ 2 = x) ∧
      (∀ y z : F, y ^ 2 = z ^ 2 → y = z) ∧
      (∀ a : F, a ≠ 0 → a ^ 7 = 1) ∧ x = x ^ 8 ∧ x ^ 8 = (x ^ 4) ^ 2) ∧
    (∀ (F : Type u) [Field F] (p n : ℕ), p.Prime → CharP F p → Nat.card F = p ^ (n + 1) →
      ∀ a d : F, d ^ p = a ↔ d = a ^ p ^ n) ∧
    ((∀ (F : Type u) [Field F], Nat.card F = 8 → (∃ x : F, EightElements F x) ∧
        ∀ x : F, (1 : F) + 1 = 0 → x ^ 3 = x + 1 → EightElements F x) ∧
      ∃ (F : Type) (_ : Field F), Nat.card F = 8) := by
  have p2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun F _ x h => ?_, fun F _ p n hp _ hF a d => ?_,
    fun F _ hF => ⟨exists_eight hF, fun x => eight_of hF⟩, GaloisField 2 3, inferInstance, ?_⟩
  · classical
    have two := h.two
    have cube := h.cube
    have root : (x ^ 2 + x) ^ 2 = x := by linear_combination (x + 2) * cube + (x ^ 2 + x + 1) * two
    have inj (y z : F) (e : y ^ 2 = z ^ 2) : y = z := by
      have : (y - z) ^ 2 = 0 := by linear_combination e + (z ^ 2 - y * z) * two
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have x0 : x ≠ 0 := by
      rintro rfl
      simp at cube
    have x7 : x ^ 7 = 1 := by
      linear_combination (x ^ 4 + x ^ 2 + x + 1) * cube + (x ^ 2 + x) * two
    have d := h.different
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at d
    have card : Nat.card F = 8 := by
      have := Nat.card_congr (Equiv.subtypeUnivEquiv
        (p := fun z => z ∈ (List.toFinset [0, 1, x, x + 1, x ^ 2, x ^ 2 + 1, x ^ 2 + x,
          x ^ 2 + x + 1])) fun z => List.mem_toFinset.2 (h.all z))
      rw [← this, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup h.different]
      rfl
    refine ⟨⟨fun z => ⟨fun e => inj z _ (e.trans root.symm), by rintro rfl; exact root⟩, fun e => ?_,
      ⟨_, root⟩, fun e => ?_⟩, ⟨by linear_combination x ^ 3 * two, by linear_combination x ^ 3 * two,
      by ring, by linear_combination x * cube, by linear_combination x ^ 2 * two⟩, inj, fun a ha => ?_,
      by linear_combination -x * x7, by ring⟩
    · have := inj _ _ (e.trans root.symm)
      exact d.2.2.2.1.2.2.1 this
    · have := inj _ _ (e.trans root.symm)
      exact x0 (by linear_combination -this)
    · have : Finite F := Nat.finite_of_card_ne_zero (by omega)
      have := Fintype.ofFinite F
      have := FiniteField.pow_card_sub_one_eq_one a ha
      rwa [← Nat.card_eq_fintype_card, card] at this
  · have : Fact p.Prime := ⟨hp⟩
    have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; exact pow_ne_zero _ hp.ne_zero)
    have := Fintype.ofFinite F
    have q (a : F) : a ^ p ^ (n + 1) = a := by
      rw [← hF, Nat.card_eq_fintype_card, FiniteField.pow_card]
    constructor
    · rintro rfl
      rw [← pow_mul, ← pow_succ', q]
    · rintro rfl
      rw [← pow_mul, ← pow_succ, q]
  · rw [GaloisField.card 2 3 three_ne_zero]
    norm_num

/-! ### Up and down -/

/-- For every prime `p` there is an algebraic element that is not separable: `b` with `bᵖ = t`. -/
theorem not_separable (p : ℕ) [hp : Fact p.Prime] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (RatFunc (ZMod p)) E) (b : E),
      IsAlgebraic (RatFunc (ZMod p)) b ∧ ¬ SepElt (RatFunc (ZMod p)) b := by
  obtain ⟨E, _, _, b, hb⟩ := FalseCount.exists_root p
  obtain ⟨int, e, -, -⟩ := ConsistentChoices.pure hb (no_root p)
  refine ⟨E, inferInstance, inferInstance, b, int.isAlgebraic, fun h => ?_⟩
  refine (Arche.Multiple.irreducibleTest (minpoly.irreducible int)).1 (sepElt_iff.1 h).2 ?_
  rw [e]
  exact (no_power (no_root p)).2.1

/-- A separable element stays separable over a larger field. -/
theorem sep_up {K : Type u} {M : Type v} {L : Type w} [Field K] [Field M] [Field L] [Algebra K M]
    [Algebra M L] [Algebra K L] [IsScalarTower K M L] {a : L} (h : SepElt K a) : SepElt M a := by
  obtain ⟨h1, h2⟩ := sepElt_iff.1 h
  exact sepElt_iff.2 ⟨h1.tower_top M,
    ((separable_map (algebraMap K M)).2 h2).of_dvd (minpoly.dvd_map_of_isScalarTower K M a)⟩

/-- Every element `a` is separable over `K(a)`, with the minimal polynomial `X - a`. -/
theorem sep_self {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (a : L) :
    SepElt K⟮a⟯ a ∧ minpoly K⟮a⟯ a = X - C (AdjoinSimple.gen K a) :=
  ⟨SeparableTower.sep_base (AdjoinSimple.gen K a), minpoly.eq_X_sub_C L (AdjoinSimple.gen K a)⟩

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/separable-in-steps`, for all fields `K ⊆ M ⊆ L`. The
first, the third and the fourth statement are always true. The second is not, with `M = K(a)` for an
algebraic `a`. Then the explanation: the minimal polynomial over `M` divides the one over `K`; the
separable elements form a field; and every `a`, separable over `K` or not, is separable over `K(a)`, with
the minimal polynomial `X - a`. -/
theorem separable_in_steps :
    ((∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
        [Algebra K L] [IsScalarTower K M L] (a : L), SepElt K a → SepElt M a) ∧
      (∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (a : L),
        IsAlgebraic K a ∧ SepElt K⟮a⟯ a ∧ ¬ SepElt K a) ∧
      (∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
        [Algebra K L] [IsScalarTower K M L], SepExt K M → SepExt M L → SepExt K L) ∧
      ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b : L), b ≠ 0 →
        SepElt K a → SepElt K b → SepElt K (a / b)) ∧
    (∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
      [Algebra K L] [IsScalarTower K M L] (a : L),
      minpoly M a ∣ (minpoly K a).map (algebraMap K M)) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L],
      ∃ S : IntermediateField K L, ∀ x : L, x ∈ S ↔ SepElt K x) ∧
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L),
      SepElt K⟮a⟯ a ∧ minpoly K⟮a⟯ a = X - C (AdjoinSimple.gen K a) := by
  refine ⟨⟨fun _ _ _ _ _ _ _ _ _ _ _ => sep_up, ?_, fun _ _ _ _ _ _ _ _ _ _ => SeparableTower.step3,
    fun K L _ _ _ a b _ ha hb => (SeparableTower.sepField K L).div_mem ha hb⟩,
    fun K M _ _ _ _ _ _ _ _ a => minpoly.dvd_map_of_isScalarTower K M a,
    fun K L _ _ _ => ⟨SeparableTower.sepField K L, fun _ => Iff.rfl⟩, fun _ _ _ _ _ => sep_self⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E, _, _, b, h1, h2⟩ := not_separable 2
  exact ⟨_, E, inferInstance, inferInstance, inferInstance, b, h1, (sep_self b).1, h2⟩

/-- Drill `dev.fld.embeddings.perfect.roots-coincide/good-plus-bad`, for all fields. If `a` is separable
and `b` algebraic but not separable over `K`, then `a + b` is not separable over `K`. There are such `a`
and `b`. Then the explanation: the separable elements form a field, `(a + b) - a = b`, and an algebraic
element plus a transcendental one is transcendental. -/
theorem good_plus_bad :
    (∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] (a b : E), SepElt K a →
      IsAlgebraic K b → ¬ SepElt K b → ¬ SepElt K (a + b)) ∧
    (∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E) (a b : E), SepElt K a ∧
      IsAlgebraic K b ∧ ¬ SepElt K b) ∧
    (∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E],
      ∃ S : IntermediateField K E, ∀ x : E, x ∈ S ↔ SepElt K x) ∧
    (∀ (E : Type v) [Field E] (a b : E), (a + b) - a = b) ∧
    ∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] (a t : E), IsAlgebraic K a →
      Transcendental K t → Transcendental K (a + t) := by
  refine ⟨fun K E _ _ _ a b ha _ hb h => hb ?_, ?_,
    fun K L _ _ _ => ⟨SeparableTower.sepField K L, fun _ => Iff.rfl⟩,
    fun _ _ a b => add_sub_cancel_left a b, fun K E _ _ _ a t ha ht h => ht ?_⟩
  · rw [← add_sub_cancel_left a b]
    exact (SeparableTower.sepField K E).sub_mem h ha
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨E, _, _, b, h1, h2⟩ := not_separable 2
    exact ⟨_, E, inferInstance, inferInstance, inferInstance, 1, b,
      by simpa using SeparableTower.sep_base (L := E) (1 : RatFunc (ZMod 2)), h1, h2⟩
  · rw [← add_sub_cancel_left a t]
    exact h.sub ha

end

end Arche.Drills.Items.RootsCoincide
