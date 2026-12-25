import Arche.Lessons.First.W2Sequences.Ends
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

namespace Arche.Developments.TwiceOnFourHours.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.sequences.ends.twice-on-four-hours`, the problem
"Derivatives with few numbers". `D` is Mathlib's derivative of polynomials, a linear map with
`D(xⁿ) = n xⁿ⁻¹`. A field with two or three elements is any field `F` with so many elements.
-/

open Polynomial Function Arche.Lessons.First.W2Sequences.Ends

/-- The derivative of polynomials. -/
noncomputable abbrev D (F : Type*) [Field F] : F[X] →ₗ[F] F[X] := derivative

/-- Only powers `xⁿ` with `n` divisible by `p` occur in `q`. -/
def OnlyPowers {F : Type*} [Field F] (p : ℕ) (q : F[X]) : Prop := ∀ n, q.coeff n ≠ 0 → p ∣ n

section
variable {F : Type*} [Field F]

/-- In a field with `p` elements, `p` prime, a number `k` is `0` exactly when `p` divides `k`. -/
theorem cast_zero_iff {p : ℕ} (hp : p.Prime) (h : Nat.card F = p) (k : ℕ) :
    (k : F) = 0 ↔ p ∣ k := by
  have : Finite F := Nat.finite_of_card_ne_zero (h ▸ hp.ne_zero)
  have : Fintype F := Fintype.ofFinite F
  have h0 : (p : F) = 0 := by rw [← h, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  exact CharP.cast_eq_zero_iff F p k

/-- What dies under `D`. -/
theorem ker_iff {p : ℕ} (hp : p.Prime) (h : Nat.card F = p) (q : F[X]) :
    D F q = 0 ↔ OnlyPowers p q := by
  constructor
  · intro hq n hn
    cases n with
    | zero => exact dvd_zero p
    | succ n =>
      have h1 : q.coeff (n + 1) * ((n : F) + 1) = 0 := by
        rw [← coeff_derivative]; exact congrArg (fun r : F[X] => r.coeff n) hq
      exact (cast_zero_iff hp h _).1 (by
        push_cast; exact (mul_eq_zero.1 h1).resolve_left hn)
  · intro hq
    ext n
    rw [coeff_derivative, coeff_zero]
    by_cases hn : q.coeff (n + 1) = 0
    · rw [hn, zero_mul]
    · have := (cast_zero_iff hp h _).2 (hq _ hn)
      push_cast at this
      rw [this, mul_zero]

/-- With two elements exactly the polynomials that die arrive. -/
theorem two (h : Nat.card F = 2) (q : F[X]) : (∃ r, D F r = q) ↔ D F q = 0 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast (cast_zero_iff Nat.prime_two h 2).2 dvd_rfl
  constructor
  · rintro ⟨r, rfl⟩
    ext n
    have : ((n : F) + 1) * ((n : F) + 1 + 1) = 0 := by
      have := (cast_zero_iff Nat.prime_two h ((n + 1) * (n + 2))).2 (Nat.even_mul_succ_self _).two_dvd
      push_cast at this
      linear_combination this
    simp only [coeff_derivative, coeff_zero]
    push_cast
    linear_combination (r.coeff (n + 1 + 1)) * this
  · intro hq
    exact ⟨X * q, by simp only [derivative_mul, derivative_X, one_mul]; rw [hq]; simp⟩

/-- With three elements exactly the polynomials that die under `D` arrive under `D²`. -/
theorem three (h : Nat.card F = 3) (q : F[X]) : (∃ r, D F (D F r) = q) ↔ D F q = 0 := by
  have h3 : (3 : F) = 0 := by exact_mod_cast (cast_zero_iff Nat.prime_three h 3).2 dvd_rfl
  constructor
  · rintro ⟨r, rfl⟩
    ext n
    have : ((n : F) + 1) * ((n : F) + 1 + 1) * ((n : F) + 1 + 1 + 1) = 0 := by
      have h' : 3 ∣ (n + 1) * (n + 2) * (n + 3) := by
        rcases (by omega : 3 ∣ n + 1 ∨ 3 ∣ n + 2 ∨ 3 ∣ n + 3) with h | h | h
        · exact (h.mul_right _).mul_right _
        · exact (h.mul_left _).mul_right _
        · exact h.mul_left _
      have := (cast_zero_iff Nat.prime_three h _).2 h'
      push_cast at this
      linear_combination this
    simp only [coeff_derivative, coeff_zero]
    push_cast
    linear_combination (r.coeff (n + 1 + 1 + 1)) * this
  · intro hq
    have hq' : derivative q = 0 := hq
    have h3' : (3 : F[X]) = 0 := by
      rw [← map_ofNat (C : F →+* F[X]) 3, h3, map_zero]
    refine ⟨2 * X ^ 2 * q, ?_⟩
    simp only [derivative_mul, hq', mul_zero, add_zero, derivative_X_pow, derivative_ofNat,
      zero_mul, zero_add, Nat.cast_ofNat, map_ofNat, derivative_X, Nat.add_one_sub_one, pow_one,
      mul_one]
    linear_combination q * h3'

end

/-- The claim `m6`, with the answer to the question in the third part: no other power of `D`, taken as
the first arrow, has the image that `D` kills. -/
theorem certificate.{u} :
    -- the derivative
    (∀ (F : Type u) [Field F] (n : ℕ), D F (X ^ n) = C (n : F) * X ^ (n - 1)) ∧
    -- the real numbers: `0 → ℝ → ℝ[x] → ℝ[x] → 0` is exact
    ((∀ q : ℝ[X], D ℝ q = 0 ↔ ∃ c : ℝ, q = C c) ∧ Surjective (D ℝ) ∧
      Injective (C : ℝ → ℝ[X])) ∧
    -- two elements: what dies and what arrives are the polynomials with only even powers,
    -- so `D` followed by `D` is exact; but `x²` dies and is not constant, and `x` does not arrive
    (∀ (F : Type u) [Field F], Nat.card F = 2 →
      (∀ q : F[X], D F q = 0 ↔ OnlyPowers 2 q) ∧ (∀ q : F[X], (∃ r, D F r = q) ↔ OnlyPowers 2 q) ∧
      ExactAt (D F) (D F) ∧
      (D F (X ^ 2) = 0 ∧ ¬ ∃ c : F, (X ^ 2 : F[X]) = C c) ∧ ¬ ∃ r, D F r = X) ∧
    -- three elements: what dies under `D` and what arrives under `D²`
    (∀ (F : Type u) [Field F], Nat.card F = 3 →
      (∀ q : F[X], D F q = 0 ↔ OnlyPowers 3 q) ∧
      (∀ q : F[X], (∃ r, D F (D F r) = q) ↔ OnlyPowers 3 q) ∧
      ∀ k : ℕ, ExactAt ((D F) ^ k) (D F) ↔ k = 2) := by
  refine ⟨fun F _ n => derivative_X_pow n, ⟨fun q => ⟨fun h => ?_, ?_⟩, fun q => ?_, C_injective⟩,
    fun F _ h => ?_, fun F _ h => ?_⟩
  · exact ⟨_, eq_C_of_derivative_eq_zero h⟩
  · rintro ⟨c, rfl⟩; exact derivative_C
  · induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ := hq
      exact ⟨r + s, by rw [map_add, hr, hs]⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [derivative_monomial]
      push_cast
      rw [div_mul_cancel₀ _ this]
  · have k := ker_iff Nat.prime_two h
    have not1 : ¬ OnlyPowers 2 (X : F[X]) := fun H => by
      have := H 1 (by simp)
      omega
    refine ⟨k, fun q => (two h q).trans (k q), Submodule.ext fun q => two h q, ⟨(k _).2 ?_, ?_⟩,
      fun H => not1 ((k _).1 ((two h X).1 H))⟩
    · intro n hn
      rw [coeff_X_pow] at hn
      exact ⟨1, by by_contra h'; exact hn (ite_eq_right h')⟩
    · rintro ⟨c, hc⟩
      have := congrArg natDegree hc
      rw [natDegree_X_pow, natDegree_C] at this
      omega
  · have k := ker_iff Nat.prime_three h
    have ex2 : ExactAt ((D F) ^ 2) (D F) := Submodule.ext fun q => by
      rw [LinearMap.mem_range, LinearMap.mem_ker, ← three h q]
      simp only [pow_two, mul_apply_eq_comp]
    have dX : D F X ≠ 0 := by rw [show D F X = 1 from derivative_X]; exact one_ne_zero
    refine ⟨k, fun q => (three h q).trans (k q), fun j => ⟨fun H => ?_, fun e => e ▸ ex2⟩⟩
    have mem : ∀ q, (∃ r, ((D F) ^ j) r = q) ↔ D F q = 0 := fun q => (H.mem_iff q).symm
    by_contra hj
    rcases (show j = 0 ∨ j = 1 ∨ ∃ i, j = i + 3 from
      (by omega : j = 0 ∨ j = 1 ∨ 3 ≤ j).imp_right (Or.imp_right fun h => ⟨j - 3, by omega⟩)) with rfl | rfl | ⟨i, rfl⟩
    · exact dX ((mem X).1 ⟨X, by simp⟩)
    · refine dX ((mem X).1 ⟨C 2 * X ^ 2, ?_⟩)
      have h3 : (3 : F) = 0 := by exact_mod_cast (cast_zero_iff Nat.prime_three h 3).2 dvd_rfl
      have h3' : (3 : F[X]) = 0 := by
        rw [← map_ofNat (C : F →+* F[X]) 3, h3, map_zero]
      rw [pow_one, show D F (C 2 * X ^ 2) = 2 * (2 * X) by
        simp only [derivative_mul, derivative_X_pow, map_ofNat, derivative_ofNat, zero_mul, zero_add,
          Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]]
      linear_combination (X : F[X]) * h3'
    · -- `D³ = 0`, but `1` dies
      obtain ⟨r, hr⟩ := (mem 1).2 derivative_one
      have h0 : ((D F) ^ (i + 3)) r = 0 := by
        rw [show i + 3 = 1 + (2 + i) by omega, pow_add, pow_add, pow_one]
        simp only [mul_apply_eq_comp]
        exact (ex2.mem_iff _).2 ⟨_, rfl⟩
      exact one_ne_zero (hr.symm.trans h0)

end Arche.Developments.TwiceOnFourHours.Claim6
