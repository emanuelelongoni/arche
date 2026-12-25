import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Algebra.Ring.Units

/-!
# Elements that are invertible on one side only

The proof of `ring.cancel.many-inverses`, with the example `ring.cancel.eg-calculus` and the
witness of `ring.cancel.false-product-units`: differentiation and integration of polynomials.
-/

namespace Arche.Lessons.Next.N1Cancel.OneSided

section ManyInverses

variable {R : Type*} [Ring R] {a b : R}

/-- Step 1. The first claim: the defect is not zero. -/
theorem defect_ne_zero (hba : b * a ≠ 1) : 1 - b * a ≠ 0 :=
  fun h => hba (sub_eq_zero.mp h).symm

/-- Step 1. `a e = a - (a b) a = 0`. -/
theorem mul_defect (hab : a * b = 1) : a * (1 - b * a) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]

/-- Step 1. `e b = b - b (a b) = 0`. -/
theorem defect_mul (hab : a * b = 1) : (1 - b * a) * b = 0 := by
  rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]

/-- Step 1. `e² = e - (e b) a = e`. -/
theorem defect_idem (hab : a * b = 1) : (1 - b * a) * (1 - b * a) = 1 - b * a := by
  rw [mul_sub (1 - b * a), mul_one, ← mul_assoc, defect_mul hab, zero_mul, sub_zero]

/-- `a ^ (k + m) b ^ m = a ^ k`, from `a ^ m b ^ m = 1`. -/
theorem pow_add_mul_pow (hab : a * b = 1) (k m : ℕ) : a ^ (k + m) * b ^ m = a ^ k := by
  rw [pow_add, mul_assoc, pow_mul_pow_eq_one m hab, mul_one]

/-- `a ^ m b ^ (m + k) = b ^ k`, from `a ^ m b ^ m = 1`. -/
theorem pow_mul_pow_add (hab : a * b = 1) (m k : ℕ) : a ^ m * b ^ (m + k) = b ^ k := by
  rw [pow_add, ← mul_assoc, pow_mul_pow_eq_one m hab, one_mul]

/-- Step 2. Each `b + e a ^ n` is a right inverse of `a`. -/
theorem right_inverse (hab : a * b = 1) (n : ℕ) : a * (b + (1 - b * a) * a ^ n) = 1 := by
  rw [mul_add, ← mul_assoc, mul_defect hab, zero_mul, add_zero, hab]

/-- Step 3. For `m < n` the right inverses with the numbers `m` and `n` are different. -/
theorem ne_of_lt (hab : a * b = 1) (hba : b * a ≠ 1) {m n : ℕ} (hmn : m < n) :
    b + (1 - b * a) * a ^ m ≠ b + (1 - b * a) * a ^ n := by
  intro h
  have h1 : (1 - b * a) * a ^ m = (1 - b * a) * a ^ n := add_left_cancel h
  obtain ⟨k, rfl⟩ : ∃ k, n = (k + 1) + m := ⟨n - m - 1, by omega⟩
  -- multiply by `b ^ m` on the right
  have h2 : 1 - b * a = (1 - b * a) * a ^ (k + 1) := by
    have := congrArg (· * b ^ m) h1
    simpa only [mul_assoc, pow_mul_pow_eq_one m hab, pow_add_mul_pow hab, mul_one] using this
  -- multiply by `b ^ (k + 1)` on the right
  have h3 : (1 - b * a) * b ^ (k + 1) = 1 - b * a := by
    have := congrArg (· * b ^ (k + 1)) h2
    simpa only [mul_assoc, pow_mul_pow_eq_one (k + 1) hab, mul_one] using this
  have h4 : (1 - b * a) * b ^ (k + 1) = 0 := by
    rw [pow_succ', ← mul_assoc, defect_mul hab, zero_mul]
  exact defect_ne_zero hba (h3.symm.trans h4)

/-- Step 3, for any two different numbers. -/
theorem injective (hab : a * b = 1) (hba : b * a ≠ 1) :
    Function.Injective fun n : ℕ => b + (1 - b * a) * a ^ n := by
  intro m n h
  rcases lt_trichotomy m n with hl | he | hl
  · exact absurd h (ne_of_lt hab hba hl)
  · exact he
  · exact absurd h.symm (ne_of_lt hab hba hl)

/-- Step 4. If `b a ≠ 1`, there are infinitely many right inverses. -/
theorem infinite (hab : a * b = 1) (hba : b * a ≠ 1) : {x : R | a * x = 1}.Infinite :=
  Set.infinite_of_injective_forall_mem (injective hab hba) (right_inverse hab)

/-- Step 4. The right inverses of `a` are exactly the `b + e x`. -/
theorem right_inverse_iff (hab : a * b = 1) (c : R) :
    a * c = 1 ↔ ∃ x, c = b + (1 - b * a) * x := by
  constructor
  · intro hac
    -- `d = c - b` satisfies `a d = 0`, so `e d = d - b (a d) = d`
    have had : a * (c - b) = 0 := by rw [mul_sub, hac, hab, sub_self]
    have hed : (1 - b * a) * (c - b) = c - b := by
      rw [sub_mul, one_mul, mul_assoc, had, mul_zero, sub_zero]
    exact ⟨c - b, by rw [hed, add_sub_cancel]⟩
  · rintro ⟨x, rfl⟩
    rw [mul_add, ← mul_assoc, mul_defect hab, zero_mul, add_zero, hab]

/-- **ring.cancel.many-inverses.proof.** Let `a b = 1`, `b a ≠ 1` and `e = 1 - b a`. (a) `e ≠ 0`,
`e² = e`, `a e = 0`, `e b = 0`. (b) The `b + e a ^ n` are right inverses of `a`, and no two are
equal. (c) The right inverses of `a` are exactly the `b + e x`. So an element of a ring has no right
inverse, exactly one or infinitely many, and if it has exactly one, it is a unit. -/
theorem manyInverses (R : Type*) [Ring R] :
    (∀ a b : R, a * b = 1 → b * a ≠ 1 → ∀ e : R, e = 1 - b * a →
      (e ≠ 0 ∧ e ^ 2 = e ∧ a * e = 0 ∧ e * b = 0) ∧
      (∀ n : ℕ, a * (b + e * a ^ n) = 1) ∧
      (∀ m n : ℕ, m ≠ n → b + e * a ^ m ≠ b + e * a ^ n) ∧
      (∀ c : R, a * c = 1 ↔ ∃ x, c = b + e * x)) ∧
    (∀ a : R, (¬ ∃ x, a * x = 1) ∨ (∃! x, a * x = 1) ∨ {x : R | a * x = 1}.Infinite) ∧
    (∀ a : R, (∃! x, a * x = 1) → IsUnit a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b hab hba e rfl
    exact ⟨⟨defect_ne_zero hba, by rw [pow_two, defect_idem hab], mul_defect hab, defect_mul hab⟩,
      right_inverse hab, fun m n hmn h => hmn (injective hab hba h),
      right_inverse_iff hab⟩
  · intro a
    by_cases h : ∃ x, a * x = 1
    · obtain ⟨b, hab⟩ := h
      by_cases hba : b * a = 1
      · refine Or.inr (Or.inl ⟨b, hab, fun x hx => ?_⟩)
        calc x = b * a * x := by rw [hba, one_mul]
          _ = b := by rw [mul_assoc, hx, mul_one]
      · exact Or.inr (Or.inr (infinite hab hba))
    · exact Or.inl h
  · rintro a ⟨b, hab, huniq⟩
    by_cases hba : b * a = 1
    · exact ⟨⟨a, b, hab, hba⟩, rfl⟩
    · have hsub : {x : R | a * x = 1} ⊆ {b} := fun x hx => huniq x hx
      exact absurd ((Set.finite_singleton b).subset hsub) (infinite hab hba)

end ManyInverses

section Calculus

open Polynomial

/-- The ring of linear maps of the real polynomials to themselves. -/
abbrev Maps := Module.End ℝ ℝ[X]

/-- Differentiation. -/
noncomputable def D : Maps := derivative

/-- Integration from `0`, given on the powers of `x` by `x ^ k ↦ x ^ (k + 1) / (k + 1)`.
That it is the integral is `J_eval`. -/
noncomputable def J : Maps :=
  lsum fun k => (1 / ((k : ℝ) + 1)) • monomial (k + 1)

theorem D_pow (k : ℕ) : D (X ^ k) = (k : ℝ) • X ^ (k - 1) := by
  rw [D, derivative_X_pow, smul_eq_C_mul]

theorem J_monomial (k : ℕ) (c : ℝ) : J (monomial k c) = monomial (k + 1) (c / (k + 1)) := by
  rw [J, lsum_apply, sum_monomial_index _ _ (by simp), LinearMap.smul_apply, smul_monomial,
    smul_eq_mul]
  congr 1
  ring

theorem J_pow (k : ℕ) : J (X ^ k) = (1 / ((k : ℝ) + 1)) • X ^ (k + 1) := by
  rw [X_pow_eq_monomial, J_monomial, X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]

/-- First integrating and then differentiating changes nothing. -/
theorem D_mul_J : D * J = 1 := by
  refine lhom_ext' fun k => LinearMap.ext fun c => ?_
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  change derivative (J (monomial k c)) = monomial k c
  rw [J_monomial, derivative_monomial, Nat.add_sub_cancel]
  congr 1
  push_cast
  field_simp

/-- The value of `J f` at `0` is `0`. -/
theorem J_eval_zero (f : ℝ[X]) : (J f).eval 0 = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, hp, hq, add_zero]
  | monomial k c => rw [J_monomial, eval_monomial, zero_pow (Nat.succ_ne_zero k), mul_zero]

/-- `(J f)(x)` is the integral of `f` from `0` to `x`. -/
theorem J_eval (f : ℝ[X]) (x : ℝ) : (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t := by
  have hd : derivative (J f) = f := LinearMap.congr_fun D_mul_J f
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun t => (J f).eval t) (f' := fun t => f.eval t)
    (fun t _ => by simpa only [hd] using (J f).hasDerivAt t)
    (f.continuous.intervalIntegrable 0 x)
  rw [h, J_eval_zero, sub_zero]

/-- In the other order the constant is lost: `J D f = f - f(0)`. -/
theorem J_mul_D (f : ℝ[X]) : (J * D) f = f - C (f.eval 0) := by
  refine Polynomial.funext fun x => ?_
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun t => f.eval t) (f' := fun t => (derivative f).eval t)
    (fun t _ => f.hasDerivAt t) ((derivative f).continuous.intervalIntegrable 0 x)
  change (J (derivative f)).eval x = _
  rw [J_eval, h, eval_sub, eval_C]

/-- `e = 1 - J D` sends `f` to the constant `f(0)`. -/
theorem defect_apply (f : ℝ[X]) : (1 - J * D : Maps) f = C (f.eval 0) := by
  rw [LinearMap.sub_apply, J_mul_D, one_apply_eq_self, sub_sub_cancel]

theorem J_mul_D_ne_one : J * D ≠ 1 := by
  intro h
  have h1 := defect_apply 1
  rw [h, sub_self, LinearMap.zero_apply, eval_one, map_one] at h1
  exact zero_ne_one h1

theorem D_pow_apply (n : ℕ) (f : ℝ[X]) : (D ^ n) f = derivative^[n] f := by
  rw [pow_apply_eq_iterate]; rfl

/-- `e X f` is the constant `(X f)(0)`. -/
theorem defect_mul_apply (Y : Maps) (f : ℝ[X]) :
    ((1 - J * D) * Y : Maps) f = C ((Y f).eval 0) := by
  rw [mul_apply_eq_comp, defect_apply]

/-- All right inverses of `D`: as they are the `J + e Y`, they are the maps
`f ↦ ∫₀ˣ f + ℓ(f)` with a linear map `ℓ` to the real numbers. -/
theorem all_right_inverses (Z : Maps) :
    D * Z = 1 ↔ ∃ l : ℝ[X] →ₗ[ℝ] ℝ, ∀ (f : ℝ[X]) (x : ℝ),
      (Z f).eval x = (∫ t in (0 : ℝ)..x, f.eval t) + l f := by
  rw [((manyInverses Maps).1 D J D_mul_J J_mul_D_ne_one _ rfl).2.2.2 Z]
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨leval 0 ∘ₗ Y, fun f x => ?_⟩
    rw [LinearMap.add_apply, defect_mul_apply, eval_add, eval_C, J_eval]
    rfl
  · rintro ⟨l, hl⟩
    -- take for `Y f` the constant polynomial `l f`
    refine ⟨monomial 0 ∘ₗ l, LinearMap.ext fun f => Polynomial.funext fun x => ?_⟩
    rw [hl, LinearMap.add_apply, defect_mul_apply, eval_add, eval_C, J_eval, LinearMap.comp_apply,
      eval_monomial, pow_zero, mul_one]

/-- **ring.cancel.eg-calculus.** `D` and `J` are given by the formulas of the atom. `D J = 1`,
`J D f = f - f(0)`, so `J D ≠ 1`, and `e = 1 - J D` sends `f` to `f(0)`; the case `3 x² + 5`.
The maps `J + e D ^ n` are different right inverses of `D`; they send `f` to
`∫₀ˣ f + f⁽ⁿ⁾(0)`, which is an antiderivative of `f`. All right inverses
are the `J + e Y`, `e Y f` is the constant `(Y f)(0)`, and so they are the maps
`f ↦ ∫₀ˣ f + ℓ(f)` with any linear `ℓ`. -/
theorem calculus :
    (∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧
    (∀ (f : ℝ[X]) (x : ℝ), (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t) ∧
    (∀ k : ℕ, D (X ^ k) = (k : ℝ) • X ^ (k - 1)) ∧
    (∀ k : ℕ, J (X ^ k) = (1 / ((k : ℝ) + 1)) • X ^ (k + 1)) ∧
    D * J = 1 ∧ (∀ f : ℝ[X], (J * D) f = f - C (f.eval 0)) ∧ J * D ≠ 1 ∧
    (∀ f : ℝ[X], (1 - J * D : Maps) f = C (f.eval 0)) ∧
    ((J * D) (3 * X ^ 2 + 5 : ℝ[X]) = 3 * X ^ 2 ∧
      (1 - J * D : Maps) (3 * X ^ 2 + 5 : ℝ[X]) = 5) ∧
    (∀ n : ℕ, D * (J + (1 - J * D) * D ^ n) = 1) ∧
    (∀ m n : ℕ, m ≠ n → J + (1 - J * D) * D ^ m ≠ J + (1 - J * D) * D ^ n) ∧
    (∀ (n : ℕ) (f : ℝ[X]) (x : ℝ), ((J + (1 - J * D) * D ^ n : Maps) f).eval x =
      (∫ t in (0 : ℝ)..x, f.eval t) + (derivative^[n] f).eval 0) ∧
    (∀ (n : ℕ) (f : ℝ[X]), derivative ((J + (1 - J * D) * D ^ n : Maps) f) = f) ∧
    (∀ Z : Maps, D * Z = 1 ↔ ∃ Y : Maps, Z = J + (1 - J * D) * Y) ∧
    (∀ (Y : Maps) (f : ℝ[X]), ((1 - J * D) * Y : Maps) f = C ((Y f).eval 0)) ∧
    (∀ Z : Maps, D * Z = 1 ↔ ∃ l : ℝ[X] →ₗ[ℝ] ℝ, ∀ (f : ℝ[X]) (x : ℝ),
      (Z f).eval x = (∫ t in (0 : ℝ)..x, f.eval t) + l f) := by
  have h5 : (1 - J * D : Maps) (3 * X ^ 2 + 5 : ℝ[X]) = 5 := by
    rw [defect_apply]
    have : (3 * X ^ 2 + 5 : ℝ[X]).eval 0 = 5 := by simp
    rw [this]; rfl
  obtain ⟨-, hr, hne, hall⟩ := (manyInverses Maps).1 D J D_mul_J J_mul_D_ne_one _ rfl
  refine ⟨fun f x => (f.deriv).symm, J_eval, D_pow, J_pow, D_mul_J, J_mul_D, J_mul_D_ne_one,
    defect_apply, ⟨?_, h5⟩, hr, hne, ?_, fun n f => LinearMap.congr_fun (hr n) f,
    hall, defect_mul_apply, all_right_inverses⟩
  · have h : (J * D) (3 * X ^ 2 + 5 : ℝ[X]) =
        (3 * X ^ 2 + 5) - (1 - J * D : Maps) (3 * X ^ 2 + 5 : ℝ[X]) := by
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_sub_cancel]
    rw [h, h5, add_sub_cancel_right]
  · intro n f x
    rw [LinearMap.add_apply, mul_apply_eq_comp, defect_apply, eval_add, eval_C, J_eval,
      D_pow_apply]

/-- **ring.cancel.false-product-units.witness.** In the ring of linear maps of the real
polynomials, `D J = 1` is a unit; `J D` sends the constant polynomial `1` to `0`, so it is not
injective and is not a unit. The remark: for real `r ≠ 0`, `r - a b` and `r - b a` are units
together in every real algebra. -/
theorem falseProductUnits :
    (D * J = 1 ∧ IsUnit (D * J) ∧ (J * D) 1 = 0 ∧ ¬ Function.Injective (J * D) ∧
      ¬ IsUnit (J * D)) ∧
    (¬ ∀ (R : Type) [Ring R] (a b : R), IsUnit (a * b) → IsUnit (b * a)) ∧
    (∀ (A : Type) [Ring A] [Algebra ℝ A] (a b : A) (r : ℝ), r ≠ 0 →
      (IsUnit (r • (1 : A) - a * b) ↔ IsUnit (r • (1 : A) - b * a))) := by
  have h0 : (J * D) (1 : ℝ[X]) = 0 := by rw [J_mul_D, eval_one, map_one, sub_self]
  have hinj : ¬ Function.Injective (J * D) := fun h =>
    one_ne_zero (h (h0.trans (map_zero (J * D)).symm))
  have hunit : IsUnit (D * J) := by rw [D_mul_J]; exact isUnit_one
  have hnot : ¬ IsUnit (J * D) := by
    rintro ⟨u, hu⟩
    refine hinj fun f g hfg => ?_
    have h : ∀ q : ℝ[X], (↑u⁻¹ : Maps) ((J * D) q) = q := fun q => by
      rw [← hu, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    rw [← h f, hfg, h g]
  refine ⟨⟨D_mul_J, hunit, h0, hinj, hnot⟩, fun h => hnot (h Maps D J hunit), ?_⟩
  -- divide by `r` and use the theorem on `1 - a b` and `1 - b a`
  have key : ∀ (A : Type) [Ring A] [Algebra ℝ A] (a b : A) (r : ℝ), r ≠ 0 →
      IsUnit (r • (1 : A) - a * b) → IsUnit (r • (1 : A) - b * a) := by
    intro A _ _ a b r hr h
    have e1 : r • (1 : A) - a * b = Units.mk0 r hr • (1 - (r⁻¹ • a) * b) := by
      rw [Units.smul_mk0, smul_sub, smul_mul_assoc, smul_inv_smul₀ hr]
    have e2 : r • (1 : A) - b * a = Units.mk0 r hr • (1 - b * (r⁻¹ • a)) := by
      rw [Units.smul_mk0, smul_sub, mul_smul_comm, smul_inv_smul₀ hr]
    rw [e1, isUnit_smul_iff] at h
    rw [e2, isUnit_smul_iff]
    exact TauCeti.isUnit_one_sub_mul_comm.mp h
  exact fun A _ _ a b r hr => ⟨key A a b r hr, key A b a r hr⟩

end Calculus

end Arche.Lessons.Next.N1Cancel.OneSided
