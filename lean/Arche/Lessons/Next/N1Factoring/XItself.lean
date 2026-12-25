import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Can X itself be a product?
-/

namespace Arche.Lessons.Next.N1Factoring.XItself

open Polynomial

variable {R : Type*} [CommRing R]

/-- `X` is not a unit: setting `X = 0` would make `0` a unit. -/
theorem not_unit [Nontrivial R] : ¬ IsUnit (X : R[X]) := fun h => by
  have := h.map (evalRingHom (0 : R))
  simp at this

/-- Step 1. The two comparisons of coefficients, and the idempotent `e = a b'`. -/
theorem step1 {f g : R[X]} (h : X = f * g) :
    f.coeff 0 * g.coeff 0 = 0 ∧ f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 = 1 ∧
    (f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 1) = f.coeff 0 * g.coeff 1 := by
  have h0 : f.coeff 0 * g.coeff 0 = 0 := by rw [← mul_coeff_zero, ← h, coeff_X_zero]
  have h1 : f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 = 1 := by
    rw [← mul_coeff_one, ← h, coeff_X_one]
  refine ⟨h0, h1, ?_⟩
  -- `e (1 - e) = a b' · a' b = 0`
  have : (f.coeff 0 * g.coeff 1) * (f.coeff 1 * g.coeff 0) = 0 := by
    linear_combination (g.coeff 1 * f.coeff 1) * h0
  linear_combination (f.coeff 0 * g.coeff 1) * h1 - this

/-- Step 2, the case `e = 1`: then `f` is a unit. -/
theorem step2 {f g : R[X]} (h : X = f * g) (he : f.coeff 0 * g.coeff 1 = 1) : IsUnit f := by
  have ha : IsUnit (f.coeff 0) := IsUnit.of_mul_eq_one _ he
  have hb : g.coeff 0 = 0 := ha.mul_right_eq_zero.1 (step1 h).1
  obtain ⟨g₁, rfl⟩ := X_dvd_iff.2 hb
  refine IsUnit.of_mul_eq_one g₁ ?_
  ext n
  have := congrArg (fun q : R[X] => q.coeff (n + 1)) h
  rw [show f * (X * g₁) = X * (f * g₁) by ring, coeff_X_mul] at this
  rw [← this, coeff_X, coeff_one]
  simp

theorem irreducible_of [Nontrivial R] (hR : ∀ e : R, e * e = e → e = 0 ∨ e = 1) :
    Irreducible (X : R[X]) := by
  refine ⟨not_unit, fun f g h => ?_⟩
  obtain ⟨h0, h1, h2⟩ := step1 h
  rcases hR _ h2 with he | he
  · -- exchanging `f` and `g` exchanges `e` and `1 - e`
    refine Or.inr (step2 (h.trans (mul_comm f g)) ?_)
    rw [he, zero_add] at h1
    rw [mul_comm, h1]
  · exact Or.inl (step2 h he)

/-- Step 3. The product. -/
theorem split {e : R} (he : e * e = e) :
    (X : R[X]) = (C e * X + C (1 - e)) * (C (1 - e) * X + C e) := by
  have h1 : C e * C (1 - e) = (0 : R[X]) := by
    rw [← C_mul, mul_sub, mul_one, he, sub_self, C_0]
  have h2 : C e * C e + C (1 - e) * C (1 - e) = (1 : R[X]) := by
    rw [← C_mul, ← C_mul, ← C_add, ← C_1]; congr 1; linear_combination 2 * he
  linear_combination (-(X : R[X]) ^ 2 - 1) * h1 - X * h2

/-- Step 3. A factor `e X + 1 - e` with an inverse has `e = 0`. -/
theorem not_unit_factor {e : R} (he : e * e = e) (h : IsUnit (C e * X + C (1 - e))) : e = 0 := by
  obtain ⟨q, hq⟩ := h.exists_right_inv
  have h0 := congrArg (eval 0) hq
  simp only [eval_mul, eval_add, eval_C, eval_X, mul_zero, zero_add, eval_one] at h0
  linear_combination (-e) * h0 - (eval 0 q) * he

theorem idempotents_of (h : Irreducible (X : R[X])) (e : R) (he : e * e = e) : e = 0 ∨ e = 1 := by
  rcases h.isUnit_or_isUnit (split he) with hu | hu
  · exact Or.inl (not_unit_factor he hu)
  · right
    have := not_unit_factor (e := 1 - e) (by linear_combination he)
      (by rwa [sub_sub_cancel])
    linear_combination -this

/-- Step 4. -/
theorem prime_iff [Nontrivial R] : Prime (X : R[X]) ↔ IsDomain R := by
  have key (a b : R[X]) : X ∣ a * b ↔ a.coeff 0 * b.coeff 0 = 0 := by
    rw [X_dvd_iff, mul_coeff_zero]
  constructor
  · intro h
    have : NoZeroDivisors R := ⟨fun {a b} hab => by
      have := h.dvd_or_dvd ((key (C a) (C b)).2 (by simpa using hab))
      simpa [X_dvd_iff] using this⟩
    exact NoZeroDivisors.to_isDomain R
  · intro h
    refine ⟨X_ne_zero, not_unit, fun a b hab => ?_⟩
    rw [X_dvd_iff, X_dvd_iff]
    exact mul_eq_zero.1 ((key a b).1 hab)

/-- ring.factoring.x-itself.proof: parts (a) and (b), and the examples modulo `6` and modulo `4`.
Mathlib's `Irreducible` and `Prime` are the two notions of the atom; `X` is not `0`. -/
theorem x_itself :
    (∀ (R : Type*) [CommRing R] [Nontrivial R],
      (Irreducible (X : R[X]) ↔ ∀ e : R, e * e = e ↔ e = 0 ∨ e = 1) ∧
      (Prime (X : R[X]) ↔ IsDomain R)) ∧
    ((X : (ZMod 6)[X]) = (3 * X + 4) * (4 * X + 3) ∧
      ¬ IsUnit (3 * X + 4 : (ZMod 6)[X]) ∧ ¬ IsUnit (4 * X + 3 : (ZMod 6)[X])) ∧
    (Irreducible (X : (ZMod 4)[X]) ∧ ¬ Prime (X : (ZMod 4)[X]) ∧
      (X * X : (ZMod 4)[X]) = (X + 2) * (X + 2) ∧ Irreducible (X + 2 : (ZMod 4)[X]) ∧
      ¬ Associated (X + 2 : (ZMod 4)[X]) X) := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have : Nontrivial (ZMod 6) := ⟨0, 1, by decide⟩
  refine ⟨fun R _ _ => ⟨⟨fun h e => ⟨idempotents_of h e, ?_⟩, fun h => ?_⟩, prime_iff⟩, ?_, ?_⟩
  · rintro (rfl | rfl) <;> simp
  · exact irreducible_of fun e he => (h e).1 he
  · -- `e = 4` and `1 - e = 3` modulo `6`
    have h4 : (4 : ZMod 6) * 4 = 4 := by decide
    have h3 : (3 : ZMod 6) * 3 = 3 := by decide
    have e4 : (C (4 : ZMod 6) * X + C (1 - 4)) = 4 * X + 3 := by
      rw [show (1 - 4 : ZMod 6) = 3 by decide]; simp only [map_ofNat]
    have e3 : (C (3 : ZMod 6) * X + C (1 - 3)) = 3 * X + 4 := by
      rw [show (1 - 3 : ZMod 6) = 4 by decide]; simp only [map_ofNat]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · have := split h3
      rwa [e3, show (1 - 3 : ZMod 6) = 4 by decide, map_ofNat, map_ofNat] at this
    · exact absurd (not_unit_factor h3 (e3 ▸ h)) (by decide)
    · exact absurd (not_unit_factor h4 (e4 ▸ h)) (by decide)
  · have hX : Irreducible (X : (ZMod 4)[X]) := irreducible_of (by decide)
    have h2 : (4 : (ZMod 4)[X]) = 0 := by
      rw [← map_ofNat C 4, show (OfNat.ofNat 4 : ZMod 4) = 0 by decide, C_0]
    refine ⟨hX, fun h => ?_, by linear_combination (-X - 1) * h2, ?_, fun h => ?_⟩
    · have := prime_iff.1 h
      exact absurd (mul_eq_zero.1 (show (2 : ZMod 4) * 2 = 0 by decide)) (by decide)
    · -- replacing `X` by `X + 2` is an automorphism
      have := (MulEquiv.irreducible_iff (taylorEquiv (2 : ZMod 4))).2 hX
      simpa [taylorEquiv, taylor_X, map_ofNat] using this
    · have := X_dvd_iff.1 h.symm.dvd
      rw [coeff_add, coeff_X_zero, zero_add, ← map_ofNat C 2, coeff_C_zero] at this
      exact absurd this (by decide)

end Arche.Lessons.Next.N1Factoring.XItself
