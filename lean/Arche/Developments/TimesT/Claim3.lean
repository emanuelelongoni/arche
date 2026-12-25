import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.TimesT.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.annihilate.module.times-t`, stated in the problem "One
proof, read twice". Coprime means here: only units divide both. That `a` and `b` are not 0 is not
needed.
-/

/-- The one proof, over every principal ideal domain. -/
theorem smul_add_eq_zero_iff {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] {x y : M} {a b : R} (hab : IsRelPrime a b)
    (hx : ∀ r : R, r • x = 0 ↔ a ∣ r) (hy : ∀ r : R, r • y = 0 ↔ b ∣ r) (r : R) :
    r • (x + y) = 0 ↔ a * b ∣ r := by
  have hc : IsCoprime a b := hab.isCoprime
  constructor
  · intro h
    rw [smul_add] at h
    have hby : b • y = 0 := (hy b).2 dvd_rfl
    have hax : a • x = 0 := (hx a).2 dvd_rfl
    have h1 : (b * r) • x = 0 := by
      have := congrArg (b • ·) h
      simpa [smul_add, smul_smul, mul_comm b r, mul_smul r b y, hby] using this
    have h2 : (a * r) • y = 0 := by
      have := congrArg (a • ·) h
      simpa [smul_add, smul_smul, mul_comm a r, mul_smul r a x, hax] using this
    exact hc.mul_dvd (hc.dvd_of_dvd_mul_left ((hx _).1 h1))
      (hc.symm.dvd_of_dvd_mul_left ((hy _).1 h2))
  · intro h
    rw [smul_add, (hx r).2 ((dvd_mul_right a b).trans h), (hy r).2 ((dvd_mul_left b a).trans h),
      add_zero]

/-- The claim `m3`, over the integers and over the polynomials with coefficients in a field. -/
theorem certificate :
    (∀ {M : Type*} [AddCommGroup M] (x y : M) (a b : ℤ), IsRelPrime a b →
      (∀ r : ℤ, r • x = 0 ↔ a ∣ r) → (∀ r : ℤ, r • y = 0 ↔ b ∣ r) →
      ∀ r : ℤ, r • (x + y) = 0 ↔ a * b ∣ r) ∧
    (∀ {K M : Type*} [Field K] [AddCommGroup M] [Module K[X] M] (x y : M) (a b : K[X]),
      IsRelPrime a b →
      (∀ r : K[X], r • x = 0 ↔ a ∣ r) → (∀ r : K[X], r • y = 0 ↔ b ∣ r) →
      ∀ r : K[X], r • (x + y) = 0 ↔ a * b ∣ r) :=
  ⟨fun _ _ _ _ hab hx hy => smul_add_eq_zero_iff hab hx hy,
    fun _ _ _ _ hab hx hy => smul_add_eq_zero_iff hab hx hy⟩

end Arche.Developments.TimesT.Claim3
