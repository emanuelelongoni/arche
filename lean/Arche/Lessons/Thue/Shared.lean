/-
Shared definitions of the family nt.thue (Thue's theorem on approximation).

The main theorems of `ThueTheorem.lean` (atom nt.thue.thue) have this form:

  theorem Arche.Lessons.Thue.ThueTheorem.finitely_many
      {α : ℝ} (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
      {ε : ℝ} (hε : 0 < ε) :
      {r : ℚ | |α - r| < 1 / (r.den : ℝ) ^ (((minpoly ℚ α).natDegree : ℝ) / 2 + 1 + ε)}.Finite

  theorem Arche.Lessons.Thue.ThueTheorem.lower_bound
      {α : ℝ} (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
      {κ : ℝ} (hκ : ((minpoly ℚ α).natDegree : ℝ) / 2 + 1 < κ) :
      ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c / (q : ℝ) ^ κ ≤ |α - p / q|
-/
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace Arche.Lessons.Thue

open Polynomial

/-- The value `P_j(x, y)` for `P(X, Y) = A(X) + Y B(X)`, where
`P_j = (1/j!) ∂^j P / ∂X^j`. The coefficients lie in `R`, the point in an `R`-algebra `S`. -/
noncomputable def value {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A B : R[X]) (j : ℕ) (x y : S) : S :=
  aeval x (hasseDeriv j A) + y * aeval x (hasseDeriv j B)

/-- `j!` times `value` is the value of the `j`-th derivative in `X` of `A + Y B`. -/
theorem factorial_mul_value {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A B : R[X]) (j : ℕ) (x y : S) :
    (j.factorial : S) * value A B j x y =
      aeval x (derivative^[j] A) + y * aeval x (derivative^[j] B) := by
  have h (p : R[X]) : derivative^[j] p = j.factorial • hasseDeriv j p := by
    rw [← factorial_smul_hasseDeriv]; rfl
  rw [h, h, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, value]
  ring

/-- `α` is a real zero of the irreducible polynomial `f` of degree at least two with integer
coefficients and the leading coefficient one. -/
structure IntegralPoint (α : ℝ) (f : ℤ[X]) : Prop where
  monic : f.Monic
  irreducible : Irreducible f
  two_le : 2 ≤ f.natDegree
  root : aeval α f = 0

/-- The largest integer `m` with `m ≤ (1 + δ) d k / 2`. -/
noncomputable def degreeBound (δ : ℝ) (d k : ℕ) : ℕ := ⌊(1 + δ) * d * k / 2⌋₊

/-- The exact statement of the atom nt.thue.auxiliary. The polynomial is `A + Y B`. It is proved
in `Auxiliary.lean`. -/
def AuxiliaryStatement : Prop :=
  ∀ (α : ℝ) (f : ℤ[X]), IntegralPoint α f → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ A B : ℤ[X],
      (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ n, |(A.coeff n : ℝ)| ≤ C ^ k) ∧ (∀ n, |(B.coeff n : ℝ)| ≤ C ^ k) ∧
      A.natDegree ≤ degreeBound δ f.natDegree k ∧ B.natDegree ≤ degreeBound δ f.natDegree k ∧
      ∀ j < k, value A B j α α = 0

/-- The polynomial `f` stays irreducible over the rational numbers. -/
theorem IntegralPoint.irreducible_map {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f) :
    Irreducible (f.map (Int.castRingHom ℚ)) :=
  (h.monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 h.irreducible

end Arche.Lessons.Thue
