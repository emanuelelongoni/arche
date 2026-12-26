import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Larger
open Polynomial
open scoped Classical

noncomputable def monicGcd {K : Type*} [Field K] (f g : K[X]) :=
  normalize (EuclideanDomain.gcd f g)

theorem in_a_larger_field :
    (∀ {K L : Type*} [Field K] [Field L] (i : K →+* L) (f g : K[X]), ¬ (f = 0 ∧ g = 0) →
      (IsCoprime f g → IsCoprime (f.map i) (g.map i)) ∧
      (monicGcd (f.map i) (g.map i)).Monic ∧
      monicGcd (f.map i) (g.map i) = (monicGcd f g).map i ∧
      ∀ n, (monicGcd (f.map i) (g.map i)).coeff n = i ((monicGcd f g).coeff n)) ∧
    (let f : ℚ[X] := X ^ 2 + 1
     let g := f * X
     let i := algebraMap ℚ ℂ
     Irreducible f ∧ ¬ Irreducible (f.map i) ∧
     (¬ ∃ x : ℚ, f.IsRoot x ∧ g.IsRoot x) ∧
     (f.map i).IsRoot Complex.I ∧ (g.map i).IsRoot Complex.I) := by
  constructor
  · intro K L _ _ i f g h
    have m : (monicGcd f g).Monic := monic_normalize (mt EuclideanDomain.gcd_eq_zero_iff.mp h)
    have eq : monicGcd (f.map i) (g.map i) = (monicGcd f g).map i := by
      unfold monicGcd
      rw [gcd_map, map_normalize]
    exact ⟨(isCoprime_map i).mpr, eq.symm ▸ m.map i, eq, fun n => by rw [eq, coeff_map]⟩
  · intro f g i
    have no (x : ℚ) : x ^ 2 ≠ -1 := by nlinarith [sq_nonneg x]
    have irr : Irreducible f := by
      simpa [f] using (irreducible_X_pow_sub_C_of_prime Nat.prime_two no)
    have red : ¬ Irreducible (f.map i) := by
      rw [show f.map i = X ^ 2 - C (-1 : ℂ) by simp [f]]
      intro h
      exact (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mp h Complex.I Complex.I_sq
    refine ⟨irr, red, ?_, ?_, ?_⟩
    · rintro ⟨x, hx, _⟩
      simp [IsRoot, f] at hx
      exact no x (by linarith)
    · simp [IsRoot, f, Complex.I_sq]
    · simp [IsRoot, g, f, Complex.I_sq]

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Larger
