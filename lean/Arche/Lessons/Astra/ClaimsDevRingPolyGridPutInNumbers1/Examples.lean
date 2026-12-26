import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Examples

open MvPolynomial

theorem m3 :
    ((Finset.range 6 ×ˢ Finset.range 6).filter fun z =>
      ((z.1 : ℤ) - z.2) * ((z.1 : ℤ) + z.2 - 5) = 0).card = 12 := by
  decide +kernel

theorem m4 :
    ((X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      {x : Fin 2 → ℚ | eval x (X 0 * X 1) = 0}.Infinite) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime],
      ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 ∧
      ∀ a : ZMod p, Polynomial.eval a (Polynomial.X ^ p - Polynomial.X) = 0) := by
  refine ⟨⟨mul_ne_zero (X_ne_zero _) (X_ne_zero _), ?_⟩, ?_⟩
  · let g : ℚ → Fin 2 → ℚ := fun t => ![t, 0]
    have hi : Function.Injective g := fun a b h => congrFun h 0
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨a, rfl⟩
    simp [g]
  · intro p hp
    constructor
    · apply sub_ne_zero.mpr
      intro h
      have he := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at he
      exact hp.out.ne_one he
    · intro a
      simp [ZMod.pow_card]

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Examples
