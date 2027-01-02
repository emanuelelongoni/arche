import Mathlib
import Arche.Lessons.First.W7Embeddings.FourthRoot

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Normality

open IntermediateField Polynomial Arche.Lessons.First Arche.Lessons.First.W7Embeddings

theorem fields (c : ℝ) (hc : 0 < c) (h4 : c ^ 4 = 2)
    (_ho : (↑(Real.sqrt 3) : ℂ) ∉ ℚ⟮(c : ℂ), Complex.I⟯) :
    let L := ℚ⟮(c : ℂ), Complex.I⟯
    let F := L ⊔ ℚ⟮(↑(Real.sqrt 3) : ℂ)⟯
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ FiniteDimensional ℚ F ∧ Normal ℚ F := by
  intro L F
  have : IsSplittingField ℚ L FourthRoot.quartic := FourthRoot.splitting hc h4
  have hL : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L FourthRoot.quartic
  have hG : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field FourthRoot.quartic_irreducible.separable
  let r : ℂ := ↑(Real.sqrt 3)
  have hr : r ^ 2 = ↑(3 : ℕ) := by
    unfold r
    norm_num [← Complex.ofReal_pow, Real.sq_sqrt]
  have h := W7Extensions.FalseFinite.finrank_root Nat.prime_three (by decide : 2 ≠ 0) hr
  have : Algebra.IsQuadraticExtension ℚ ℚ⟮r⟯ := { finrank_eq_two' := h.2 }
  have : FiniteDimensional ℚ ℚ⟮r⟯ := adjoin.finiteDimensional h.1
  exact ⟨hL, hG, finiteDimensional_sup L ℚ⟮r⟯, inferInstanceAs (Normal ℚ ↥(L ⊔ ℚ⟮r⟯))⟩

end Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Normality
