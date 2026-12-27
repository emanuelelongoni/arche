import Mathlib
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Basis
open Module
open scoped RealInnerProductSpace

theorem both {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : Module.End ℝ V) :
    (∃ (B : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (r : Fin (finrank ℝ V) → ℝ),
      ∀ i, T (B i) = r i • B i) ↔ ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫ := by
  constructor
  · rintro ⟨B,r,h⟩ v w
    rw [← B.sum_repr v, ← B.sum_repr w]
    simp only [map_sum, map_smul, h, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i = j
    · subst j; ring
    · simp [B.inner_eq_zero (Ne.symm e)]
  · intro h
    have hs : T.IsSymmetric := h
    exact ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, hs.apply_eigenvectorBasis rfl⟩

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Basis
