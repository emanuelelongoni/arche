import Arche.Lessons.FredholmOperators.Perturbation

noncomputable section
open Submodule Module
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators.Alternative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem one_sub_eq (K : H →L[ℂ] H) : 1 - K = 1 + -K := sub_eq_add_neg 1 K

/-- `1 - K` is a Fredholm operator with the index of the identity. -/
theorem index_zero {K : H →L[ℂ] H} (hK : Compact K) : Fredholm (1 - K) ∧ index (1 - K) = 0 := by
  have h := Perturbation.compact (fredholm_of_isUnit (isUnit_one (M := H →L[ℂ] H))).1
    (show Compact (-K) from hK.neg)
  rwa [← one_sub_eq, Perturbation.index_one] at h

private theorem adj (K : H →L[ℂ] H) : (1 - K)† = 1 - K† := by
  simp only [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one]

/-- Step 1. The index 0 is the difference of the dimensions of the two kernels. -/
theorem dimensions {K : H →L[ℂ] H} (hK : Compact K) :
    FiniteDimensional ℂ (1 - K).ker ∧ FiniteDimensional ℂ (1 - K†).ker ∧
      finrank ℂ (1 - K).ker = finrank ℂ (1 - K†).ker := by
  obtain ⟨f, i⟩ := index_zero hK
  have c := Index.codim_eq f
  have g := (Index.adjoint_fredholm f).ker
  rw [adj] at c g
  unfold index at i
  rw [c] at i
  exact ⟨f.ker, g, by omega⟩

/-- Step 2. The image is closed, so it is the perpendicular complement of its perpendicular
complement, and the latter is the kernel of `1 - K*`. -/
theorem solvable {K : H →L[ℂ] H} (hK : Compact K) (y : H) :
    (∃ x, x - K x = y) ↔ ∀ z : H, z - (K†) z = 0 → ⟪y, z⟫_ℂ = 0 := by
  have closed : IsClosed ((1 - K).range : Set H) := (Atkinson.inverse (index_zero hK).1).1
  have : CompleteSpace (1 - K).range := closed.completeSpace_coe
  have perp (z : H) : z ∈ (1 - K).rangeᗮ ↔ z - (K†) z = 0 := by
    rw [mem_orthogonal_range, adj]
    rfl
  have double : y ∈ (1 - K).range ↔ y ∈ (1 - K).rangeᗮᗮ := by
    rw [orthogonal_orthogonal]
  change y ∈ (1 - K).range ↔ _
  rw [double, mem_orthogonal']
  exact forall_congr' fun z => by rw [perp]

/-- ana.fredholm.alternative.proof, parts (a) and (b). -/
theorem alternative (K : H →L[ℂ] H) (hK : Compact K) :
    (FiniteDimensional ℂ (1 - K).ker ∧ FiniteDimensional ℂ (1 - K†).ker ∧
      finrank ℂ (1 - K).ker = finrank ℂ (1 - K†).ker) ∧
    ∀ y : H, (∃ x, x - K x = y) ↔ ∀ z : H, z - (K†) z = 0 → ⟪y, z⟫_ℂ = 0 :=
  ⟨dimensions hK, solvable hK⟩

end Arche.Lessons.FredholmOperators.Alternative
