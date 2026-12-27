import Arche.Lessons.Linear.SymmetryGroupsOfSolids
namespace Arche.Lessons.Astra.ChemShapes1.Shared
local notation "I" => Fin 3
open Matrix Arche.Lessons.Linear.SymmetryGroupsOfSolids

/-- Reflection in a plane with normal n, translated through p.
It acts identically on every site, so fixes every pairing. -/
def Flat : Prop := ∀ {X : Type*} (sites : X → I → ℝ) (n p : I → ℝ),
    n ≠ 0 → (∀ i, n ⬝ᵥ (sites i - p) = 0) →
    ∃ M : Matrix I I ℝ, M ∈ orthogonalGroup I ℝ ∧ M.det = -1 ∧
      (∀ i, M *ᵥ (sites i - p) + p = sites i) ∧
      ∀ m : X → X, ∀ i, M *ᵥ (sites (m i) - p) + p = sites (m i)

theorem flat : Flat := by
  intro X sites n p hn hp
  have pos : 0 < n ⬝ᵥ n := by
    simpa using dotProduct_star_self_pos_iff.mpr hn
  let c := Real.sqrt (8 / (n ⬝ᵥ n))
  have unit : (c • n) ⬝ᵥ (c • n) = 8 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      ← sq,Real.sq_sqrt (by positivity), div_mul_cancel₀ _ pos.ne']
  obtain ⟨a,b,h⟩ := reflection _ unit
  have fix (i : X) : mirror (c • n) *ᵥ (sites i - p) + p = sites i := by
    rw [h,smul_dotProduct,hp]
    simp
  exact ⟨_,a,b,fix,fun m i => fix _⟩
end Arche.Lessons.Astra.ChemShapes1.Shared
