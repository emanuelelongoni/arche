import Arche.Developments.AllLampsOn.Claim3
import Mathlib
namespace Arche.Lessons.Astra.ClaimsRank1.Lamps
noncomputable section

open Matrix Module
variable {I : Type*} [Fintype I] (A : Matrix I I (ZMod 2)) (hs : A.IsSymm)
include hs

lemma swap (y : I → ZMod 2) : y ᵥ* A = A *ᵥ y := by
  simpa [hs.eq] using Matrix.vecMul_transpose A y

theorem reached (b : I → ZMod 2) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y, A *ᵥ y = 0 → ∑ i, y i * b i = 0 := by
  classical
  let L := A.mulVecLin
  let e := dotProductEquiv (ZMod 2) I
  let T := (LinearMap.ker L).dualAnnihilator.comap e.toLinearMap
  have mem (v : I → ZMod 2) : v ∈ T ↔ ∀ y, A *ᵥ y = 0 → ∑ i, y i * v i = 0 := by
    rw [Submodule.mem_comap,Submodule.mem_dualAnnihilator]
    change (∀ y, A *ᵥ y = 0 → v ⬝ᵥ y = 0) ↔ _
    simp_rw [dotProduct_comm v]
    rfl
  have le : LinearMap.range L ≤ T := by
    rintro _ ⟨x,rfl⟩
    rw [mem]
    intro y hy
    change y ⬝ᵥ (A *ᵥ x) = 0
    rw [dotProduct_mulVec,swap A hs,hy,zero_dotProduct]
  have eq : LinearMap.range L = T := by
    apply Submodule.eq_of_le_of_finrank_le le
    have h := L.finrank_range_add_finrank_ker
    have d := (LinearMap.ker L).finrank_add_finrank_dualAnnihilator_eq
    unfold T
    rw [Submodule.finrank_comap_eq_of_injective_of_le_range e.injective (by simp)]
    omega
  change b ∈ LinearMap.range L ↔ _
  rw [eq,mem]

theorem allLamps (hd : ∀ i, A i i = 1) : ∃ x, A *ᵥ x = fun _ => 1 := by
  apply (reached A hs _).mpr
  intro y hy
  exact Arche.Developments.AllLampsOn.Claim3.no_obstruction A
    (fun i j => hs.apply j i) hd y ((swap A hs y).trans hy)
#check Submodule.finrank_comap
#check Submodule.finrank_comap_eq_of_injective_of_le_range
#check Submodule.finrank_add_finrank_dualAnnihilator_eq

end
end Arche.Lessons.Astra.ClaimsRank1.Lamps
