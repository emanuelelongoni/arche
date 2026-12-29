import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Largest
noncomputable section
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Finset
open scoped Classical
variable {n : ℕ}

/-- The largest unseen label is the maximum of the still unwritten suffix.
It stays in charge until revealed. -/
def player (r : Arr n) (i : Fin n) :=
  ((Ici i).image r).max' ⟨_,mem_image_of_mem r (mem_Ici.mpr le_rfl)⟩

def wins (m : ℕ) (r : Arr n) :=
  ∀ p, #(univ.filter (fun i => player r i = p)) ≤ m

lemma total (m : ℕ) (P : Plan n) :
    #(univ.filter fun s => wins m (row P s)) =
      #(univ.filter fun r : Arr n => wins m r) := by
  apply card_bij' (fun s _ => row P s) (fun r _ => (Equiv.ofBijective _ (bij P)).symm r)
  · simp
  · intro r hr
    have h := (Equiv.ofBijective _ (bij P)).apply_symm_apply r
    change row P _ = _ at h
    simpa [h] using (show wins m r from (mem_filter.mp hr).2)
  · exact fun s _ => (Equiv.ofBijective _ (bij P)).symm_apply_apply s
  · exact fun r _ => (Equiv.ofBijective _ (bij P)).apply_symm_apply r

theorem certificate (m : ℕ) (P Q : Plan n) :
    #(univ.filter fun s => wins m (row P s)) =
      #(univ.filter fun s => wins m (row Q s)) ∧
    Function.Bijective (row P) ∧
    ∀ (r : Arr n) i, (∃ j ≥ i, r j = player r i) ∧ ∀ j ≥ i, r j ≤ player r i := by
  refine ⟨(total m P).trans (total m Q).symm, bij P, fun r i => ⟨?_,?_⟩⟩
  · unfold player
    simpa using max'_mem ((Ici i).image r) ⟨r i,mem_image_of_mem r (mem_Ici.mpr le_rfl)⟩
  · exact fun j hj => le_max' _ _ (mem_image_of_mem _ (mem_Ici.mpr hj))

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Largest
