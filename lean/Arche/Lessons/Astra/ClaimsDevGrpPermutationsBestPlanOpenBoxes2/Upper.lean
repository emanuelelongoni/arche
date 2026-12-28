import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Choose
import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Encode
import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Upper
noncomputable section
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Finset
open scoped Classical
variable {n : ℕ}
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Choose
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Encode
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts

def wins (m : ℕ) (P : Fin n → Plan n) (s : Arr n) := ∀ p, Finds (P p) m p s

/-- Fresh looks charged to p are distinct and all occur within the successful
private search of p. Earlier players may already have paid for some looks. -/
theorem transfer (m : ℕ) (P : Fin n → Plan n) (s : Arr n) (w : wins m P s) :
    Good m (reveal P s) := by
  intro p
  let r := reveal P s
  let v := row (P p) s
  obtain ⟨k,hk,he⟩ := w p
  rw [← card_range m]
  apply card_le_card_of_injOn (fun i : Fin n => (v.symm (r i)).val)
  · intro i hi
    have a : current r i = p := (mem_filter.mp hi).2
    obtain ⟨j,hj,e⟩ := current_mem r i
    have mem : p ∈ (Ici i).image r :=
      mem_image.mpr ⟨j,mem_Ici.mpr hj,e.trans a⟩
    obtain ⟨q,hq,hmin,h⟩ := picked P s i
    obtain ⟨l,hl,eq⟩ := mem_image.mp hq
    have qp : q = p := le_antisymm (hmin _ mem)
      (a.symm.le.trans ((current_le r i l (mem_Ici.mp hl)).trans_eq eq))
    rw [qp] at h
    have b : v.symm (r i) ≤ v.symm p := h _ mem
    have d : v.symm p = k := v.symm_apply_eq.mpr he.symm
    rw [d] at b
    exact mem_range.mpr (lt_of_le_of_lt (Fin.le_def.mp b) hk)
  · intro i _ j _ h
    exact r.injective (v.symm.injective (Fin.ext h))

theorem upper (m : ℕ) (P : Fin n → Plan n) :
    #(univ.filter (wins m P)) ≤ count n m := by
  apply card_le_card_of_injOn (fun s => encode (reveal P s))
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, bound (transfer m P s (mem_filter.mp hs).2)⟩
  · exact (inj.comp (inject P)).injOn

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Upper
