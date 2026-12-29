import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Pairs

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Pin
open Arche.Lessons.Singular Pairs Chains Homotopy Small Excision
open Set Function
open scoped ContinuousMap
noncomputable section

open Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Pairs

def pin (p : Eu 2) : C(↥({p}ᶜ : Set (Eu 2)), M 2) :=
  ⟨fun z => ⟨(p,z.val),Ne.symm (show z.val ≠ p from z.property)⟩,by fun_prop⟩

def back (p : Eu 2) : C(M 2,↥({p}ᶜ : Set (Eu 2))) :=
  ⟨fun z => ⟨p+(z.val.2-z.val.1), by
    change p + (z.val.2-z.val.1) ≠ p
    simpa using sub_ne_zero.mpr z.property.symm⟩,by fun_prop⟩

lemma pin_inj (p : Eu 2) : Injective (mapAbs ℤ (pin p) 1) := by
  have inv : (back p).comp (pin p) = ContinuousMap.id _ := by
    ext z : 1
    apply Subtype.ext
    change p + (z.val-p) = z.val
    abel
  have ret (u : HAbs ℤ ↥({p}ᶜ : Set (Eu 2)) 1) :
      mapAbs ℤ (back p) 1 (mapAbs ℤ (pin p) 1 u) = u := by
    refine (mapRel_comp (R := ℤ) (back p) (pin p) (mapsTo_empty _ ∅)
      (mapsTo_empty _ ∅) 1 u).trans ?_
    change mapAbs ℤ ((back p).comp (pin p)) 1 u = u
    rw [inv]
    exact mapRel_id (A := ∅) 1 u
  exact LeftInverse.injective ret

lemma wind_inj : Injective winding := by
  obtain ⟨e⟩ := (Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Sphere.ordinary 1 le_rfl).2.1
  exact (primitive ((he 2).trans e) winding cl cl_one).1

end
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Pin
