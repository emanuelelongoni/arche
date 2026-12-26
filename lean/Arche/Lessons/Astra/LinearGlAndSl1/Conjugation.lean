import Arche.Lessons.Astra.LinearGlAndSl1.Shared
import Arche.Lessons.Astra.LinearGlAndSl1.Split
import Arche.Lessons.Astra.LinearGlAndSl1.Two
namespace Arche.Lessons.Astra.LinearGlAndSl1.Conjugation
open Shared Matrix

theorem diagonal (n : ℕ) (F : Type*) [Field F] :
    type_of% (Split.certificate (B n F) (fun _ => Iff.rfl)) :=
  Split.certificate (B n F) (fun _ => Iff.rfl)

theorem certificate (n : ℕ) (F : Type*) [Field F] :
    ((U n F).subgroupOf (B n F)).Normal ∧ Two.Statement F ∧ U 2 F = Two.U F := by
  refine ⟨⟨?_⟩, Two.certificate F, ?_⟩
  · intro u hu g
    change Uni (g.val * u.val * g.val⁻¹).val
    apply (uni _).mpr
    intro k v hv
    have hg : Upper g.val.val := g.property
    have w := (upper _).mp (Shared.inv g.val hg) _ v hv
    have diff := (uni u.val.val).mp hu k _ w
    have out := (upper _).mp hg k _ diff
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec] at out
    exact out
  · ext g
    rw [(Two.certificate F).2.1]
    change Uni g.val ↔ _
    constructor
    · exact fun h => ⟨h.2 _,h.1 1 0 (by decide),h.2 _⟩
    · rintro ⟨a,b,c⟩
      constructor
      · intro i j h
        fin_cases i <;> fin_cases j <;> first | exact b | exact False.elim (by revert h; decide)
      · intro i
        fin_cases i
        · exact a
        · exact c

end Arche.Lessons.Astra.LinearGlAndSl1.Conjugation
