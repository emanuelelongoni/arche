import Arche.Lessons.Astra.ClaimsGluingSpaces1.Rods
namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Sheets
noncomputable section
open Set Topology Rods

/-- Unit vectors BC, EA, DC and ED. Their closure condition is BC+EA+1=DC+ED. -/
abbrev Shape := {p : T × T // gap p.1 = Fork.total p.2}
lemma positive (p : Base) : 0 < ‖gap p.val‖ := lt_of_lt_of_le (by norm_num) p.property.1

def sheet (b : Bool) (p : Base) : Shape :=
  ⟨(p.val,Fork.pt (gap p.val) b), (Fork.total_pt _ _ (positive p) p.property.2).symm⟩

lemma emb (b : Bool) : IsClosedEmbedding (sheet b) := by
  have c : Continuous (sheet b) := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.prodMk ((Fork.cont b).comp_continuous
      (gap_cont.comp continuous_subtypeVal) (fun p => ⟨positive p,p.property.2⟩))
  exact c.isClosedEmbedding (fun _ _ e => Subtype.ext (congrArg (fun t : Shape => t.val.1) e))

lemma seam (b d : Bool) (p q : Base) :
    sheet b p = sheet d q ↔ p = q ∧ (b = d ∨ ‖gap p.val‖ = 2) := by
  constructor
  · intro e
    have t : p = q := Subtype.ext (congrArg (fun t : Shape => t.val.1) e)
    subst q
    exact ⟨rfl,(Fork.same _ (positive p) p.property.2 b d).mp
      (congrArg (fun t : Shape => t.val.2) e)⟩
  · rintro ⟨rfl,h⟩
    exact Subtype.ext (Prod.ext rfl ((Fork.same _ (positive p) p.property.2 b d).mpr h))
end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Sheets
