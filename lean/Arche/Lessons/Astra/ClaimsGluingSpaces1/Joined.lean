import Arche.Lessons.Astra.ClaimsGluingSpaces1.Joints

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Joined
open Rods Sheets Joints Set Topology

/-- Each tube meets both sheets. Adjoin the four connected pieces in an
alternating order so each new piece meets the preceding union. -/
lemma connected (hc : ConnectedSpace Base) : ConnectedSpace Shape := by
  have : ConnectedSpace Tube.Ival :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  have sh (b : Bool) : IsConnected (range (sheet b)) :=
    isConnected_range (emb b).continuous
  have cy (a : Bool) : IsConnected (range (cylinder a)) :=
    isConnected_range (cyl_emb a).continuous
  have h1 : IsConnected (range (sheet false) ∪ range (cylinder false)) := by
    obtain ⟨p,q,e⟩ := meets false false
    exact (sh false).union ⟨_,⟨p,rfl⟩,⟨q,e.symm⟩⟩ (cy false)
  have h2 : IsConnected (range (sheet false) ∪ range (cylinder false) ∪ range (sheet true)) := by
    obtain ⟨p,q,e⟩ := meets false true
    exact h1.union ⟨_,Or.inr ⟨q,e.symm⟩,⟨p,rfl⟩⟩ (sh true)
  have all : range (sheet false) ∪ range (cylinder false) ∪
      range (sheet true) ∪ range (cylinder true) = univ := by
    apply eq_univ_of_forall
    intro s
    obtain (⟨b,p,rfl⟩ | ⟨a,q,rfl⟩) := cover s
    · cases b <;> simp
    · cases a <;> simp
  rw [connectedSpace_iff_univ, ← all]
  obtain ⟨p,q,e⟩ := meets true true
  exact h2.union ⟨_,Or.inr ⟨p,rfl⟩,⟨q,e.symm⟩⟩ (cy true)

end Arche.Lessons.Astra.ClaimsGluingSpaces1.Joined
