import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Gates

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Connected

open Shared Set
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

abbrev Pieces (p q : X) := ConnectedComponents {x : X // x ≠ p ∧ x ≠ q}

theorem circle_pieces (A : Atlas X circle) (p q : X) :
    Finite (Pieces p q) ∧ Nat.card (Pieces p q) ≤ 2 := by
  obtain ⟨fin, h⟩ := Gates.circle_pieces A p q
  have surj : Function.Surjective (ZerothHomotopy.toConnectedComponents :
      Gates.Pieces p q → Pieces p q) := ZerothHomotopy.toConnectedComponents_surjective
  exact ⟨Finite.of_surjective _ surj,(Nat.card_le_card_of_surjective _ surj).trans h⟩

open Gates (cut cut_path cut_iff T)

variable [T2Space X] (A : Atlas X theta)

def branch (i : Edge theta) : Set (cut A) := Subtype.val ⁻¹' range (A.arc i)

omit [T2Space X] in
lemma branches_disjoint {i j : Edge theta} {x : cut A}
    (hi : x ∈ branch A i) (hj : x ∈ branch A j) : i = j := by
  obtain ⟨s,hs⟩ := hi
  obtain ⟨t,ht⟩ := hj
  have h := (cut_iff A i s).mp (hs.symm ▸ x.property)
  exact (Gates.interior A h.1 h.2 (hs.trans ht.symm)).1

lemma clopen (i : Edge theta) : IsClopen (branch A i) := by
  have closed (j : Edge theta) : IsClosed (branch A j) :=
    (isCompact_range (A.cont j)).isClosed.preimage continuous_subtypeVal
  refine ⟨closed i, isClosed_compl_iff.mp ?_⟩
  have eq : (branch A i)ᶜ = ⋃ j : {j : Edge theta // j ≠ i}, branch A j.val := by
    ext x
    constructor
    · intro h
      obtain ⟨j,t,hj⟩ := A.onto x
      have mem : x ∈ branch A j := ⟨t,hj⟩
      exact mem_iUnion.mpr ⟨⟨j,fun e => h (e ▸ mem)⟩,mem⟩
    · intro h hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact j.property (branches_disjoint A hj hi)
  rw [eq]
  exact isClosed_iUnion_of_finite fun j => closed j.val

theorem theta_pieces : Nat.card (Pieces (A.arc T 0) (A.arc T 1)) = 3 := by
  have bij : Function.Bijective (ZerothHomotopy.toConnectedComponents :
      ZerothHomotopy (cut A) → ConnectedComponents (cut A)) := by
    refine ⟨?_,ZerothHomotopy.toConnectedComponents_surjective⟩
    intro u v
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective v
    intro h
    have hx : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp h
    obtain ⟨i,t,ht⟩ := A.onto y
    obtain ⟨s,hs⟩ := (clopen A i).connectedComponent_subset
      (show y ∈ branch A i from ⟨t,ht⟩) hx
    have hxy : JoinedIn (cut A) x.val y.val := by
      rw [← hs,← ht]
      exact cut_path A i (hs.symm ▸ x.property) (ht.symm ▸ y.property)
    exact ZerothHomotopy.sound hxy.joined_subtype.somePath
  exact (Nat.card_congr (Equiv.ofBijective _ bij).symm).trans (Gates.theta_pieces A)

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Connected
