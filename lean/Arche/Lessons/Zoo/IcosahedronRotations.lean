import Mathlib
import Arche.Lessons.Permutations.AlternatingSimple
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronFaithful

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
attribute [local instance] vectorAction
attribute [local instance] cellAction

attribute [local instance] tripleAction

-- image
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Order of the alternating group of degree five. -/
theorem altSize : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  rfl

-- quoted result: grp.zoo.a5-missing-subgroup-orders
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Only the order thirty case is needed. An index two subgroup would be normal. -/
theorem noThirty (H : Subgroup (alternatingGroup (Fin 5))) : Nat.card H ≠ 30 := by
  intro size
  have idx := H.index_mul_card
  rw [altSize,size] at idx
  have : H.Normal := H.normal_of_index_eq_two (by omega)
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    Arche.Lessons.Permutations.AlternatingSimple.simpleFromFive le_rfl
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h|h
  · rw [h,Subgroup.card_bot] at size
    omega
  · rw [h,Subgroup.card_top,altSize] at size
    omega

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Restrict the sign to the image. Its kernel is the intersection with A₅. -/
theorem evenImage (H : Subgroup (Equiv.Perm (Fin 5))) (size : Nat.card H = 60) :
    H = alternatingGroup (Fin 5) := by
  let σ : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
  let I := H ⊓ alternatingGroup (Fin 5)
  have eq : σ.ker.map H.subtype = I := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  have card : Nat.card I = Nat.card σ.ker := by
    rw [← eq,Subgroup.card_map_of_injective H.subtype_injective]
  have small : σ.ker.index ≤ 2 := by
    rw [Subgroup.index_ker]
    exact σ.range.card_le_card_group.trans
      (Nat.card_eq_fintype_card.trans Fintype.card_units_int).le
  have idx := σ.ker.index_mul_card
  rw [size,← card] at idx
  have alternatives : σ.ker.index = 1 ∨ σ.ker.index = 2 := by
    have ne : σ.ker.index ≠ 0 := by intro h; rw [h,zero_mul] at idx; omega
    omega
  have sizes : Nat.card I = 60 ∨ Nat.card I = 30 := by
    rcases alternatives with h|h <;> rw [h] at idx <;> omega
  have sub : I ≤ alternatingGroup (Fin 5) := inf_le_right
  have excluded : Nat.card I ≠ 30 := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe sub).toEquiv]
    exact noThirty _
  have full := sizes.resolve_right excluded
  have same : I = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [size,full])
  exact Subgroup.eq_of_le_of_card_ge (same ▸ sub) (by rw [altSize,size])

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The ten-step proof, including the census, the inscribed cubes and the
explicit stabiliser of the first triple. -/
theorem actOnFiveInscribedCubes :
    icoAction ∧ Nat.card G = 60 ∧ census ∧ triples.ncard = 5 ∧ cubes ∧
    (cells 2).ncard = 30 ∧ (cells 3).ncard = 20 ∧ axes.ncard = 15 ∧
    Set.range product = (stabilizer G T : Set G) ∧ Subgroup.closure ({C,A} : Set G) = stabilizer G T := by
  -- group-and-orbit: groupAndOrbit
  -- stabiliser: neighbours, determined, stabiliser
  -- order: groupOrder combines the preceding two steps.
  have order := groupOrder
  -- faces-and-edges: incidence, corner and facesAndEdges
  have counts := cellCounts
  -- census: axisCounts, exhaust and C1–C3
  have orders := countRotations
  -- triples: partners, uniqueTriple and the partition count
  have five := fiveTriples
  -- cubes: diagonal sign changes and transitivity
  have corners := inscribed
  -- action-on-triples: recording, turnOrbit, twelve, products and generated
  obtain ⟨ρ,hρ⟩ := recording
  -- faithful: kernel size versus normality
  have inj := faithful ρ hρ
  -- image: exclude the index two sign kernel
  let f := MonoidHom.ofInjective inj
  have size : Nat.card ρ.range = 60 := (Nat.card_congr f.toEquiv).symm.trans order
  have alt := evenImage ρ.range size
  exact ⟨⟨f.trans (MulEquiv.subgroupCongr alt),numbering,hρ⟩,order,orders,five,corners,
    counts.1,counts.2,axisCounts.2.2,products,generated⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The action conclusion of grp.zoo.a5-icosahedron. -/
theorem icoAction_proved : icoAction := actOnFiveInscribedCubes.1

end
end Arche.Lessons.Zoo.IcosahedronRotations

