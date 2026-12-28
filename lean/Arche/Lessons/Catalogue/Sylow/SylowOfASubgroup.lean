import Arche.Lessons.Catalogue.Sylow.MaximalPSubgroups
import Arche.Lessons.Catalogue.Sylow.ContainmentAndOrbits
import Mathlib.Tactic

/-! # The Sylow subgroups of an arbitrary subgroup

A Sylow subgroup is a maximal `p`-subgroup, `MaximalPSubgroups.IsSylow`. A subgroup `Q` of `H` is
seen in `G` as `Q.map H.subtype`. -/

namespace Arche.Lessons.Catalogue.Sylow.SylowOfASubgroup

open Subgroup MaximalPSubgroups

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- A Sylow subgroup of `H` is the intersection of `H` with any Sylow subgroup of `G` above it. -/
lemma eq_trace (hp : p.Prime) {H : Subgroup G} {Q : Subgroup H} (hQ : IsSylow p Q)
    {P : Subgroup G} (hP : IsSylow p P) (le : Q.map H.subtype ≤ P) : P.subgroupOf H = Q := by
  have := Fact.mk hp
  refine hQ.2 _ ?_ (map_le_iff_le_comap.mp le)
  exact IsPGroup.iff_card.mp ((IsPGroup.iff_card.mpr hP.1).comap_subtype (K := H))

lemma above (hp : p.Prime) {H : Subgroup G} {Q : Subgroup H} (hQ : IsSylow p Q) :
    ∃ P : Subgroup G, IsSylow p P ∧ Q.map H.subtype ≤ P := by
  have := Fact.mk hp
  exact exists_above _ (IsPGroup.iff_card.mp ((IsPGroup.iff_card.mpr hQ.1).map H.subtype))

/-- Sylow subgroups of a subgroup `H` of a finite group `G`: (a) each lies in a Sylow subgroup of
`G`, and is the intersection of `H` with any such; (b) for every Sylow subgroup `P` of `G` some
`H ∩ gPg⁻¹` is a Sylow subgroup of `H`; (c) `H` has at most as many as `G`.
Atom: `grp.sylow.sylow-of-subgroup.proof-containment-and-maximality`. -/
theorem certificate (hp : p.Prime) (H : Subgroup G) :
    (∀ Q : Subgroup H, IsSylow p Q →
      (∃ P : Subgroup G, IsSylow p P ∧ Q.map H.subtype ≤ P) ∧
      ∀ P : Subgroup G, IsSylow p P → Q.map H.subtype ≤ P → Q.map H.subtype = H ⊓ P) ∧
    (∀ P : Subgroup G, IsSylow p P →
      ∃ g : G, IsSylow p ((H ⊓ P.map (MulAut.conj g).toMonoidHom).subgroupOf H)) ∧
    Nat.card {Q : Subgroup H // IsSylow p Q} ≤ Nat.card {P : Subgroup G // IsSylow p P} := by
  have := Fact.mk hp
  refine ⟨fun Q hQ => ⟨above hp hQ, fun P hP le => ?_⟩, fun P hP => ?_, ?_⟩
  · rw [← eq_trace hp hQ hP le, subgroupOf_map_subtype, inf_comm]
  · obtain ⟨Q, hQ, -⟩ := exists_above (p := p) (⊥ : Subgroup H) ⟨0, by simp⟩
    obtain ⟨S, rfl⟩ := (isSylow_iff P).mp hP
    obtain ⟨g, hg⟩ := ContainmentAndOrbits.containment hp S (Q.map H.subtype)
      ((IsPGroup.iff_card.mpr hQ.1).map H.subtype)
    refine ⟨g, ?_⟩
    rw [inf_subgroupOf_left, eq_trace hp hQ (image (MulAut.conj g) hP) hg]
    exact hQ
  · choose f hf le using fun Q : {Q : Subgroup H // IsSylow p Q} => above hp Q.2
    refine Nat.card_le_card_of_injective
      (fun Q => (⟨f Q, hf Q⟩ : {P : Subgroup G // IsSylow p P})) fun Q R h => Subtype.ext ?_
    have e : f Q = f R := congrArg Subtype.val h
    rw [← eq_trace hp Q.2 (hf Q) (le Q), ← eq_trace hp R.2 (hf R) (le R), e]

end Arche.Lessons.Catalogue.Sylow.SylowOfASubgroup
