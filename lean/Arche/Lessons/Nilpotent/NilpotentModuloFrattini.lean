import Arche.Lessons.Nilpotent.SevenCharacterisations
import Mathlib.GroupTheory.Frattini
import Mathlib.Tactic

/-! Nilpotency of a normal subgroup above the Frattini subgroup is decided modulo the Frattini
subgroup, for finite groups. -/

namespace Arche.Lessons.Nilpotent.NilpotentModuloFrattini

open Subgroup SevenCharacterisations

/-- `N/Φ(G)` is the image of `N` in `G/Φ(G)`. -/
theorem nilpotent_of_image {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hF : frattini G ≤ N)
    (hN : Group.IsNilpotent (N.map (QuotientGroup.mk' (frattini G)))) : Group.IsNilpotent N := by
  obtain ⟨k, p, hp⟩ := exists_listsPrimes N
  -- it is enough that the Sylow subgroups of `N` are normal
  refine ((cycleThroughSylowNormalisers N p hp).1.out 5 1).1 ?_
  intro q hq P
  have : Fact q.Prime := ⟨hq⟩
  let π := QuotientGroup.mk' (frattini G)
  let P' : Subgroup G := (P : Subgroup N).map N.subtype
  have hP' : P' ≤ N := map_subtype_le _
  let K : Subgroup G := P' ⊔ frattini G
  have hKN : K ≤ N := sup_le hP' hF
  -- `PF` is normal in `G`
  have hK : K.Normal := by
    have onto : Function.Surjective (π.subgroupMap N) := π.subgroupMap_surjective N
    let R : Sylow q (N.map π) := P.mapSurjective onto
    have : (R : Subgroup (N.map π)).Characteristic := R.characteristic_of_normal inferInstance
    have : (N.map π).Normal := Normal.map ‹_› π (QuotientGroup.mk'_surjective _)
    have hR : ((R : Subgroup (N.map π)).map (N.map π).subtype).Normal := inferInstance
    have e : (R : Subgroup (N.map π)).map (N.map π).subtype = P'.map π := by
      change ((P : Subgroup N).map (π.subgroupMap N)).map _ = ((P : Subgroup N).map _).map π
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    have e' : K = (P'.map π).comap π := by
      rw [comap_map_eq, QuotientGroup.ker_mk']
    rw [e', ← e]
    exact hR.comap π
  -- `P` is Sylow in `PF`
  have hPK : P' ≤ K := le_sup_left
  have index : ¬ q ∣ (P'.subgroupOf K).index := fun h => by
    refine P.not_dvd_index ?_
    have : (P : Subgroup N).index = P'.relIndex N := by
      rw [relIndex, ← comap_subtype, comap_map_eq_self_of_injective N.subtype_injective]
    rw [this, ← relIndex_mul_relIndex P' K N hPK hKN]
    exact h.mul_right _
  have pgroup : IsPGroup q (P'.subgroupOf K) :=
    (P.isPGroup.map N.subtype).comap_of_injective K.subtype K.subtype_injective
  let S : Sylow q K := pgroup.toSylow index
  -- the Frattini argument, `G = N_G(P) PF = N_G(P) F`
  have factor := S.normalizer_sup_eq_top
  have hS : (S : Subgroup K).map K.subtype = P' := by
    change (P'.subgroupOf K).map K.subtype = P'
    rw [subgroupOf_map_subtype, inf_of_le_left hPK]
  rw [hS, ← sup_assoc, sup_of_le_left le_normalizer] at factor
  have : P'.Normal := normalizer_eq_top_iff.1 (frattini_nongenerating factor)
  exact this.of_map_subtype

/-- Certifies `grp.nilpotent.nilpotent-modulo-frattini.proof-frattini-argument-on-the-preimage-of-a-sylow-subgroup`. -/
theorem frattini_argument_on_the_preimage (G : Type*) [Group G] [Finite G] :
    (∀ N : Subgroup G, N.Normal → frattini G ≤ N →
      Group.IsNilpotent (N.map (QuotientGroup.mk' (frattini G))) → Group.IsNilpotent N) ∧
    (Group.IsNilpotent G ↔ Group.IsNilpotent (G ⧸ frattini G)) := by
  refine ⟨fun N _ hF hN => nilpotent_of_image N hF hN, fun _ => inferInstance, fun h => ?_⟩
  have : Group.IsNilpotent (⊤ : Subgroup G) := by
    refine nilpotent_of_image ⊤ le_top ?_
    infer_instance
  exact Group.nilpotent_of_mulEquiv topEquiv

end Arche.Lessons.Nilpotent.NilpotentModuloFrattini
