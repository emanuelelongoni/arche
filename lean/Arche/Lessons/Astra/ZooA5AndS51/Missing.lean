import Arche.Lessons.CertFour.PermSmall.A5Census
import Arche.Lessons.CertFour.PermSmall.Classes
import Arche.Lessons.Catalogue.Sylow.OrderPQ

namespace Arche.Lessons.Astra.ZooA5AndS51.Missing

open Arche.Lessons.CertFour.PermSmall Shared A5Census
open Arche.Lessons.Catalogue.Sylow SharedS05
open Subgroup

def Claim : Prop :=
  Nat.card (A 5) = 60 ∧ (15 ∣ (60 : ℕ) ∧ 20 ∣ (60 : ℕ) ∧ 30 ∣ (60 : ℕ)) ∧
  ∀ H : Subgroup (A 5), Nat.card H ≠ 15 ∧ Nat.card H ≠ 20 ∧ Nat.card H ≠ 30

theorem cosets : Claim := by
  refine ⟨card_A5, by decide, fun H => ?_⟩
  suffices ¬(Nat.card H = 15 ∨ Nat.card H = 20 ∨ Nat.card H = 30) by tauto
  intro h
  have eq := H.index_mul_card
  rw [card_A5] at eq
  have hi : H.index ≤ 4 := by rcases h with e|e|e <;> rw [e] at eq <;> omega
  let f := MulAction.toPermHom (A 5) (A 5 ⧸ H)
  have small : Nat.card (Equiv.Perm (A 5 ⧸ H)) < Nat.card (A 5) := by
    rw [Nat.card_perm, card_A5]
    exact lt_of_le_of_lt (Nat.factorial_le hi) (by decide)
  have ne : f.ker ≠ ⊥ := fun he =>
    small.not_ge (Nat.card_le_card_of_injective f (f.ker_eq_bot_iff.mp he))
  have top := (alternatingGroup.normal_subgroup_eq_bot_or_eq_top
    (N := f.ker) (by simp)).resolve_left ne
  have le : f.ker ≤ H := H.normalCore_eq_ker ▸ H.normalCore_le
  rw [top] at le
  rw [top_unique le, card_top, card_A5] at h
  omega

private theorem fifteen (H : Subgroup (A 5)) (h : Nat.card H = 15) : False := by
  have cyc := (OrderPQ.by_sylow_counts (p := 3) (q := 5) (G := H)
    (by decide) (by decide) (by decide) h).cyclic_of_not_dvd (by decide)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyc
  have ho := orders g.val
  rw [Subgroup.orderOf_coe] at ho
  omega

private theorem thirty (H : Subgroup (A 5)) (h : Nat.card H = 30) : False := by
  have hi := H.index_mul_card
  rw [h, card_A5] at hi
  have ix : H.index = 2 := by omega
  have hn := Subgroup.normal_of_index_eq_two ix
  have square (g : A 5) : g ^ 2 ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← ix, Subgroup.index]
    exact pow_card_eq_one'
  have sub : {g : A 5 | orderOf g = 2}ᶜ ⊆ (H : Set (A 5)) := by
    intro g hg
    change orderOf g ≠ 2 at hg
    have e : (g ^ ((orderOf g + 1) / 2)) ^ 2 = g := by
      have := orders g
      rw [← pow_mul, show (orderOf g + 1) / 2 * 2 = orderOf g + 1 by omega,
        pow_succ, pow_orderOf_eq_one, one_mul]
    exact e ▸ square _
  have bound := Set.ncard_le_ncard sub
  rw [Set.ncard_compl, count2, card_A5] at bound
  change 60 - 15 ≤ Nat.card H at bound
  omega


private theorem conjugator (P : Sylow 5 (A 5)) :
    ∃ g : A 5, (P : Subgroup (A 5)) = zpowers (g * Classes.x * g⁻¹) := by
  have hc : Nat.card (P : Subgroup (A 5)) = 5 :=
    (order_index (m := 12) (k := 1) card_A5 (by decide) P).1
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero
    (s := {y : A 5 | y ∈ (P : Subgroup (A 5)) ∧ orderOf y = 5})
    (by rw [in_each (by decide) hc]; decide)
  obtain ⟨hm, ho⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, union, -, -⟩ := Classes.classesOfA5
  have mem : y ∈ (ConjClasses.mk Classes.x).carrier ∪
      (ConjClasses.mk (Classes.x ^ 2)).carrier := by
    rw [union]
    exact (order_type y).2.2.2.mp ho
  have gen : ∃ z ∈ (P : Subgroup (A 5)), IsConj Classes.x z := by
    rcases mem with h | h
    · exact ⟨y, hm, ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp h).symm⟩
    · have h2 := ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp h).symm
      refine ⟨y ^ 2, (P : Subgroup (A 5)).pow_mem hm _, Classes.conj4.trans ?_⟩
      simpa only [← pow_mul, show 2 * 2 = 4 by decide] using h2.pow 2
  obtain ⟨z, hz, hz'⟩ := gen
  have ox : orderOf Classes.x = 5 := (order_type _).2.2.2.mpr (by decide +kernel)
  obtain ⟨g, hg⟩ := isConj_iff.mp hz'
  refine ⟨g, ?_⟩
  rw [hg]
  apply zpowers_of_mem hc hz
  rw [← hg]
  exact ((MulAut.conj g).orderOf_eq Classes.x).trans ox

theorem normalizer_five (P : Sylow 5 (A 5)) :
    Nat.card (normalizer (P : Set (A 5))) = 10 := by
  classical
  have all : MulAction.orbit (A 5) P = Set.univ := by
    apply Set.eq_univ_of_forall
    intro Q
    obtain ⟨g, hg⟩ := conjugator P
    obtain ⟨k, hk⟩ := conjugator Q
    refine ⟨k * g⁻¹, Sylow.ext ?_⟩
    change (P : Subgroup (A 5)).map (MulAut.conj (k * g⁻¹)).toMonoidHom = _
    rw [hg, hk, MonoidHom.map_zpowers]
    congr 1
    change (k * g⁻¹) * (g * Classes.x * g⁻¹) * (k * g⁻¹)⁻¹ = _
    group
  have six : Nat.card (Sylow 5 (A 5)) = 6 :=
    (sylow_count_eq (m := 12) card_A5 (by decide)).trans number5
  have eq := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (A 5) P)
  rw [Nat.card_prod, all, P.stabilizer_eq_normalizer, Nat.card_univ, six, card_A5] at eq
  omega


private theorem twenty (H : Subgroup (A 5)) (h : Nat.card H = 20) : False := by
  obtain ⟨P⟩ : Nonempty (Sylow 5 H) := inferInstance
  obtain ⟨dvd, mod⟩ := counting (q := 5) (m := 4) (k := 1) (G := H) h (by decide)
  have bound := Nat.le_of_dvd (by decide : 0 < 4) dvd
  change Nat.card (Sylow 5 H) % 5 = 1 % 5 at mod
  have hn := (normal_iff_count P).mpr (by omega)
  let K := (P : Subgroup H).map H.subtype
  have hc : Nat.card K = 5 :=
    (Nat.card_congr ((P : Subgroup H).equivMapOfInjective H.subtype
      H.subtype_injective).toEquiv.symm).trans
        (order_index (m := 4) (k := 1) h (by decide) P).1
  obtain ⟨S⟩ : Nonempty (Sylow 5 (A 5)) := inferInstance
  let Q : Sylow 5 (A 5) := Sylow.ofCard K (by
    rw [hc, ← S.card_eq_multiplicity]
    exact (order_index (m := 12) (k := 1) card_A5 (by decide) S).1.symm)
  have le : H ≤ normalizer (K : Set (A 5)) := by
    have := (P : Subgroup H).le_normalizer_map H.subtype
    rw [normalizer_eq_top_iff.mpr hn, Subgroup.map_top, H.range_subtype] at this
    exact this
  have size := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le le)
  have ten : Nat.card (normalizer (K : Set (A 5))) = 10 := normalizer_five Q
  omega

theorem elements : Claim :=
  ⟨card_A5, by decide, fun H => ⟨fifteen H, twenty H, thirty H⟩⟩

end Arche.Lessons.Astra.ZooA5AndS51.Missing
