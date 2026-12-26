import Arche.Lessons.Astra.LinearPslSimple1.Shared
import Arche.Lessons.CertFour.LinIwasawa.SmallFields

open scoped MatrixGroups commutatorElement
open Arche.Lessons.CertFour.LinIwasawa.SmallFields

namespace Arche.Lessons.Astra.LinearPslSimple1.Small

variable {F : Type*} [Field F]

theorem twoIso (h : Nat.card F = 2) : Nonempty (PSL(2,F) ≃* Equiv.Perm (Fin 3)) := by
  classical
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  obtain ⟨_,⟨e⟩,hm,ht,hq⟩ := two h
  exact ⟨(MulEquiv.ofBijective _ hq).symm.trans ((MulEquiv.ofBijective _ ht).trans
    ((MulEquiv.ofBijective _ hm).trans e))⟩

theorem threeIso (h : Nat.card F = 3) : Nonempty (PSL(2,F) ≃* alternatingGroup (Fin 4)) := by
  classical
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  exact (three h).2.2.2

theorem card_comm {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (commutator G) = Nat.card (commutator H) := by
  rw [← Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective,
    commutator, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
  rfl

theorem twoCard (h : Nat.card F = 2) :
    Nat.card PSL(2,F) = 6 ∧ Nat.card (commutator PSL(2,F)) = 3 := by
  obtain ⟨e⟩ := twoIso h
  rw [Nat.card_congr e.toEquiv, card_comm e, Nat.card_perm, Nat.card_fin]
  refine ⟨rfl, ?_⟩
  have hd := Subgroup.card_dvd_of_le
    (alternatingGroup.commutator_perm_le (α := Fin 3))
  rw [nat_card_alternatingGroup, Nat.card_fin] at hd
  have hp : Nat.Prime (Nat.factorial 3 / 2) := by decide
  rcases (Nat.dvd_prime hp).mp hd with h1 | h3
  · have he := Subgroup.card_eq_one.mp h1
    have hm : (⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ : Equiv.Perm (Fin 3)) ∈
        commutator (Equiv.Perm (Fin 3)) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [he, Subgroup.mem_bot] at hm
    have := DFunLike.congr_fun hm 0
    exact False.elim ((by decide : (⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ :
      Equiv.Perm (Fin 3)) 0 ≠ (0 : Fin 3)) this)
  · exact h3

theorem threeCard (h : Nat.card F = 3) :
    Nat.card PSL(2,F) = 12 ∧ Nat.card (commutator PSL(2,F)) = 4 := by
  obtain ⟨e⟩ := threeIso h
  have h4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  rw [Nat.card_congr e.toEquiv, card_comm e, ← alternatingGroup.kleinFour_eq_commutator h4]
  exact ⟨alternatingGroup.card_of_card_eq_four h4,
    alternatingGroup.kleinFour_card_of_card_eq_four h4⟩

theorem bad (hF : Nat.card F = 2 ∨ Nat.card F = 3) : ¬IsSimpleGroup PSL(2,F) := by
  intro hs
  have h := IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator PSL(2,F))
  have ho : Nat.card (commutator PSL(2,F)) = 1 ∨
      Nat.card (commutator PSL(2,F)) = Nat.card PSL(2,F) := by
    rcases h with h|h
    · exact .inl (Subgroup.card_eq_one.mpr h)
    · right; rw [h, Subgroup.card_top]
  rcases hF with hF | hF
  · have := twoCard hF; omega
  · have := threeCard hF; omega
end Arche.Lessons.Astra.LinearPslSimple1.Small
