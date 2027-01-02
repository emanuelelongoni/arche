import Mathlib
import Arche.Lessons.GroupSeries.Defs

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find

open Arche.Lessons.GroupSeries.Defs Subgroup
variable {G : Type*} [Group G]

theorem least [Finite G] (L : Subgroup G) (hn : L.Normal) (hl : L ≠ ⊥) :
    ∃ M : Subgroup G, MinimalNormal M ∧ M ≤ L := by
  let C := {M : Subgroup G | M.Normal ∧ M ≠ ⊥ ∧ M ≤ L}
  classical
  let F := (Set.toFinite C).toFinset
  obtain ⟨M, hM, min⟩ := Finset.exists_min_image F
    (fun M => Nat.card M) ⟨L, ((Set.toFinite C).mem_toFinset).mpr ⟨hn,hl,le_rfl⟩⟩
  obtain ⟨n,ne,sub⟩ := ((Set.toFinite C).mem_toFinset).mp hM
  refine ⟨M, ⟨n,ne,fun K hk le => or_iff_not_imp_left.mpr fun h => ?_⟩, sub⟩
  exact eq_of_le_of_card_ge le (min K (((Set.toFinite C).mem_toFinset).mpr ⟨hk,h,le.trans sub⟩))

theorem exists_minimal [Finite G] [Nontrivial G] : ∃ S : Subgroup G, MinimalNormal S := by
  obtain ⟨M,hM,_⟩ := least (⊤ : Subgroup G) inferInstance top_ne_bot
  exact ⟨M,hM⟩

theorem transport (α : G ≃* G) {M : Subgroup G} (hM : MinimalNormal M) :
    MinimalNormal (M.map α.toMonoidHom) := by
  have undo (B : Subgroup G) (e : G ≃* G) :
      (B.map e.toMonoidHom).map e.symm.toMonoidHom = B := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply _⟩
  refine ⟨hM.1.map _ α.surjective, fun h => hM.2.1 ?_, fun K hn le => ?_⟩
  · exact (undo M α).symm.trans (by rw [h, Subgroup.map_bot])
  have sub : K.map α.symm.toMonoidHom ≤ M := (map_mono le).trans_eq (undo M α)
  have restore : (K.map α.symm.toMonoidHom).map α.toMonoidHom = K := undo K α.symm
  rcases hM.2.2 _ (hn.map _ α.symm.surjective) sub with h|h
  · left; rw [← restore, h, Subgroup.map_bot]
  · right; rw [← restore, h]

theorem generated {M : Subgroup G} (hM : MinimalNormal M) (x : G) (hx : x ∈ M) (ne : x ≠ 1) :
    closure (Set.range fun g : G => g*x*g⁻¹) = M := by
  have e : (Set.range fun g : G => g*x*g⁻¹) = Group.conjugatesOfSet {x} := by
    ext y
    simp [Group.mem_conjugatesOfSet_iff, isConj_iff]
  rw [e]
  let := hM.1
  have sub : normalClosure {x} ≤ M := normalClosure_le_normal (by simp [hx])
  exact (hM.2.2 _ inferInstance sub).resolve_left fun h => ne (mem_bot.mp
    (h ▸ (subset_normalClosure (Set.mem_singleton x) : x ∈ normalClosure {x})))

theorem certificate :
    (∀ [Finite G] (L : Subgroup G), L.Normal → L ≠ ⊥ → ∃ M : Subgroup G, MinimalNormal M ∧ M ≤ L) ∧
    (∀ [Finite G] [Nontrivial G], ∃ S : Subgroup G, MinimalNormal S) ∧
    (∀ (α : G ≃* G) (M : Subgroup G), MinimalNormal M → MinimalNormal (M.map α.toMonoidHom)) ∧
    (∀ (N : Subgroup G) [N.Normal] (S : Subgroup N), MinimalNormal S → ∀ g : G,
      MinimalNormal (S.map (MulAut.conjNormal g).toMonoidHom)) ∧
    ∀ M : Subgroup G, MinimalNormal M → ∀ x ∈ M, x ≠ 1 →
      closure (Set.range fun g : G => g*x*g⁻¹) = M :=
  ⟨fun [_] => least, fun [_] [_] => exists_minimal, fun α _ => transport α,
    fun _ [_] _ hs g => transport (MulAut.conjNormal g) hs, fun _ => generated⟩

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find
