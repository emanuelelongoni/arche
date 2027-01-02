import Arche.Lessons.Astra.NilpotentStabilityGroups1.Holomorph
import Arche.Lessons.Astra.NilpotentStabilityGroups1.Depth
import Arche.Lessons.Astra.NilpotentStabilityGroups1.Flag

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Nilpotence

open Shared Subgroup

variable {G : Type*} [Group G] {n : ℕ} (C : Chain G n)

def Claim : Prop :=
  Group.IsNilpotent C.stab ∧ Group.nilpotencyClass C.stab ≤ n-1 ∧
  (n ≤ 1 → C.stab = ⊥) ∧ (n = 2 → IsMulCommutative C.stab)

lemma conclude (b : (⊤ : Subgroup C.stab).lowerCentralSeries (n-1) = ⊥) : Claim C := by
  have nil : Group.IsNilpotent C.stab := nilpotent_iff_lowerCentralSeries.mpr ⟨_,b⟩
  have cl := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp b
  refine ⟨nil,cl,?_,fun h2 => Group.IsNilpotent.nilpotencyClass_le_one_iff.mp (by omega)⟩
  intro hn
  rw [show n-1=0 by omega,lowerCentralSeries_zero] at b
  exact eq_bot_iff.mpr fun x hx => mem_bot.mpr <|
    congrArg Subtype.val (show (⟨x,hx⟩ : C.stab) = 1 from
      mem_bot.mp (b ▸ (mem_top (⟨x,hx⟩ : C.stab))))

def Sharp : Prop :=
  ∀ p m : ℕ, ∀ [Fact p.Prime], 1 ≤ m → Flag.Complete p m ∧
    Group.IsNilpotent (Flag.flag p m).stab ∧ Group.nilpotencyClass (Flag.flag p m).stab = m-1

lemma sharp (b : ∀ p m : ℕ, ∀ [Fact p.Prime], Claim (Flag.flag p m)) : Sharp := by
  intro p m hp _
  obtain ⟨nil,cl,_⟩ := b p m
  refine ⟨Flag.complete p m,nil,le_antisymm cl ?_⟩
  by_contra! h
  exact Flag.lower p m (by omega)
    (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega))

theorem filterByDepth (h : ∀ i, (C.term i).Normal) : Claim C ∧ Sharp :=
  ⟨conclude C (Depth.bound C h), sharp fun p m _ =>
    conclude _ (Depth.bound (Flag.flag p m) (fun _ => inferInstance))⟩

theorem threeSubgroups (h : ∀ i, (C.term i).Normal) : Claim C ∧ Sharp :=
  ⟨Holomorph.certificate C h, sharp fun p m _ =>
    Holomorph.certificate (Flag.flag p m) (fun _ => inferInstance)⟩

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Nilpotence
