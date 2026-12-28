import Arche.Lessons.Astra.LinearPslSimple1.Derived

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
open Arche.Lessons.CertFour.LinIwasawa

namespace Arche.Lessons.Astra.LinearPslSimple1.Exceptional

variable {F : Type*} [Field F] {n : ℕ}

lemma viaAlternating (m : ℕ) [Group.IsSolvable (alternatingGroup (Fin m))] :
    Group.IsSolvable (Equiv.Perm (Fin m)) := by
  apply Group.isSolvable_of_ker_le_range (alternatingGroup (Fin m)).subtype Equiv.Perm.sign
  rw [Subgroup.range_subtype]
  exact le_rfl

lemma symmetricThree : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have h : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]
    rfl
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have := isCyclic_of_prime_card h
  exact viaAlternating 3

lemma alternatingFour : Group.IsSolvable (alternatingGroup (Fin 4)) := by
  have h := Nat.card_fin 4
  rw [← Group.isSolvable_commutator_iff, ← alternatingGroup.kleinFour_eq_commutator h]
  have := (alternatingGroup.kleinFour_isKleinFour h).isMulCommutative
  infer_instance

lemma symmetricFour : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have := alternatingFour
  exact viaAlternating 4

def All (n : ℕ) (F : Type*) [Field F] : Prop :=
  Group.IsSolvable (GL (Fin n) F) ∧ Group.IsSolvable SL(n,F) ∧
  Group.IsSolvable PGL(n,F) ∧ Group.IsSolvable PSL(n,F)

theorem two (h : Nat.card F = 2) :
    Function.Bijective (toGL : SL(2,F) →* GL (Fin 2) F) ∧
    Function.Bijective (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2,F)) ∧
    Function.Bijective (QuotientGroup.mk' (Subgroup.center SL(2,F))) ∧
    Nonempty (PGL(2,F) ≃* Equiv.Perm (Fin 3)) ∧ All 2 F := by
  classical
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  obtain ⟨_,⟨e⟩,hm,ht,hq⟩ := SmallFields.two h
  have := symmetricThree
  have hp : Group.IsSolvable PGL(2,F) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hg := Group.isSolvable_of_isSolvable_injective hm.1
  have hs := Group.isSolvable_of_isSolvable_injective ht.1
  exact ⟨ht,hm,hq,⟨e⟩,hg,hs,hp,Group.isSolvable_of_surjective hq.2⟩

theorem three (h : Nat.card F = 3) :
    Nonempty (PGL(2,F) ≃* Equiv.Perm (Fin 4)) ∧
    Nonempty (PSL(2,F) ≃* alternatingGroup (Fin 4)) ∧
    Nat.card SL(2,F) = 24 ∧ Nat.card (GL (Fin 2) F) = 48 ∧ All 2 F := by
  classical
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  obtain ⟨_,_,⟨e⟩,⟨a⟩⟩ := SmallFields.three h
  have := symmetricFour
  have hp : Group.IsSolvable PGL(2,F) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hg : Group.IsSolvable (GL (Fin 2) F) := by
    apply Group.isSolvable_of_ker_le_range (Subgroup.center (GL (Fin 2) F)).subtype
      (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2,F))
    rw [Subgroup.range_subtype,ProjGenLinGroup.ker_mk]
  have := alternatingFour
  have c : Fintype.card F = 3 := Nat.card_eq_fintype_card.symm.trans h
  refine ⟨⟨e⟩,⟨a⟩,?_,?_,hg,Group.isSolvable_of_isSolvable_injective toGL_injective,hp,
    Group.isSolvable_of_isSolvable_injective (f := a.toMonoidHom) a.injective⟩
  · rw [Matrix.card_SL_field,c,Fin.prod_univ_two]; rfl
  · rw [Matrix.card_GL_field,c,Fin.prod_univ_two]; rfl

lemma general (hn : 2 ≤ n) (hf : Shared.Good n F) :
    ¬Group.IsSolvable (GL (Fin n) F) ∧ ¬Group.IsSolvable SL(n,F) ∧
    ¬Group.IsSolvable PGL(n,F) ∧ ¬Group.IsSolvable PSL(n,F) := by
  have := Shared.simple hn hf
  let π := QuotientGroup.mk' (Subgroup.center SL(n,F))
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have perf := Shared.perfect hn hf
  have pperf : commutator PSL(n,F) = ⊤ := by
    have k := congrArg (Subgroup.map π) perf
    rw [commutator,Subgroup.map_commutator,Subgroup.map_top_of_surjective π sur] at k
    exact k
  have np : ¬Group.IsSolvable PSL(n,F) := fun _ =>
    (Group.IsSolvable.commutator_lt_top_of_nontrivial PSL(n,F)).ne pperf
  have ns : ¬Group.IsSolvable SL(n,F) := fun _ => np (Group.isSolvable_of_surjective sur)
  exact ⟨fun _ => ns (Group.isSolvable_of_isSolvable_injective toGL_injective),ns,
    fun _ => np (Group.isSolvable_of_isSolvable_injective
      ProjectiveSpecialLinearGroup.toPGL_injective),np⟩

def exception (n : ℕ) (F : Type*) :=
  n = 2 ∧ (Nat.card F = 2 ∨ Nat.card F = 3)

theorem solvability (F : Type*) [Field F] (hn : 2 ≤ n) :
    (Group.IsSolvable (GL (Fin n) F) ↔ exception n F) ∧
    (Group.IsSolvable SL(n,F) ↔ exception n F) ∧
    (Group.IsSolvable PGL(n,F) ↔ exception n F) ∧
    (Group.IsSolvable PSL(n,F) ↔ exception n F) := by
  by_cases he : exception n F
  · have hs : All n F := by
      rcases he with ⟨rfl,h|h⟩
      · exact (two h).2.2.2.2
      · exact (three h).2.2.2.2
    obtain ⟨g,s,p,q⟩ := hs
    exact ⟨iff_of_true g he,iff_of_true s he,iff_of_true p he,iff_of_true q he⟩
  · have hf : Shared.Good n F := fun e =>
      ⟨fun h => he ⟨e,.inl h⟩,fun h => he ⟨e,.inr h⟩⟩
    obtain ⟨g,s,p,q⟩ := general hn hf
    exact ⟨iff_of_false g he,iff_of_false s he,iff_of_false p he,iff_of_false q he⟩

theorem exceptional (F : Type*) [Field F] (hn : 2 ≤ n) :
    (Nat.card F = 2 →
      Function.Bijective (toGL : SL(2,F) →* GL (Fin 2) F) ∧
      Function.Bijective (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2,F)) ∧
      Function.Bijective (QuotientGroup.mk' (Subgroup.center SL(2,F))) ∧
      Nonempty (PGL(2,F) ≃* Equiv.Perm (Fin 3)) ∧ All 2 F ∧
      Nat.card (commutator SL(2,F)) = 3 ∧
      Nat.card (GL (Fin 2) F) = 6 ∧ Nat.card (commutator (GL (Fin 2) F)) = 3 ∧
      Subgroup.derivedSeries (GL (Fin 2) F) 2 = ⊥) ∧
    (Nat.card F = 3 →
      Nonempty (PGL(2,F) ≃* Equiv.Perm (Fin 4)) ∧
      Nonempty (PSL(2,F) ≃* alternatingGroup (Fin 4)) ∧
      Nat.card SL(2,F) = 24 ∧ Nat.card (GL (Fin 2) F) = 48 ∧ All 2 F ∧
      Nat.card (commutator SL(2,F)) = 8 ∧
      Subgroup.center SL(2,F) ≤ commutator SL(2,F) ∧
      Nonempty (QuaternionGroup 2 ≃* commutator SL(2,F)) ∧
      (∀ x : SL(2,F), x ∈ commutator SL(2,F) ↔ x = 1 ∨ x = -1 ∨ x.val.trace = 0) ∧
      {x : SL(2,F) | x.val.trace = 0}.ncard = 6 ∧
      (∀ x : SL(2,F), x ∈ Subgroup.center SL(2,F) ↔ x = 1 ∨ x = -1) ∧
      Subgroup.derivedSeries (GL (Fin 2) F) 1 = (toGL : SL(2,F) →* GL (Fin 2) F).range ∧
      Subgroup.derivedSeries (GL (Fin 2) F) 2 = (commutator SL(2,F)).map toGL ∧
      Subgroup.derivedSeries (GL (Fin 2) F) 3 = (Subgroup.center SL(2,F)).map toGL ∧
      Subgroup.derivedSeries (GL (Fin 2) F) 4 = ⊥ ∧
      Nat.card (Subgroup.derivedSeries (GL (Fin 2) F) 1) = 24 ∧
      Nat.card (Subgroup.derivedSeries (GL (Fin 2) F) 2) = 8 ∧
      Nat.card (Subgroup.derivedSeries (GL (Fin 2) F) 3) = 2) ∧
    (Group.IsSolvable (GL (Fin n) F) ↔ exception n F) ∧
    (Group.IsSolvable SL(n,F) ↔ exception n F) ∧
    (Group.IsSolvable PGL(n,F) ↔ exception n F) ∧
    (Group.IsSolvable PSL(n,F) ↔ exception n F) :=
  ⟨fun h => by obtain ⟨a,b,c,d,e⟩ := two h; exact ⟨a,b,c,d,e,Derived.two h⟩,
   fun h => by obtain ⟨a,b,c,d,e⟩ := three h; exact ⟨a,b,c,d,e,(Derived.three h).2.2⟩,
   solvability F hn⟩

end Arche.Lessons.Astra.LinearPslSimple1.Exceptional
