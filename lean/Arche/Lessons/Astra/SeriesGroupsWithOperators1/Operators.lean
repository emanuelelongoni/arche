import Arche.Lessons.GroupSeries.ChiefByFactors
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.ChiefByFactors
open Subgroup

section
variable {G : Type*} [Group G]

def conjugation (g : G) := (MulAut.conj g).toMonoidHom
def inner (f : (MulAut.conj : G →* MulAut G).range) := f.val.toMonoidHom
def automorphism (f : MulAut G) := f.toMonoidHom
def FullyInvariant (H : Subgroup G) := ∀ f : G →* G, H.map f ≤ H

private lemma empty {W : Type*} [IsEmpty W] (op : W → G →* G) (S : Series G) :
    IsOpComposition op S ↔ S.IsComposition := by
  have vac (H : Subgroup G) : Admissible op H := fun w => isEmptyElim w
  constructor
  · intro h i
    obtain ⟨a,b,c⟩ := h.2 i
    exact (factorHas_isSimpleGroup_iff (S.step i)).mpr ⟨a,b,fun X u v n => c X u v n (vac X)⟩
  · intro h
    refine ⟨⟨fun i => (h i).choose,fun i => vac _⟩,fun i => ?_⟩
    obtain ⟨a,b,c⟩ := (factorHas_isSimpleGroup_iff (S.step i)).mp (h i)
    exact ⟨a,b,fun X u v n _ => c X u v n⟩

private lemma normalSeries (S : Series G) : IsOpSeries conjugation S ↔ S.IsNormal :=
  ⟨fun h i => admissible_conj_iff.mp (h.2 i),
    fun h => ⟨isSubnormal_of_isNormal h, fun i => admissible_conj_iff.mpr (h i)⟩⟩

private lemma chief (S : Series G) : IsOpComposition conjugation S ↔ S.IsChief := by
  constructor
  · intro h
    apply isChief_of_no_between ((normalSeries S).mp h.1) (fun i => (h.2 i).2.1.ne)
    rintro i X n ⟨lo,hi⟩
    rcases (h.2 i).2.2 X lo.le hi.le (normal_of_normal n) (admissible_conj_iff.mpr n) with e | e
    · exact lo.ne' e
    · exact hi.ne e
  · intro h
    refine ⟨(normalSeries _).mpr h.1,fun i =>
      ⟨normal_of_normal (h.1 _),lt_of_le_of_ne (S.step i) (h.2.1 i),?_⟩⟩
    intro X lo hi _ adm
    by_contra! hne
    exact no_between_of_isChief h i X (admissible_conj_iff.mp adm)
      ⟨lt_of_le_of_ne lo hne.1.symm,lt_of_le_of_ne hi hne.2⟩

private lemma restricted (N : Subgroup G) [N.Normal] (H : Subgroup N) :
    Admissible (fun g : G => (MulAut.conjNormal (H := N) g).toMonoidHom) H ↔
      (H.map N.subtype).Normal := by
  constructor
  · intro h
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨_,h g x hx,rfl⟩
  · intro n g x hx
    obtain ⟨y,hy,eq⟩ := n.conj_mem _ (show x.val ∈ H.map N.subtype from ⟨x,hx,rfl⟩) g
    exact (show y = MulAut.conjNormal (H := N) g x from Subtype.ext eq) ▸ hy

private lemma characteristic (H : Subgroup G) : Admissible automorphism H ↔ H.Characteristic := by
  rw [characteristic_iff_map_eq]
  constructor
  · intro h f
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact h f x hx
    · intro x hx
      exact ⟨f.symm x,h f.symm x hx,f.apply_symm_apply x⟩
  · intro h f x hx
    have mem : f x ∈ H.map f.toMonoidHom := ⟨x,hx,rfl⟩
    rwa [h f] at mem

def Standard (G : Type*) [Group G] : Prop :=
  (∀ op : Empty → G →* G, (∀ H, Admissible op H) ∧
    ∀ S, IsOpComposition op S ↔ S.IsComposition) ∧
  ((∀ H : Subgroup G, Admissible conjugation H ↔ H.Normal) ∧
    (∀ S : Series G, IsOpSeries conjugation S ↔ S.IsNormal) ∧
    (∀ S : Series G, IsOpComposition conjugation S ↔ S.IsChief) ∧
    (∀ S : Series G, S.IsChief ↔ S.IsNormal ∧ S.Strict ∧
      ∀ i : Fin S.length, IsChiefFactor (S.term i.castSucc) (S.term i.succ)) ∧
    (∀ N : Subgroup G, ∀ [N.Normal], ∀ H : Subgroup N,
      let op := fun g : G => (MulAut.conjNormal (H := N) g).toMonoidHom
      (Admissible op H ↔ (H.map N.subtype).Normal) ∧
      ((Admissible op H ∧ H.Normal) ↔ (H.map N.subtype).Normal))) ∧
  (∀ H : Subgroup G, Admissible inner H ↔ H.Normal) ∧
  (∀ H : Subgroup G, Admissible automorphism H ↔ H.Characteristic) ∧
  (∀ H : Subgroup G, (Admissible (fun f : G →* G => f) H ↔ FullyInvariant H) ∧
    (FullyInvariant H → H.Characteristic) ∧ (H.Characteristic → H.Normal))

theorem certificate (G : Type*) [Group G] : Standard G := by
  refine ⟨fun op => ⟨fun _ w => isEmptyElim w, empty op⟩,
    ⟨fun _ => admissible_conj_iff,normalSeries,chief,?_,?_⟩,?_,characteristic,?_⟩
  · intro S
    constructor
    · intro h
      exact ⟨h.1,h.2.1,fun i => ⟨h.1 _,h.1 _,lt_of_le_of_ne (S.step i) (h.2.1 i),
        no_between_of_isChief h i⟩⟩
    · rintro ⟨hn,hs,h⟩
      exact isChief_of_no_between hn hs fun i => (h i).2.2.2
  · intro N n H
    exact ⟨restricted N H,fun h => (restricted N H).mp h.1,
      fun h => ⟨(restricted N H).mpr h,Normal.of_map_subtype h⟩⟩
  · intro H
    constructor
    · intro h
      exact admissible_conj_iff.mp fun g x hx => h ⟨MulAut.conj g, g,rfl⟩ x hx
    · rintro h ⟨_,g,rfl⟩ x hx
      exact h.conj_mem x hx g
  · intro H
    refine ⟨⟨?_,fun h f x hx => h f ⟨x,hx,rfl⟩⟩,
      fun h => (characteristic H).mp (fun f x hx => h f.toMonoidHom ⟨x,hx,rfl⟩),
      fun _ => inferInstance⟩
    rintro h f _ ⟨x,hx,rfl⟩
    exact h f x hx


end
end Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators
