import Mathlib

namespace Arche.Lessons.InfiniteSets.Hartogs

open Ordinal
universe u

structure Code (X : Type u) where
  domain : Set X
  rel : domain → domain → Prop
  wo : IsWellOrder domain rel

attribute [local instance] Code.wo

variable {X : Type u}

noncomputable def lengthOf (c : Code X) : Ordinal.{u} := type c.rel

-- Realise any embedded order on its actual image in X.
lemma represented {A : Type u} (r : A → A → Prop) [IsWellOrder A r]
    (i : A ↪ X) : type r ∈ Set.range (lengthOf (X := X)) := by
  let e := Equiv.ofInjective i i.injective
  exact ⟨⟨Set.range i, _, inferInstanceAs (IsWellOrder _ (e.symm ⁻¹'o r))⟩,
    type_preimage r e.symm⟩

-- The range identifies exactly the isomorphic orders. Shrink keeps W in X's universe.
abbrev W (X : Type u) := Shrink.{u} (Set.range (lengthOf (X := X)))

noncomputable def rank (X : Type u) : W X ↪ Ordinal.{u} :=
  (equivShrink.{u} (Set.range (lengthOf (X := X)))).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

lemma ranks (o : Ordinal.{u}) :
    o ∈ Set.range (rank X) ↔ o ∈ Set.range (lengthOf (X := X)) := by
  let e := equivShrink.{u} (Set.range (lengthOf (X := X)))
  constructor
  · rintro ⟨w, rfl⟩
    exact (e.symm w).property
  · intro h
    refine ⟨e ⟨o,h⟩, ?_⟩
    change (e.symm (e ⟨o,h⟩)).val = o
    rw [e.symm_apply_apply]

def before (a b : W X) := rank X a < rank X b

instance : IsWellOrder (W X) before :=
  (rank X).injective.isWellOrder (· < ·)

-- Step 1. Each point of A determines a smaller class and all smaller classes arise.
noncomputable def segment {A : Type u} (r : A → A → Prop) [IsWellOrder A r]
    (i : A ↪ X) : PrincipalSeg r (before (X := X)) := by
  have ht := (ranks (X := X) _).mpr (represented r i)
  have hs (a : A) : typein r a ∈ Set.range (rank X) :=
    (ranks _).mpr (represented (Subrel r (r · a)) ((Function.Embedding.subtype _).trans i))
  choose f hf using hs
  refine { toFun := f
           inj' := ?_
           map_rel_iff' := ?_
           top := ht.choose
           mem_range_iff_rel' := ?_ }
  · intro a b h
    apply typein_injective r
    rw [← hf a, ← hf b, h]
  · intro a b
    change rank X (f a) < rank X (f b) ↔ _
    rw [hf, hf, typein_lt_typein]
  · intro b
    change b ∈ Set.range f ↔ rank X b < rank X ht.choose
    rw [ht.choose_spec, ← mem_range_typein_iff]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,(hf a).symm⟩
    · rintro ⟨a,h⟩
      exact ⟨a,(rank X).injective ((hf a).trans h)⟩

/-- set.size.hartogs.proof (a). An embedding would realise W as its own proper segment. -/
theorem hartogs (X : Type u) :
    ∃ (Y : Type u) (r : Y → Y → Prop), IsWellOrder Y r ∧ IsEmpty (Y ↪ X) := by
  refine ⟨W X, before, inferInstance, ⟨fun i => ?_⟩⟩
  have h := (segment before i).ordinal_type_lt
  exact (lt_irrefl _) h

/-- set.size.hartogs.proof (b). Pull the order back along the remaining embedding. -/
theorem comparable (h : ∀ A B : Type u, Nonempty (A ↪ B) ∨ Nonempty (B ↪ A))
    (X : Type u) : ∃ r : X → X → Prop, IsWellOrder X r := by
  obtain ⟨Y,r,hr,hn⟩ := hartogs X
  obtain ⟨i⟩ := (h X Y).resolve_right (fun ⟨j⟩ => hn.false j)
  exact ⟨_,i.injective.isWellOrder r⟩


/-- set.size.hartogs.proof. Both the construction and the comparability implication.
The ambient use of choice precludes a certificate of independence from choice. -/
theorem both :
    (∀ X : Type u, ∃ (Y : Type u) (r : Y → Y → Prop),
      IsWellOrder Y r ∧ IsEmpty (Y ↪ X)) ∧
    ((∀ A B : Type u, Nonempty (A ↪ B) ∨ Nonempty (B ↪ A)) →
      ∀ X : Type u, ∃ r : X → X → Prop, IsWellOrder X r) :=
  ⟨hartogs, comparable⟩

end Arche.Lessons.InfiniteSets.Hartogs
