import Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Diagram
import Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Count
import Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Cycles

namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Houses
open Arche.Lessons.First.W1Sentences Syntax Symmetry Cycles

universe u v w
variable {L : Syntax.Language.{u,v}} {M : Type w}

lemma sameKind (S : Str L M) :
    Equivalence (fun x y => ∃ f, IsIso S S f ∧ f x = y) := by
  constructor
  · exact fun x => ⟨id, Diagram.identityIso S, rfl⟩
  · rintro x _ ⟨f,h,rfl⟩
    let e := Equiv.ofBijective f h.bij
    have H : IsIso S S e := h
    refine ⟨e.symm, ⟨e.symm.bijective, ?_, ?_⟩, e.symm_apply_apply x⟩
    · intro k F t
      apply e.injective
      rw [e.apply_symm_apply, H.map_fn]
      simp
    · intro k R t
      simpa using (H.map_rel R (fun i => e.symm (t i))).symm
  · rintro x _ _ ⟨f,h,rfl⟩ ⟨g,j,rfl⟩
    refine ⟨g ∘ f, ⟨j.bij.comp h.bij, ?_, ?_⟩, rfl⟩
    · intro k F t
      rw [Function.comp_apply, h.map_fn, j.map_fn]
      rfl
    · exact fun R t => (h.map_rel R t).trans (j.map_rel R _)

abbrev kinds (S : Str L M) := Count.orbits (IsIso S S) (sameKind S)

inductive Symbol : ℕ → Type
  | paint : Symbol 1
  | edge : Symbol 2

def language : Syntax.Language where
  Fn _ := Empty
  Rel := Symbol

def street {n : ℕ} (P : ZMod n → Prop) (R : ZMod n → ZMod n → Prop) :
    Str language (ZMod n) where
  fn F := F.elim
  rel
    | .paint => {a | P (a 0)}
    | .edge => {a | R (a 0) (a 1)}

lemma streetIso {n : ℕ} (P : ZMod n → Prop) (R : ZMod n → ZMod n → Prop)
    (f : ZMod n → ZMod n) :
    IsIso (street P R) (street P R) f ↔ symmetry P R f := by
  constructor
  · exact fun h => ⟨h.bij, fun x => h.map_rel Symbol.paint ![x],
      fun x y => h.map_rel Symbol.edge ![x,y]⟩
  · rintro ⟨hf,hp,hr⟩
    refine ⟨hf, fun F => F.elim, ?_⟩
    intro k s a
    cases s with
    | paint => exact hp _
    | edge => exact hr _ _

/-- m9. The last two assertions apply to both streets and to all finite structures. -/
theorem certificate :
    (∀ (n : ℕ), 3 ≤ n → ∀ (P : ZMod n → Prop) (f : ZMod n → ZMod n),
      (IsIso (street P nextHouse) (street P nextHouse) f ↔
        ((∀ x, P x ↔ P (f x)) ∧ ∃ c, ∀ x, f x = c + x)) ∧
      (IsIso (street P adjacent) (street P adjacent) f ↔
        ((∀ x, P x ↔ P (f x)) ∧ ∃ c, (∀ x, f x = c + x) ∨ (∀ x, f x = c - x)))) ∧
    (∀ (L : Syntax.Language.{u,v}) (M : Type w) [Finite M] (S : Str L M),
      (∀ D : Set M, DefinableSet S D ↔ ∀ f, IsIso S S f → ∀ x, x ∈ D ↔ f x ∈ D) ∧
      Nat.card {D : Set M // DefinableSet S D} = 2 ^ Nat.card (Quotient (kinds S))) := by
  constructor
  · intro n hn P f
    rw [streetIso, streetIso]
    exact classification hn P f
  · intro L M _ S
    refine ⟨Diagram.certificate S, ?_⟩
    have eq : DefinableSet S = fun D => ∀ f, IsIso S S f → ∀ x, x ∈ D ↔ f x ∈ D :=
      funext fun D => propext (Diagram.certificate S D)
    simp only [eq]
    exact Count.certificate _ (sameKind S)

end Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Houses
