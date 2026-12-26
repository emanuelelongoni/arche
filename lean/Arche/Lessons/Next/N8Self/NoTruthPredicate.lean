import Arche.Lessons.TypesAndTruth.FixedPoint

/-!
# No theory can speak of truth as it speaks of proof

Curry's paradox for a set of sentences that contains the axioms of `PA`. Formulas, numbers of
formulas and provability are those of the certificate of `logic.diagonal.fixed-point.proof`.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.NoTruthPredicate
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint

variable {T : Fm Empty 0 → Prop}

/-- The sentence `Tr(⌜A⌝)`. -/
def trS (Tr : Fm Empty 1) (A : Fm Empty 0) : Fm Empty 0 := Tr.at_ (.num (numb A))

lemma holds_imp (I : Interp) (A B : Fm Empty 0) :
    I.Holds (.imp A B) ↔ (I.Holds A → I.Holds B) := I.sat_imp A B _

/-- What `PA` proves is proved by every set of sentences that contains the axioms of `PA`. -/
lemma of_pa (pa : ∀ E, IsAxiom E → T E) {A : Fm Empty 0} (h : PA A) : Proves T A :=
  (proves_iff pa A).2.2 fun J _ => (pa_iff A).1 h J

/-- The rule: from `A → B` and `A` follows `B`. -/
lemma mp (pa : ∀ E, IsAxiom E → T E) {A B : Fm Empty 0} (h : Proves T (.imp A B))
    (h' : Proves T A) : Proves T B :=
  (proves_iff pa B).1.2 (.mp ((proves_iff pa _).1.1 h) ((proves_iff pa _).1.1 h'))

/-- Step 1. The diagonal sentence of the formula `Tr(x) → A` is a sentence `G` for which
`G ↔ (Tr(⌜G⌝) → A)` is provable. -/
lemma step1 (pa : ∀ E, IsAxiom E → T E) (Tr : Fm Empty 1) (A : Fm Empty 0) :
    ∃ G : Fm Empty 0, Proves T (iff_ G (.imp (trS Tr G) A)) := by
  let C : Fm Empty 1 := .imp Tr (A.sub wk)
  obtain ⟨G, hG⟩ := fixedPoint.2.2.2.2.2 C
  -- inserting a numeral in `Tr(x) → A` changes only the part `Tr(x)`
  have e : C.at_ (.num (numb G)) = .imp (trS Tr G) A := by
    have : (A.sub wk).at_ (.num (numb G)) = A := by
      rw [Fm.at_, Fm.sub_sub]
      conv_rhs => rw [← A.sub_var]
      congr 1; funext x; rcases x with x | x
      · exact x.elim
      · exact x.elim0
    rw [Fm.at_, imp_sub]
    exact congrArg (Fm.imp _) this
  exact ⟨G, of_pa pa (e ▸ hG)⟩

/-- `logic.self.no-truth-predicate.proof`. Let `T` contain the axioms of `PA`, and let `Tr(x)` be a
formula with at most the free variable `x` such that `T` proves `A ↔ Tr(⌜A⌝)` for every sentence
`A`. Then `T` proves every sentence. -/
theorem no_truth_predicate (pa : ∀ E, IsAxiom E → T E) (Tr : Fm Empty 1)
    (h : ∀ A : Fm Empty 0, Proves T (iff_ A (Tr.at_ (.num (numb A))))) (A : Fm Empty 0) :
    Proves T A := by
  obtain ⟨G, hG⟩ := step1 pa Tr A
  -- Step 2: `T` proves `G ↔ (G → A)`
  have h1 : Proves T (iff_ G (.imp G A)) := by
    refine (proves_iff pa _).2.2 fun J hJ => ?_
    have a := (proves_iff pa _).2.1 hG J hJ
    have b := (proves_iff pa _).2.1 (h G) J hJ
    rw [holds_iff, holds_imp] at a ⊢
    rw [holds_iff] at b
    exact a.trans (imp_congr b.symm Iff.rfl)
  -- if `G` were false, then `G → A` would be true, and so `G` would be true
  have h2 : Proves T G := by
    refine (proves_iff pa _).2.2 fun J hJ => ?_
    have a := (proves_iff pa _).2.1 h1 J hJ
    rw [holds_iff, holds_imp] at a
    by_contra n
    exact n (a.2 fun g => absurd g n)
  have h3 : Proves T (.imp G A) := by
    refine (proves_iff pa _).2.2 fun J hJ => ?_
    exact ((holds_iff _ _ _).1 ((proves_iff pa _).2.1 h1 J hJ)).1 ((proves_iff pa _).2.1 h2 J hJ)
  exact mp pa h3 h2

end Arche.Lessons.Next.N8Self.NoTruthPredicate
#print axioms Arche.Lessons.Next.N8Self.NoTruthPredicate.no_truth_predicate
