import Arche.Lessons.First.W2Structures.Subdirect

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim4
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Subdirect
universe s v

/-!
Certificate for the claim `m4` of `dev.alg.structures.distributive.eight-cases`, stated in the pause on
the least congruence in the section "A pair that always goes first".

`eqCong A` is equality as a congruence on the algebra `A`, `inter S` is the intersection of a set `S`
of congruences, and `α ≤ β` means that `α` is contained in `β`.
-/

/-- Every family of congruences whose intersection is equality has equality as a member. -/
def SubdirectlyIrreducible {σ : Signature.{s}} (A : Alg.{s, v} σ) : Prop :=
  ∀ (I : Type v) (α : I → Cong A), (∀ a b, (∀ i, (α i).rel a b) ↔ a = b) →
    ∃ i, ∀ a b, (α i).rel a b ↔ a = b

lemma eq_iff {σ : Signature.{s}} {A : Alg.{s, v} σ} (α : Cong A) :
    α = eqCong A ↔ ∀ a b, α.rel a b ↔ a = b :=
  ⟨fun e _ _ => e ▸ Iff.rfl, fun h => cong_ext h⟩

/-- The definition with families agrees with the one with sets of congruences. -/
lemma irreducible_iff {σ : Signature.{s}} (A : Alg.{s, v} σ) :
    SubdirectlyIrreducible A ↔ Irreducible A := by
  rw [irreducible_iff_family]
  refine forall_congr' fun I => forall_congr' fun α => ?_
  rw [eq_iff]
  refine imp_congr (forall_congr' fun a => forall_congr' fun b => iff_congr ?_ Iff.rfl)
    (exists_congr fun i => (eq_iff _).symm)
  exact (Set.forall_mem_range (f := α) (p := fun β => β.rel a b)).symm

/-- The claim `m4`, for every algebra of every signature. -/
theorem certificate (σ : Signature.{s}) (A : Alg.{s, v} σ) :
    -- subdirectly irreducible if and only if there is a least one among the congruences other than
    -- equality
    (SubdirectlyIrreducible A ↔
      ∃ μ : Cong A, μ ≠ eqCong A ∧ ∀ β : Cong A, β ≠ eqCong A → μ ≤ β) ∧
    -- in this case the least one is the intersection of all congruences other than equality
    (SubdirectlyIrreducible A → inter {β : Cong A | β ≠ eqCong A} ≠ eqCong A) ∧
    -- if equality is the only congruence, there is at most one element
    ((∀ α : Cong A, α = eqCong A) → ∀ a b : A, a = b) ∧
    -- the intersection of the empty family is the relation that always holds
    (∀ a b : A, (inter (∅ : Set (Cong A))).rel a b) ∧
    -- an algebra with at most one element is not subdirectly irreducible
    ((∀ a b : A, a = b) → ¬ SubdirectlyIrreducible A) := by
  have all (a b : A) : (inter (∅ : Set (Cong A))).rel a b := fun _ h => h.elim
  refine ⟨(irreducible_iff A).trans (irreducible_iff_least A), fun h e => ?_, fun h a b => ?_, all,
    fun h k => not_irreducible_of_subsingleton A h ((irreducible_iff A).mp k)⟩
  · obtain ⟨α, hα, e'⟩ := (irreducible_iff A).mp h _ e
    exact hα e'
  · exact ((eq_iff _).mp (h (inter ∅)) a b).mp (all a b)

end Arche.Developments.EightCases.Claim4
