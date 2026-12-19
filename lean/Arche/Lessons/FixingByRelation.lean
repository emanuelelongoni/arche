import Arche.Lessons.Fixing

namespace Arche.Lessons.FixingByRelation
open IntermediateField
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- fld.fixing.reverse.proof-relation, step 1. Exchange the two element tests. -/
lemma relation (K : IntermediateField k E) (J : Subgroup (E ≃ₐ[k] E)) :
    K ≤ fixedField J ↔ J ≤ K.fixingSubgroup := by
  constructor
  · intro h σ hs
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      (mem_fixedField_iff _ _).mp (h hx) σ hs
  · intro h x hx
    exact (mem_fixedField_iff _ _).mpr fun σ hs =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp (h hs) x hx

section
variable {A B : Type*} [Preorder A] [Preorder B] {f : B → A} {g : A → B}

/-- fld.fixing.reverse.proof-relation, step 2 at Fix(J). -/
lemma roundTripB (r : ∀ a b, a ≤ f b ↔ b ≤ g a) (b : B) : b ≤ g (f b) :=
  (r _ _).mp le_rfl

/-- fld.fixing.reverse.proof-relation, step 2 at H(K). -/
lemma roundTripA (r : ∀ a b, a ≤ f b ↔ b ≤ g a) (a : A) : a ≤ f (g a) :=
  (r _ _).mpr le_rfl

/-- fld.fixing.reverse.proof-relation, steps 3 and 4 by transitivity. -/
lemma antitone_of_relation (r : ∀ a b, a ≤ f b ↔ b ≤ g a) : Antitone f ∧ Antitone g := by
  have subgroup : Antitone f := fun {_ j} h => (r _ _).mpr (h.trans (roundTripB r j))
  have field : Antitone g := fun {_ l} h => (r _ _).mp (h.trans (roundTripA r l))
  exact ⟨subgroup, field⟩
end

/-- fld.fixing.reverse.proof-relation, steps 1–4 for arbitrary extensions. -/
theorem reversal_from_relation (k E : Type*) [Field k] [Field E] [Algebra k E] :
    (∀ (K : IntermediateField k E) (J : Subgroup (E ≃ₐ[k] E)),
      K ≤ fixedField J ↔ J ≤ K.fixingSubgroup) ∧
    (∀ J : Subgroup (E ≃ₐ[k] E), J ≤ (fixedField J).fixingSubgroup) ∧
    (∀ K : IntermediateField k E, K ≤ fixedField K.fixingSubgroup) ∧
    Antitone (@fixedField k _ E _ _) ∧ Antitone (@fixingSubgroup k _ E _ _) := by
  have r := relation (k := k) (E := E)
  exact ⟨r, roundTripB r, roundTripA r, antitone_of_relation r⟩

end Arche.Lessons.FixingByRelation
