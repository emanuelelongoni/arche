import Arche.Lessons.Astra.LogicQuantifiers1.Shared
namespace Arche.Lessons.Astra.LogicQuantifiers1.Built
open Arche.Lessons.Astra.LogicQuantifiers1.Shared

variable {E : Type*}

def everyC (C A B : Set E) : Prop := A ∩ C ⊆ B
def someC (C A B : Set E) : Prop := A ∩ C ∩ B ≠ ∅

/-- The least class of relations containing the two families and closed under
the three Boolean operations. Its derivations are finite. -/
inductive Made : (Set E → Set E → Prop) → Prop where
  | every (C : Set E) : Made (everyC C)
  | some (C : Set E) : Made (someC C)
  | and {P Q} : Made P → Made Q → Made (fun A B => P A B ∧ Q A B)
  | or {P Q} : Made P → Made Q → Made (fun A B => P A B ∨ Q A B)
  | neg {P} : Made P → Made (fun A B => ¬ P A B)

lemma every_cons (C : Set E) : Conservative (everyC C) := by
  intro A B
  exact ⟨fun h _ hx => ⟨hx.1, h hx⟩, fun h _ hx => (h hx).2⟩

lemma some_cons (C : Set E) : Conservative (someC C) := by
  intro A B
  unfold someC
  rw [show A ∩ C ∩ (A ∩ B) = A ∩ C ∩ B by ext; simp; tauto]

lemma sound {Q : Set E → Set E → Prop} (h : Made Q) : Conservative Q := by
  induction h with
  | every C => exact every_cons C
  | some C => exact some_cons C
  | and _ _ i j => exact fun A B => and_congr (i A B) (j A B)
  | or _ _ i j => exact fun A B => or_congr (i A B) (j A B)
  | neg _ i => exact fun A B => not_congr (i A B)

lemma single (e : E) (A B : Set E) :
    (someC {e} A B ↔ e ∈ A ∩ B) ∧ (¬everyC {e} A B ↔ e ∈ A \ B) := by
  unfold someC everyC
  rw [Set.ne_empty_iff_nonempty]
  constructor
  · constructor
    · rintro ⟨x, ⟨ha, hxe⟩, hb⟩
      have : x = e := hxe
      subst x
      exact ⟨ha,hb⟩
    · exact fun h => ⟨e, ⟨h.1, rfl⟩, h.2⟩
  · constructor
    · intro h
      exact ⟨by by_contra hn; exact h (by rintro x ⟨hx,rfl⟩; contradiction),
        fun hb => h (by rintro x ⟨_,rfl⟩; exact hb)⟩
    · exact fun h he => h.2 (he ⟨h.1, rfl⟩)

lemma Made.replace {P Q : Set E → Set E → Prop} (h : Made P)
    (e : ∀ A B, P A B ↔ Q A B) : Made Q :=
  (show P = Q by funext A B; exact propext (e A B)) ▸ h

lemma Made.bit {P : Set E → Set E → Prop} (h : Made P) (b : Prop) :
    Made (fun A B => P A B ↔ b) := by
  by_cases hb : b
  · exact h.replace (by simp [hb])
  · exact h.neg.replace (by simp [hb])

private lemma finiteAnd {ι : Type*} (P : ι → Set E → Set E → Prop) (hp : ∀ i, Made (P i))
    {s : Set ι} (hs : s.Finite) : Made (fun A B => ∀ i ∈ s, P i A B) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (Made.every ∅).replace (by simp [everyC])
  | @insert i s _ _ ih => exact ((hp i).and ih).replace (by simp)

private lemma finiteOr {ι : Type*} (P : ι → Set E → Set E → Prop) (hp : ∀ i, Made (P i))
    {s : Set ι} (hs : s.Finite) : Made (fun A B => ∃ i ∈ s, P i A B) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (Made.some ∅).replace (by simp [someC])
  | @insert i s _ _ ih => exact ((hp i).or ih).replace (by simp)

def test (U V A B : Set E) : Prop := A \ B = U ∧ A ∩ B = V

lemma test_made [Finite E] (U V : Set E) : Made (test U V) := by
  have hm (e : E) := (((Made.every {e}).neg.bit (e ∈ U)).and
    ((Made.some {e}).bit (e ∈ V)))
  apply (finiteAnd _ hm (Set.finite_univ)).replace
  intro A B
  simp only [Set.mem_univ, true_implies, test, (single _ A B).1, (single _ A B).2,
    forall_and, Set.ext_iff]

theorem built [Finite E] (Q : Set E → Set E → Prop) : Conservative Q ↔ Made Q := by
  refine ⟨fun h => ?_, sound⟩
  let R := fun U V => Q (U ∪ V) V
  have regions (A B : Set E) : Q A B ↔ R (A \ B) (A ∩ B) := by
    have eq : (A \ B) ∪ (A ∩ B) = A := by ext; simp
    unfold R
    rw [eq]
    exact h A B
  let cases : Set (Set E × Set E) := {p | Disjoint p.1 p.2 ∧ R p.1 p.2}
  apply (finiteOr (fun p : Set E × Set E => test p.1 p.2)
    (fun p => test_made _ _) cases.toFinite).replace
  intro A B
  rw [regions A B]
  constructor
  · rintro ⟨⟨U,V⟩, ⟨_, hR⟩, (hu : A \ B = U), (hv : A ∩ B = V)⟩
    rw [hu,hv]
    exact hR
  · intro hr
    exact ⟨(A \ B, A ∩ B), ⟨Set.disjoint_left.mpr fun _ ha hb => ha.2 hb.2, hr⟩, rfl, rfl⟩


end Arche.Lessons.Astra.LogicQuantifiers1.Built
