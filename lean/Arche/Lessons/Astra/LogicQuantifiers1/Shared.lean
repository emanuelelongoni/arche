import Mathlib

namespace Arche.Lessons.Astra.LogicQuantifiers1.Shared

abbrev Pair (E : Type*) := {p : Set E × Set E // Disjoint p.1 p.2}

variable {E : Type*}

def Conservative (Q : Set E → Set E → Prop) : Prop := ∀ A B, Q A B ↔ Q A (A ∩ B)

def parts (A B : Set E) : Pair E :=
  ⟨(A \ B, A ∩ B), Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2⟩

def readOff (Q : Set E → Set E → Prop) (p : Pair E) : Prop :=
  Q (p.val.1 ∪ p.val.2) p.val.2

def fromParts (R : Pair E → Prop) (A B : Set E) := R (parts A B)

lemma stable (R : Pair E → Prop) : Conservative (fromParts R) := by
  intro A B
  have h : parts A B = parts A (A ∩ B) := by
    apply Subtype.ext
    apply Prod.ext
    · change A \ B = A \ (A ∩ B)
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    · change A ∩ B = A ∩ (A ∩ B)
      ext x
      simp
  unfold fromParts
  rw [h]

lemma reconstruct (p : Pair E) : parts (p.val.1 ∪ p.val.2) p.val.2 = p := by
  rcases p with ⟨⟨U,V⟩,h⟩
  have hd : Disjoint U V := h
  apply Subtype.ext
  apply Prod.ext
  · change (U ∪ V) \ V = U
    ext x
    exact ⟨fun hx => hx.1.resolve_right hx.2, fun hx =>
      ⟨Or.inl hx, Set.disjoint_left.mp hd hx⟩⟩
  · change (U ∪ V) ∩ V = V
    exact Set.inter_eq_self_of_subset_right Set.subset_union_right

lemma recover (Q : Set E → Set E → Prop)
    (h : ∀ A B B' : Set E, A ∩ B = A ∩ B' → (Q A B ↔ Q A B')) :
    fromParts (readOff Q) = Q := by
  funext A B
  apply propext
  change Q ((A \ B) ∪ (A ∩ B)) (A ∩ B) ↔ Q A B
  rw [Set.sdiff_union_inter]
  apply h
  ext x
  simp

lemma common (Q : Set E → Set E → Prop) (h : Conservative Q)
    (A B B' : Set E) (e : A ∩ B = A ∩ B') : Q A B ↔ Q A B' := by
  rw [h A B, h A B', e]

lemma read_back (R : Pair E → Prop) : readOff (fromParts R) = R := by
  funext p
  unfold readOff fromParts
  rw [reconstruct]

def equiv (E : Type*) : {Q : Set E → Set E → Prop // Conservative Q} ≃ (Pair E → Prop) where
  toFun q := readOff q.val
  invFun R := ⟨fromParts R, stable R⟩
  left_inv q := Subtype.ext (recover q.val (common _ q.property))
  right_inv := read_back

end Arche.Lessons.Astra.LogicQuantifiers1.Shared
