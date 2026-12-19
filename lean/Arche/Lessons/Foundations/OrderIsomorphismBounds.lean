import Arche.Lessons.Foundations.SubgroupLattice

set_option autoImplicit false

namespace Arche.Lessons.Foundations.OrderIsomorphismBounds

universe u v

/-- grp.foundations.lattice, used in consequences for pairs. -/
def IsLatticeOrder (P : Type u) [PartialOrder P] : Prop :=
  Nonempty P ∧ ∀ a b : P, (∃ j, IsLUB {a, b} j) ∧ ∃ m, IsGLB {a, b} m

/-- grp.foundations.lattice, used in consequences for arbitrary subsets. -/
def IsCompleteLatticeOrder (P : Type u) [PartialOrder P] : Prop :=
  Nonempty P ∧ ∀ S : Set P, (∃ j, IsLUB S j) ∧ ∃ m, IsGLB S m

section Posets

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
variable (f : P ≃o Q) (S : Set P)

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, upper-bound. -/
lemma upper_bound {s : P} (hs : IsLUB S s) : f s ∈ upperBounds (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  exact f.monotone (hs.1 hx)

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, rival. -/
lemma rival {s : P} (hs : IsLUB S s) : IsLUB (f '' S) (f s) := by
  refine ⟨upper_bound f S hs, ?_⟩
  intro u hu
  obtain ⟨t, rfl⟩ := f.surjective u
  have ht : t ∈ upperBounds S := by
    intro x hx
    exact f.le_iff_le.mp (hu ⟨x, hx, rfl⟩)
  exact f.monotone (hs.2 ht)

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, converse. -/
lemma converse {w : Q} (hw : IsLUB (f '' S) w) : IsLUB S (f.symm w) := by
  have back := rival f.symm (f '' S) hw
  rw [Set.image_image, show (fun x => f.symm (f x)) = id from
    funext f.symm_apply_apply, Set.image_id] at back
  exact back

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, meets. -/
lemma meets :
    (∀ m, IsGLB S m → IsGLB (f '' S) (f m)) ∧
    (∀ w, IsGLB (f '' S) w → IsGLB S (f.symm w)) :=
  ⟨fun m hm => rival f.dual S (s := m) hm,
   fun w hw => converse f.dual S (w := w) hw⟩

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, consequences for pairs. -/
lemma lattice_transport (f : P ≃o Q) (hp : IsLatticeOrder P) : IsLatticeOrder Q := by
  refine ⟨hp.1.map f, ?_⟩
  intro c d
  obtain ⟨a, rfl⟩ := f.surjective c
  obtain ⟨b, rfl⟩ := f.surjective d
  obtain ⟨⟨j, hj⟩, ⟨m, hm⟩⟩ := hp.2 a b
  rw [← Set.image_pair]
  exact ⟨⟨f j, rival f _ hj⟩, ⟨f m, (meets f _).1 m hm⟩⟩

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, consequences for all subsets. -/
lemma complete_transport (f : P ≃o Q) (hp : IsCompleteLatticeOrder P) : IsCompleteLatticeOrder Q := by
  refine ⟨hp.1.map f, ?_⟩
  intro T
  obtain ⟨⟨j, hj⟩, ⟨m, hm⟩⟩ := hp.2 (f ⁻¹' T)
  rw [← Set.image_preimage_eq T f.surjective]
  exact ⟨⟨f j, rival f _ hj⟩, ⟨f m, (meets f _).1 m hm⟩⟩

/-- grp.foundations.order-isomorphism-preserves-bounds, upper-bound through consequences. -/
theorem carries_bounds (f : P ≃o Q) :
    (∀ S : Set P,
      ((∃ j, IsLUB S j) ↔ ∃ j, IsLUB (f '' S) j) ∧
      (∀ j w, IsLUB S j → IsLUB (f '' S) w → f j = w) ∧
      ((∃ m, IsGLB S m) ↔ ∃ m, IsGLB (f '' S) m) ∧
      (∀ m w, IsGLB S m → IsGLB (f '' S) w → f m = w)) ∧
    (IsLatticeOrder P → IsLatticeOrder Q ∧ ∀ a b : P,
      (∀ j w, IsLUB {a, b} j → IsLUB {f a, f b} w → f j = w) ∧
      (∀ m w, IsGLB {a, b} m → IsGLB {f a, f b} w → f m = w)) ∧
    (IsCompleteLatticeOrder P → IsCompleteLatticeOrder Q) := by
  refine ⟨?_, ?_, complete_transport f⟩
  · intro S
    refine ⟨⟨?_, ?_⟩, fun j _ hj hw => (rival f S hj).unique hw,
      ⟨?_, ?_⟩, fun m _ hm hw => ((meets f S).1 m hm).unique hw⟩
    · rintro ⟨j, hj⟩
      exact ⟨f j, rival f S hj⟩
    · rintro ⟨w, hw⟩
      exact ⟨f.symm w, converse f S hw⟩
    · rintro ⟨m, hm⟩
      exact ⟨f m, (meets f S).1 m hm⟩
    · rintro ⟨w, hw⟩
      exact ⟨f.symm w, (meets f S).2 w hw⟩
  · intro hp
    refine ⟨lattice_transport f hp, ?_⟩
    intro a b
    rw [← Set.image_pair]
    exact ⟨fun _ _ hj hw => (rival f _ hj).unique hw,
      fun m _ hm hw => ((meets f _).1 m hm).unique hw⟩

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, closing paragraph applying rival and meets to the empty set. -/
theorem empty_set :
    (∀ a : P, IsLeast Set.univ a → IsLeast Set.univ (f a)) ∧
    (∀ a : P, IsGreatest Set.univ a → IsGreatest Set.univ (f a)) := by
  constructor
  · intro a ha
    have h : IsLUB (∅ : Set P) a := by
      rw [IsLUB, upperBounds_empty]
      exact ha
    have image := rival f ∅ h
    rw [Set.image_empty, IsLUB, upperBounds_empty] at image
    exact image
  · intro a ha
    have h : IsGLB (∅ : Set P) a := by
      rw [IsGLB, lowerBounds_empty]
      exact ha
    have image := (meets f ∅).1 a h
    rw [Set.image_empty, IsGLB, lowerBounds_empty] at image
    exact image

end Posets

/-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound, rival and meets applied to a family’s range. -/
theorem family {P : Type u} {Q : Type v} [Lattice P] [Lattice Q]
    (f : P ≃o Q) {ι : Sort*} (h : ι → P) :
    (∀ m, IsGLB (Set.range h) m → IsGLB (Set.range fun i => f (h i)) (f m)) ∧
    (∀ j, IsLUB (Set.range h) j → IsLUB (Set.range fun i => f (h i)) (f j)) := by
  have e : f '' Set.range h = Set.range (fun i => f (h i)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨h i, ⟨i, rfl⟩, rfl⟩
  rw [← e]
  exact ⟨(meets f _).1, fun _ hj => rival f _ hj⟩

end Arche.Lessons.Foundations.OrderIsomorphismBounds
