import Arche.Lessons.Quivers.Shared

/-! The quadratic form of a quiver, the dimension vector of a representation, and the comparison of
the form with the one of a part of the quiver. The form does not depend on the directions of the
arrows, so a `Quiv I A` also serves as a finite graph in which loops and several edges between two
vertices are admitted. -/

namespace Arche.Lessons.Quivers

open Finset

universe u
variable {K : Type u} [Field K] {I A : Type} [Fintype I] [Fintype A] {R : Type*} [CommRing R]

/-- The quadratic form `∑ xᵢ² - ∑ xᵢ xⱼ`, where the second sum is over all arrows. -/
def form (Q : Quiv I A) (x : I → R) : R := ∑ i, x i ^ 2 - ∑ a, x (Q.src a) * x (Q.tgt a)

/-- The form does not depend on the directions of the arrows. -/
lemma form_turn {Q Q' : Quiv I A} (h : ∀ a, (Q'.src a = Q.src a ∧ Q'.tgt a = Q.tgt a) ∨
    (Q'.src a = Q.tgt a ∧ Q'.tgt a = Q.src a)) (x : I → R) : form Q' x = form Q x := by
  unfold form
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact mul_comm _ _

/-- Any two vertices are joined by a walk along the arrows in both directions, and there is a
vertex. -/
def Quiv.Connected {I A : Type} (Q : Quiv I A) : Prop :=
  Nonempty I ∧ ∀ i j, Relation.EqvGen (fun i j => ∃ a, Q.src a = i ∧ Q.tgt a = j) i j

lemma Quiv.Connected.eq_univ {I A : Type} {Q : Quiv I A} (h : Q.Connected) (P : I → Prop) {i : I}
    (hi : P i) (hP : ∀ a, P (Q.src a) ↔ P (Q.tgt a)) (j : I) : P j := by
  have key : ∀ i j, Relation.EqvGen (fun i j => ∃ a, Q.src a = i ∧ Q.tgt a = j) i j →
      (P i ↔ P j) := by
    intro i j h
    induction h with
    | rel i j h => obtain ⟨a, rfl, rfl⟩ := h; exact hP a
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  exact (key i j (h.2 i j)).1 hi

/-- The vector of the dimensions. -/
noncomputable def Rep.dimv {Q : Quiv I A} (V : Rep K Q) (i : I) : ℤ := Module.finrank K (V.obj i)

omit [Fintype I] [Fintype A] in
lemma Rep.Iso.dimv {Q : Quiv I A} {V W : Rep K Q} (h : V.Iso W) : V.dimv = W.dimv := by
  obtain ⟨e, -⟩ := h
  exact funext fun i => congrArg Nat.cast (e i).finrank_eq

omit [Fintype I] [Fintype A] in
lemma Rep.isZero_iff {Q : Quiv I A} {V : Rep K Q} : V.IsZero ↔ V.dimv = 0 := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Module.finrank_zero_iff (R := K)]
  exact Nat.cast_eq_zero.symm

section Order
variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The vector of the absolute values has no larger form. -/
lemma form_abs_le (Q : Quiv I A) (x : I → R) : form Q (fun i => |x i|) ≤ form Q x := by
  unfold form
  simp only [sq_abs, ← abs_mul]
  exact sub_le_sub_left (sum_le_sum fun a _ => le_abs_self _) _

/-- A part of the graph: vertices and edges are removed, and `0` is put at the missing vertices.
The part is given by injective maps `φ` and `η`. -/
lemma form_part_le {I' A' : Type} [Fintype I'] [Fintype A'] (Q : Quiv I A) (Q' : Quiv I' A')
    {φ : I' → I} {η : A' → A} (hφ : Function.Injective φ) (hη : Function.Injective η)
    (h : ∀ a, (Q.src (η a) = φ (Q'.src a) ∧ Q.tgt (η a) = φ (Q'.tgt a)) ∨
      (Q.src (η a) = φ (Q'.tgt a) ∧ Q.tgt (η a) = φ (Q'.src a)))
    (x : I' → R) (hx : ∀ i, 0 ≤ x i) :
    form Q (Function.extend φ x 0) ≤ form Q' x := by
  classical
  have h0 : ∀ i, 0 ≤ Function.extend φ x 0 i := by
    intro i
    by_cases hi : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := hi; rw [hφ.extend_apply]; exact hx j
    · rw [Function.extend_apply' _ _ _ hi]; exact le_rfl
  unfold form
  refine sub_le_sub (le_of_eq ?_) ?_
  · refine (Fintype.sum_of_injective φ hφ _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hi]; simp
    · rw [hφ.extend_apply]
  · have e : ∀ a, x (Q'.src a) * x (Q'.tgt a) =
        Function.extend φ x 0 (Q.src (η a)) * Function.extend φ x 0 (Q.tgt (η a)) := by
      intro a
      rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hφ.extend_apply, hφ.extend_apply]
      exact mul_comm _ _
    rw [sum_congr rfl fun a _ => e a,
      ← sum_image (s := univ) (g := η)
        (f := fun a => Function.extend φ x 0 (Q.src a) * Function.extend φ x 0 (Q.tgt a))
        hη.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => mul_nonneg (h0 _) (h0 _)

end Order

end Arche.Lessons.Quivers
