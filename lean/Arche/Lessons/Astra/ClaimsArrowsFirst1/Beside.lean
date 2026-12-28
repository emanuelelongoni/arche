import Mathlib

open SimpleGraph Sum

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Beside
set_option autoImplicit false

variable {X Y Z : Type*}

/-- Follow the bijection again whenever the common summand is reached.
Keeping both ends as sums makes reversing a chain possible. -/
inductive Chain (e : X ⊕ Z ≃ Y ⊕ Z) : X ⊕ Z → Y ⊕ Z → Prop
  | one {a b} : e a = b → Chain e a b
  | more {a b z} : e a = inr z → Chain e (inr z) b → Chain e a b

variable {e : X ⊕ Z ≃ Y ⊕ Z} {a : X ⊕ Z} {b : Y ⊕ Z}

lemma Chain.snoc {z : Z} (h : Chain e a (inr z)) (hb : e (inr z) = b) : Chain e a b := by
  generalize he : (inr z : Y ⊕ Z) = c at h
  induction h with
  | one ha => exact .more (ha.trans he.symm) (.one hb)
  | more ha _ ih => exact .more ha (ih he)

lemma Chain.reverse (h : Chain e a b) : Chain e.symm b a := by
  induction h with
  | one ha => exact .one (e.symm_apply_eq.mpr ha.symm)
  | more ha _ ih => exact ih.snoc (e.symm_apply_eq.mpr ha.symm)

lemma unique {x y : Y} (h : Chain e a (inl x)) (h' : Chain e a (inl y)) : x = y := by
  generalize he : (inl x : Y ⊕ Z) = c at h
  induction h with
  | one ha =>
    have ha := ha.trans he.symm
    cases h' with
    | one hb => exact Sum.inl.inj (ha.symm.trans hb)
    | more hb _ => cases ha.symm.trans hb
  | more ha _ ih =>
    cases h' with
    | one hb => cases ha.symm.trans hb
    | more hb h =>
      have hz := Sum.inr.inj (ha.symm.trans hb)
      subst_vars
      exact ih h rfl

/-- A non-exiting chain would enter the finite set of non-exiting points
in Z. The bijection already maps that set onto itself. -/
lemma exits [Finite Z] (e : X ⊕ Z ≃ Y ⊕ Z) (x : X) :
    ∃ y : Y, Chain e (inl x) (inl y) := by
  let bad (a : X ⊕ Z) := ¬ ∃ y : Y, Chain e a (inl y)
  let B := {z : Z // bad (inr z)}
  have next (a : X ⊕ Z) (ha : bad a) : ∃ z : B, e a = inr z.val := by
    cases h : e a with
    | inl y => exact False.elim (ha ⟨y,.one h⟩)
    | inr z =>
      refine ⟨⟨z,?_⟩,rfl⟩
      rintro ⟨y,hy⟩
      exact ha ⟨y,.more h hy⟩
  choose f hf using fun z : B => next (inr z.val) z.property
  have hi : Function.Injective f := by
    intro z w h
    exact Subtype.ext (Sum.inr.inj (e.injective ((hf z).trans (by rw [h,← hf w]))))
  by_contra h
  obtain ⟨z,hz⟩ := next (inl x) h
  obtain ⟨w,rfl⟩ := Finite.surjective_of_injective hi z
  cases e.injective (hz.trans (hf w).symm)


variable {G : SimpleGraph X} {H : SimpleGraph Y} {K : SimpleGraph Z}

/-- Adjacent vertices must stay on the same side at each step. -/
lemma follow (i : (G ⊕g K) ≃g (H ⊕g K)) {a a' : X ⊕ Z} {x y : Y}
    (h : Chain i.toEquiv a (inl x)) (h' : Chain i.toEquiv a' (inl y))
    (ha : (G ⊕g K).Adj a a') : H.Adj x y := by
  generalize he : (inl x : Y ⊕ Z) = c at h
  induction h generalizing a' with
  | one h1 =>
    have hb : (H ⊕g K).Adj (inl x) (i.toEquiv a') :=
      (h1.trans he.symm) ▸ i.map_rel_iff.mpr ha
    cases h' with
    | one h2 => rw [h2] at hb; exact hb
    | more h2 _ => rw [h2] at hb; simp at hb
  | @more a b z h1 _ ih =>
    have hb : (H ⊕g K).Adj (i.toEquiv a) (i.toEquiv a') := i.map_rel_iff.mpr ha
    rw [h1] at hb
    cases h' with
    | one h2 => rw [h2] at hb; simp at hb
    | more h2 tail =>
      rw [h2] at hb
      exact ih tail hb he

theorem beside [Finite Z] (i : (G ⊕g K) ≃g (H ⊕g K)) : Nonempty (G ≃g H) := by
  choose f hf using exits i.toEquiv
  choose g hg using exits i.symm.toEquiv
  let e : X ≃ Y := ⟨f,g,fun x => unique (hg (f x)) (hf x).reverse,
    fun y => unique (hf (g y)) (hg y).reverse⟩
  refine ⟨⟨e,?_⟩⟩
  intro x y
  exact ⟨fun h => follow i.symm (hf x).reverse (hf y).reverse h,follow i (hf x) (hf y)⟩

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Beside
