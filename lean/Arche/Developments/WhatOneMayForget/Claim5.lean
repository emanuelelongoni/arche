import Arche.Lessons.First.W2Structures.OneClass
import Arche.Lessons.First.W2Structures.Signatures

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim5

/-!
Certificate for the claim `m5` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
section "Where the heap of zero knows too little".

`x ⊓ c` is "x meet c" and `x ⊔ c` is "x join c". An `Expr L` is an expression built with meet and join
from one variable `x` and fixed elements of `L`; `eval p x` is its value at `x`. A congruence
`Cong` is an equivalence relation that respects every key. `GroupOps A` says that product, inverse and
neutral element of a group are among
the keys of `A`; there may be others. The chain is `Fin 3` with the keys meet and join (`latAlg`),
and its congruence is taken from the lesson on the atom `alg.structures.false-one-class`.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.Signatures (groupAlg GroupSym)
universe s u

/-- The expressions built with meet and join from a variable and fixed elements of `L`. -/
inductive Expr (L : Type u) : Type u
  | var : Expr L
  | const (c : L) : Expr L
  | meet (p q : Expr L) : Expr L
  | join (p q : Expr L) : Expr L

/-- The value of an expression when the variable is `x`. -/
def eval {L : Type u} [Lattice L] : Expr L → L → L
  | .var, x => x
  | .const c, _ => c
  | .meet p q, x => eval p x ⊓ eval q x
  | .join p q, x => eval p x ⊔ eval q x

/-- Every such expression keeps the order. -/
theorem eval_mono {L : Type u} [Lattice L] (p : Expr L) {x y : L} (h : x ≤ y) :
    eval p x ≤ eval p y := by
  induction p with
  | var => exact h
  | const c => exact le_refl c
  | meet p q hp hq => exact inf_le_inf hp hq
  | join p q hp hq => exact sup_le_sup hp hq

/-- If `o` is a least element and an expression takes `a` to `o`, it takes `o` to `o`. -/
theorem eval_least {L : Type u} [Lattice L] {o : L} (ho : ∀ z, o ≤ z) (p : Expr L) {a : L}
    (h : eval p a = o) : eval p o = o :=
  le_antisymm ((eval_mono p (ho a)).trans_eq h) (ho _)

/-- A plain group, with the three keys product, inverse and `e`, is a case of `GroupOps`. -/
theorem groupOps_group (G : Type u) [i : Group G] : @GroupOps _ (groupAlg G) i :=
  @GroupOps.mk _ (groupAlg G) i ⟨GroupSym.mul, rfl, fun _ => rfl⟩ ⟨GroupSym.inv, rfl, fun _ => rfl⟩
    ⟨GroupSym.one, rfl, fun _ => rfl⟩

/-- If a congruence on an algebra with a group among its keys relates `a` to `b ≠ a`, then it
relates each `x` to `x a⁻¹ b`, which is not `x`. -/
theorem moved {σ : Signature.{s}} {A : Alg.{s,u} σ} [Group A] (hA : GroupOps A) (α : Cong A)
    {a b : A} (hab : a ≠ b) (h : α.rel a b) (x : A) : ∃ y, y ≠ x ∧ α.rel x y := by
  refine ⟨x * (a⁻¹ * b), fun e => hab ?_, ?_⟩
  · exact inv_mul_eq_one.mp (mul_eq_left.mp e)
  · rw [rel_iff hA, inv_mul_cancel_left]
    exact (rel_iff hA α a b).mp h

/-- The claim `m5`. -/
theorem certificate :
    -- in a lattice, whatever is built from `x` and fixed elements with meet and join keeps the order
    (∀ (L : Type u) [Lattice L] (p : Expr L) (x y : L), x ≤ y → eval p x ≤ eval p y) ∧
    -- if `o` is a least element and such an expression takes `a` to `o`, then it takes `o` to `o` too;
    -- so if `a ≠ o`, it is not injective
    (∀ (L : Type u) [Lattice L] (o : L), (∀ z, o ≤ z) → ∀ (p : Expr L) (a : L), eval p a = o →
      eval p o = o ∧ (a ≠ o → ¬ Function.Injective (eval p))) ∧
    -- in a group: if a congruence relates two different elements, every element is related to some
    -- other one
    (∀ (G : Type u) [Group G] (α : Cong (groupAlg G)), (∃ a b : G, a ≠ b ∧ α.rel a b) →
      ∀ x : G, ∃ y : G, y ≠ x ∧ α.rel x y) ∧
    -- the same in every algebra whose keys include those of a group
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) [Group A], GroupOps A → ∀ α : Cong A,
      (∃ a b : A, a ≠ b ∧ α.rel a b) → ∀ x : A, ∃ y : A, y ≠ x ∧ α.rel x y) ∧
    -- the chain `0 < 1 < 2`
    ∃ α : Cong (latAlg (Fin 3)),
      {b : Fin 3 | α.rel (0 : Fin 3) b} = {0} ∧ {b : Fin 3 | α.rel (1 : Fin 3) b} = {1, 2} ∧
      {b : Fin 3 | α.rel (2 : Fin 3) b} = {1, 2} ∧
      α.rel (1 : Fin 3) (2 : Fin 3) ∧ ¬ ∃ y : Fin 3, y ≠ 0 ∧ α.rel (0 : Fin 3) y := by
  refine ⟨fun L _ p x y h => eval_mono p h, fun L _ o ho p a h => ⟨eval_least ho p h,
    fun hne hinj => hne (hinj (h.trans (eval_least ho p h).symm))⟩, ?_, ?_,
    glueCong, class_zero, class_one, class_one, rfl, ?_⟩
  · rintro G i α ⟨a, b, hab, h⟩ x
    exact @moved _ (groupAlg G) i (groupOps_group G) α a b hab h x
  · rintro σ A _ hA α ⟨a, b, hab, h⟩ x
    exact moved hA α hab h x
  · rintro ⟨y, hy, h⟩
    have : y ∈ {b : Fin 3 | glueCong.rel (0 : Fin 3) b} := h
    rw [class_zero] at this
    exact hy this

end Arche.Developments.WhatOneMayForget.Claim5
