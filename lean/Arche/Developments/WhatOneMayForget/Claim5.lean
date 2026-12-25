import Arche.Lessons.First.W2Structures.OneClass
import Arche.Lessons.First.W2Structures.Signatures

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim5

/-!
Certificate for the claim `m5` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
section "Where no heap knows the others".

`x ⊓ c` is "x meet c" and `x ⊔ c` is "x join c". A congruence `Cong` is an equivalence relation that
respects every key. `GroupOps A` says that product, inverse and neutral element of a group are among
the keys of `A`; there may be others. The chain is `Fin 3` with the keys meet and join (`latAlg`),
and its congruence is taken from the lesson on the atom `alg.structures.false-one-class`.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.Signatures (groupAlg GroupSym)
universe s u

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
    -- in a lattice `x` and `x ⊓ c` are sent to the same element by `x ↦ x ⊓ c`; so if this map is
    -- injective, it moves nothing. The same with `⊔`
    (∀ (L : Type u) [Lattice L] (c : L),
      (∀ x : L, (x ⊓ c) ⊓ c = x ⊓ c) ∧
      (Function.Injective (fun x : L => x ⊓ c) → ∀ x, x ⊓ c = x) ∧
      (∀ x : L, (x ⊔ c) ⊔ c = x ⊔ c) ∧
      (Function.Injective (fun x : L => x ⊔ c) → ∀ x, x ⊔ c = x)) ∧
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
  refine ⟨fun L _ c => ⟨fun x => inf_right_idem x c, fun h x => h (inf_right_idem x c),
    fun x => sup_right_idem x c, fun h x => h (sup_right_idem x c)⟩, ?_, ?_,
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
