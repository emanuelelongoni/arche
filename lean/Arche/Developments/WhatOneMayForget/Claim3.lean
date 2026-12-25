import Arche.Lessons.First.W2Structures.OneClass
import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Field.Defs

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim3

/-!
Certificate for the claim `m3` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
list of the section "One heap that knows all the others".

A group is an algebra with the keys product, inverse and `e` (`groupAlg`), a ring with 1 has the
keys `0`, `1`, change of sign, `+` and product (`ringAlg`), and a vector space over `K` has the
keys `0`, change of sign, `+` and one key for each number of `K` (`modAlg`).
A congruence `Cong` is an equivalence relation that respects every key.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.Signatures (groupAlg GroupSym)
universe u v

section
variable {G : Type u} [Group G]

/-- A congruence on a group respects the product. -/
theorem group_mul (α : Cong (groupAlg G)) {a a' b b' : G} (h : α.rel a a') (k : α.rel b b') :
    α.rel (a * b : G) (a' * b' : G) :=
  α.respects GroupSym.mul ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)

/-- A congruence on a group respects the inverse. -/
theorem group_inv (α : Cong (groupAlg G)) {a a' : G} (h : α.rel a a') :
    α.rel (a⁻¹ : G) (a'⁻¹ : G) :=
  α.respects GroupSym.inv ![a] ![a'] (Fin.forall_fin_one.mpr h)

/-- The class of `e` is a normal subgroup. -/
def classSubgroup (α : Cong (groupAlg G)) : Subgroup G where
  carrier := {x : G | α.rel x (1 : G)}
  one_mem' := α.equiv.refl _
  mul_mem' {x y} hx hy := by simpa using group_mul α hx hy
  inv_mem' {x} hx := by simpa using group_inv α hx

theorem classSubgroup_normal (α : Cong (groupAlg G)) : (classSubgroup α).Normal where
  conj_mem x hx g := by
    have := group_mul α (group_mul α (α.equiv.refl g) hx) (α.equiv.refl (g⁻¹ : G))
    rwa [mul_one, mul_inv_cancel] at this

/-- A normal subgroup `N` gives the congruence `a⁻¹ b ∈ N`. -/
def ofNormal (N : Subgroup G) (hN : N.Normal) : Cong (groupAlg G) where
  rel (a b : G) := a⁻¹ * b ∈ N
  equiv := ⟨fun (a : G) => by simp, fun {a b : G} h => by simpa using N.inv_mem h,
    fun {a b c : G} h k => by simpa [mul_assoc] using N.mul_mem h k⟩
  respects
    | .mul, a, b, h => by
      have h0 := h (0 : Fin 2)
      have h1 := h (1 : Fin 2)
      let x : Fin 2 → G := a
      let y : Fin 2 → G := b
      change (x 0 * x 1)⁻¹ * (y 0 * y 1) ∈ N
      have h0' : (x 0)⁻¹ * y 0 ∈ N := h0
      have h1' : (x 1)⁻¹ * y 1 ∈ N := h1
      have := N.mul_mem h1' (hN.conj_mem _ h0' (y 1)⁻¹)
      simpa [mul_assoc] using this
    | .inv, a, b, h => by
      let x : Fin 1 → G := a
      let y : Fin 1 → G := b
      change ((x 0)⁻¹)⁻¹ * (y 0)⁻¹ ∈ N
      have h0 : (x 0)⁻¹ * y 0 ∈ N := h (0 : Fin 1)
      simpa [mul_assoc] using hN.conj_mem _ (N.inv_mem h0) (x 0)
    | .one, _, _, _ => by
      change (1 : G)⁻¹ * 1 ∈ N
      simp

theorem ofNormal_class (N : Subgroup G) (hN : N.Normal) :
    {x : G | (ofNormal N hN).rel x (1 : G)} = N := by
  ext x
  change x⁻¹ * 1 ∈ N ↔ x ∈ N
  rw [mul_one, N.inv_mem_iff]

end

/-- The claim `m3`. -/
theorem certificate :
    -- groups: the classes of `e` of congruences are exactly the normal subgroups
    (∀ (G : Type u) [Group G] (N : Set G),
      (∃ α : Cong (groupAlg G), {x : G | α.rel x (1 : G)} = N) ↔
        ∃ H : Subgroup G, H.Normal ∧ (H : Set G) = N) ∧
    -- rings with 1, not necessarily commutative: the classes of 0 are exactly the sets that contain
    -- 0, are closed under `+` and change of sign, and contain `r x` and `x r` with every `x`
    (∀ (R : Type u) [Ring R] (N : Set R),
      (∃ α : Cong (ringAlg R), {x : R | α.rel x (0 : R)} = N) ↔
        (0 : R) ∈ N ∧ (∀ x ∈ N, ∀ y ∈ N, x + y ∈ N) ∧ (∀ x ∈ N, -x ∈ N) ∧
          (∀ r, ∀ x ∈ N, r * x ∈ N) ∧ ∀ r, ∀ x ∈ N, x * r ∈ N) ∧
    -- vector spaces: the classes of 0 are exactly the subspaces
    (∀ (K : Type v) [Field K] (V : Type u) [AddCommGroup V] [Module K V] (N : Set V),
      (∃ α : Cong (modAlg K V), {x : V | α.rel x (0 : V)} = N) ↔
        ∃ U : Submodule K V, (U : Set V) = N) ∧
    -- a congruence on a ring with `1 ~ 0` relates all elements
    ∀ (R : Type u) [Ring R] (α : Cong (ringAlg R)), α.rel (1 : R) (0 : R) →
      ∀ a b : R, α.rel a b := by
  refine ⟨fun G _ N => ⟨?_, ?_⟩, fun R _ N => (ring_case N).trans
    ⟨fun h => ⟨h.zero, h.add, h.neg, h.left, h.right⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩,
    fun K _ V _ _ N => module_case N, fun R _ α h => ?_⟩
  · rintro ⟨α, rfl⟩
    exact ⟨classSubgroup α, classSubgroup_normal α, rfl⟩
  · rintro ⟨H, hH, rfl⟩
    exact ⟨ofNormal H hH, ofNormal_class H hH⟩
  · -- `r = r 1 ~ r 0 = 0`
    have key (r : R) : α.rel r (0 : R) := by
      have := (ring_class_isIdeal α).left r 1 h
      rwa [mul_one] at this
    exact fun a b => α.equiv.trans (key a) (α.equiv.symm (key b))

end Arche.Developments.WhatOneMayForget.Claim3
