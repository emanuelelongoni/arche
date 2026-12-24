import Arche.Lessons.Rings.Splitting
import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Ring.Prod

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Shared
open Arche.RingSplitting

/-!
What the claims of `dev.ring.splitting.idempotent.one-element` have in common.

The rings have a `1` and need not be commutative. `Arche.RingSplitting.part e` is the set `Re` of the
products `r * e`, as a left ideal, and `Arche.RingSplitting.Central e` says that `e` commutes with every
element. An ideal in the sense of the text is an `Ideal R` with `IsTwoSided`.
-/

universe u v w

/-- `R = I ⊕ J`, as the text defines it: every element is the sum of one element of `I` and one of
`J`, in only one way. This is Mathlib's `IsComplement`: the map `(x, y) ↦ x + y` from `I × J` to `R`
is bijective. -/
abbrev DirectSum {R : Type u} [AddGroup R] (I J : Set R) : Prop := AddSubgroup.IsComplement I J

theorem directSum_iff {R : Type u} [AddGroup R] (I J : Set R) :
    DirectSum I J ↔ ∀ r : R, ∃! p : I × J, (p.1 : R) + p.2 = r :=
  AddSubgroup.isComplement_iff_existsUnique

/-- The same said with the zero element: all sums occur, and only `0` lies in both ideals. -/
theorem directSum_iff_split {R : Type u} [Ring R] (I J : Ideal R) :
    DirectSum (I : Set R) (J : Set R) ↔ Split I J := by
  constructor
  · intro h
    constructor
    · intro r
      obtain ⟨p, hp⟩ := h.2 r
      exact ⟨p.1, p.1.2, p.2, p.2.2, hp⟩
    · intro z hI hJ
      have eq := @h.1 (⟨z, hI⟩, ⟨0, J.zero_mem⟩) (⟨0, I.zero_mem⟩, ⟨z, hJ⟩)
        ((add_zero z).trans (zero_add z).symm)
      exact congrArg Subtype.val (Prod.mk.inj eq).1
  · intro s
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
      have h' : x + y = x' + y' := h
      have d : x - x' = y' - y := by
        rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
      have hz := s.2 (x - x') (I.sub_mem hx hx') (d ▸ J.sub_mem hy' hy)
      have ex : x = x' := sub_eq_zero.mp hz
      have ey : y' = y := sub_eq_zero.mp (d.symm.trans hz)
      subst ex ey
      rfl
    · intro r
      obtain ⟨x, hx, y, hy, h⟩ := s.1 r
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h⟩

/-- An element that an isomorphism sends to `(1, 0)` is a central idempotent, because `(1, 0)` is. -/
theorem central_of_left {R : Type u} [Ring R] {A : Type v} {B : Type w} [Ring A] [Ring B]
    (φ : R ≃+* A × B) {e : R} (he : φ e = (1, 0)) : e * e = e ∧ Central e := by
  refine ⟨φ.injective ?_, fun r => φ.injective ?_⟩
  · rw [map_mul, he, Prod.mk_mul_mk, one_mul, zero_mul]
  · rw [map_mul, map_mul, he]
    exact Prod.ext ((one_mul _).trans (mul_one _).symm) ((zero_mul _).trans (mul_zero _).symm)

/-- The same for `(0, 1)`. -/
theorem central_of_right {R : Type u} [Ring R] {A : Type v} {B : Type w} [Ring A] [Ring B]
    (φ : R ≃+* A × B) {e : R} (he : φ e = (0, 1)) : e * e = e ∧ Central e :=
  central_of_left (φ.trans RingEquiv.prodComm) (congrArg Prod.swap he)

/-- In a product of two nonzero rings the element that goes to `(1, 0)` is a central idempotent
other than `0` and `1`. -/
theorem of_product {R : Type u} [Ring R] {A : Type v} {B : Type w} [Ring A] [Ring B]
    [Nontrivial A] [Nontrivial B] (φ : R ≃+* A × B) :
    ∃ e : R, e * e = e ∧ Central e ∧ e ≠ 0 ∧ e ≠ 1 := by
  have he : φ (φ.symm (1, 0)) = (1, 0) := φ.apply_symm_apply _
  obtain ⟨ee, ce⟩ := central_of_left φ he
  refine ⟨φ.symm (1, 0), ee, ce, fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at he
    exact zero_ne_one (congrArg Prod.fst he)
  · rw [h, map_one] at he
    exact one_ne_zero (congrArg Prod.snd he)

/-- A ring whose only central idempotents are `0` and `1` is not a product of two nonzero rings. -/
theorem no_product {R : Type u} [Ring R] (h : ∀ e : R, e * e = e → Central e → e = 0 ∨ e = 1)
    (A : Type v) (B : Type w) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    IsEmpty (R ≃+* A × B) :=
  ⟨fun φ => by
    obtain ⟨e, ee, ce, h0, h1⟩ := of_product φ
    exact (h e ee ce).elim h0 h1⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Shared
