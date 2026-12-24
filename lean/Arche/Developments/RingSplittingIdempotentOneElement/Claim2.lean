import Arche.Developments.RingSplittingIdempotentOneElement.Shared
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim2
open Arche.RingSplitting Shared

/-!
Certificate for the claim `m2` of `dev.ring.splitting.idempotent.one-element`, stated in the section
"From one element to a product".

The ring `R` need not be commutative. The bijection is given by its two directions, as in the text:
from `e` to `(Re, R(1 - e))`, and from `(I, J)` to the part of `1` in `I`. The two theorems of the
text on which this rests are `Arche.RingSplitting.recover` (take `1` apart) and
`Arche.RingSplitting.ringProduct` (a central idempotent splits the ring).
-/

universe u v w

/-- The central idempotents of `R`. -/
abbrev CentralIdempotent (R : Type u) [Ring R] : Type u := {e : R // e * e = e ∧ Central e}

/-- The ordered pairs `(I, J)` of two-sided ideals with `R = I ⊕ J`. -/
abbrev Splitting (R : Type u) [Ring R] : Type u :=
  {p : Ideal R × Ideal R //
    p.1.IsTwoSided ∧ p.2.IsTwoSided ∧ DirectSum (p.1 : Set R) (p.2 : Set R)}

variable {R : Type u} [Ring R]

/-- From one element to two ideals: `R = Re ⊕ R(1 - e)`. -/
def ideals (e : CentralIdempotent R) : Splitting R :=
  have h := complement e.2.1
  have two := (criterion h).mpr e.2.2
  ⟨(part e.1, part (1 - e.1)), two.1, two.2, (directSum_iff_split _ _).mpr (additive h)⟩

/-- From two ideals to one element: take `1` apart. The part of `1` in `I` is a central idempotent
`e`, and `I = Re` and `J = R(1 - e)`. -/
theorem takeApart (s : Splitting R) {e f : R} (he : e ∈ s.1.1) (hf : f ∈ s.1.2) (u : e + f = 1) :
    (e * e = e ∧ Central e) ∧ s.1.1 = part e ∧ s.1.2 = part (1 - e) := by
  obtain ⟨⟨I, J⟩, hI, hJ, hs⟩ := s
  have split := (directSum_iff_split I J).mp hs
  obtain ⟨ee, _, hi, ce⟩ := recover split he hf u
  obtain ⟨_, _, hj, _⟩ := recover (exchange split) hf he ((add_comm _ _).trans u)
  have eq : f = 1 - e := by rw [← u, add_sub_cancel_left]
  exact ⟨⟨ee, ce⟩, hi, eq ▸ hj⟩

/-- `1` is a sum of one element of `Re` and one of `R(1 - e)` in only one way, and the part in `Re`
is `e`. -/
theorem partOfOne (e : CentralIdempotent R) {x y : R} (hx : x ∈ part e.1) (hy : y ∈ part (1 - e.1))
    (h : x + y = 1) : x = e.1 := by
  have he := complement e.2.1
  have eq : x * e.1 + y * e.1 = e.1 := by rw [← add_mul, h, one_mul]
  rwa [(readFirst he hx).1, (readFirst he.flip hy).2, add_zero] at eq

/-- There and back again. -/
theorem bijective : Function.Bijective (ideals : CentralIdempotent R → Splitting R) := by
  constructor
  · intro e e' h
    have hI : part e.1 = part e'.1 := congrArg (fun s : Splitting R => s.1.1) h
    have hJ : part (1 - e.1) = part (1 - e'.1) := congrArg (fun s : Splitting R => s.1.2) h
    exact Subtype.ext (partOfOne e' (hI ▸ generator e.1) (hJ ▸ generator (1 - e.1))
      (complement e.2.1).sum)
  · intro s
    obtain ⟨e, he, f, hf, u⟩ := ((directSum_iff_split _ _).mp s.2.2.2).1 1
    obtain ⟨h, hi, hj⟩ := takeApart s he hf u
    exact ⟨⟨e, h⟩, Subtype.ext (Prod.ext hi.symm hj.symm)⟩

/-- `R` is isomorphic to a product of two nonzero rings. -/
def IsProduct (R : Type u) [Ring R] : Prop :=
  ∃ (A B : Type u) (_ : Ring A) (_ : Ring B),
    Nontrivial A ∧ Nontrivial B ∧ Nonempty (R ≃+* A × B)

/-- A central idempotent other than `0` and `1` gives the nonzero rings `Re` and `R(1 - e)`. -/
theorem product_of {e : R} (ee : e * e = e) (ce : Central e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    IsProduct R := by
  obtain ⟨_, _, _, _, ie, jf, φ, _⟩ := ringProduct ee ce
  refine ⟨part e, part (1 - e), factorRing e ie, factorRing (1 - e) jf, ?_, ?_, ⟨φ⟩⟩
  · exact ⟨⟨⟨e, generator e⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  · exact ⟨⟨⟨1 - e, generator _⟩, 0,
      fun h => h1 (sub_eq_zero.mp (congrArg Subtype.val h)).symm⟩⟩

/-- Every element is a sum `x + y` in exactly one way, so `|R| = |I| * |J|`. -/
theorem card {I J : Ideal R} (h : DirectSum (I : Set R) (J : Set R)) :
    Nat.card R = Nat.card I * Nat.card J := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ h)).symm

/-- In `ℤ/15` the multiples of `3` and the multiples of `5` belong to `e = 6`. -/
theorem fifteen : ∃ s : Splitting (ZMod 15),
    (∀ x, x ∈ s.1.1 ↔ ∃ k, x = 3 * k) ∧ (∀ x, x ∈ s.1.2 ↔ ∃ k, x = 5 * k) ∧
    s.1 = (part 6, part (1 - 6)) := by
  refine ⟨ideals ⟨6, by decide, fun r => mul_comm 6 r⟩, ?_, ?_, rfl⟩
  · change ∀ x : ZMod 15, (∃ r, r * 6 = x) ↔ ∃ k, x = 3 * k
    decide
  · change ∀ x : ZMod 15, (∃ r, r * (1 - 6) = x) ↔ ∃ k, x = 5 * k
    decide

/-- The claim `m2`. -/
theorem certificate (R : Type u) [Ring R] :
    -- the correspondence
    (∃ Φ : CentralIdempotent R ≃ Splitting R,
      (∀ e, (Φ e).1 = (part e.1, part (1 - e.1))) ∧
      (∀ s, ∀ x ∈ s.1.1, ∀ y ∈ s.1.2, 1 = x + y → x = (Φ.symm s).1) ∧
      -- `e = 0` belongs to `I = {0}`, and `e = 1` to `J = {0}`
      (∀ e, e.1 = 0 ↔ (Φ e).1.1 = ⊥) ∧ (∀ e, e.1 = 1 ↔ (Φ e).1.2 = ⊥)) ∧
    -- the number of elements
    (Finite R → ∀ I J : Ideal R, DirectSum (I : Set R) (J : Set R) →
      Nat.card R = Nat.card I * Nat.card J) ∧
    -- `ℤ/15`: the multiples of `3` and the multiples of `5` belong to `e = 6`, and `1 = 6 + 10`
    (∃ s : Splitting (ZMod 15),
      (∀ x, x ∈ s.1.1 ↔ ∃ k, x = 3 * k) ∧ (∀ x, x ∈ s.1.2 ↔ ∃ k, x = 5 * k) ∧
      s.1 = (part 6, part (1 - 6)) ∧ (6 : ZMod 15) * 6 = 6 ∧ Central (6 : ZMod 15) ∧
      6 ∈ s.1.1 ∧ 10 ∈ s.1.2 ∧ (1 : ZMod 15) = 6 + 10) ∧
    -- products of two nonzero rings
    (IsProduct R ↔ ∃ e : R, e * e = e ∧ Central e ∧ e ≠ 0 ∧ e ≠ 1) ∧
    -- the same direction for factors in any universe
    (∀ (A : Type v) (B : Type w) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      Nonempty (R ≃+* A × B) → ∃ e : R, e * e = e ∧ Central e ∧ e ≠ 0 ∧ e ≠ 1) := by
  refine ⟨⟨Equiv.ofBijective ideals bijective, fun _ => rfl, fun s x hx y hy u => ?_,
    fun e => partZero e.1, fun e => ?_⟩, fun _ _ _ h => card h, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨h, hi, hj⟩ := takeApart s hx hy u.symm
    have : Equiv.ofBijective ideals bijective ⟨x, h⟩ = s :=
      Subtype.ext (Prod.ext hi.symm hj.symm)
    rw [← this, Equiv.symm_apply_apply]
  · rw [eq_comm, ← sub_eq_zero]
    exact partZero (1 - e.1)
  · obtain ⟨s, h3, h5, hs⟩ := fifteen
    exact ⟨s, h3, h5, hs, by decide, fun r => mul_comm 6 r, (h3 6).mpr ⟨2, by decide⟩,
      (h5 10).mpr ⟨2, by decide⟩, by decide⟩
  · rintro ⟨A, B, _, _, _, _, ⟨φ⟩⟩
    exact of_product φ
  · rintro ⟨e, ee, ce, h0, h1⟩
    exact product_of ee ce h0 h1
  · rintro A B _ _ _ _ ⟨φ⟩
    exact of_product φ

end Arche.Developments.RingSplittingIdempotentOneElement.Claim2
