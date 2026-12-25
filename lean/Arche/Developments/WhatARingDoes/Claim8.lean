import Mathlib.Algebra.Module.Hom
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim8

/-!
Certificate for the claim `m8` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"On which side do the scalars stand?".

`Module R A` is Mathlib's left module, with `(rs)a = r(sa)`. The ring `AddMonoid.End (ℤ × ℤ)` acts on
`ℤ²` by `f • v = f(v)`, and `f * g` does first `g` and then `f`.
-/

/-- The rule `a · r = ra`, which writes the scalars of a left module on the right. -/
def right {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] (a : A) (r : R) : A := r • a

/-- `p(x, y) = (x, 0)`. -/
def p : AddMonoid.End (ℤ × ℤ) where
  toFun v := (v.1, 0)
  map_zero' := rfl
  map_add' v w := by ext <;> simp

/-- `w(x, y) = (y, x)`. -/
def w : AddMonoid.End (ℤ × ℤ) where
  toFun v := (v.2, v.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The claim `m8`. -/
theorem certificate :
    -- for every left module: first `r` and then `s` gives `(sr)a`, and `rs` gives `(rs)a`
    (∀ (R A : Type*) [Ring R] [AddCommGroup A] [Module R A] (a : A) (r s : R),
      right (right a r) s = (s * r) • a ∧ right a (r * s) = (r * s) • a) ∧
    -- if `R` is commutative, the two are equal
    (∀ (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] (a : A) (r s : R),
      right (right a r) s = right a (r * s)) ∧
    -- for `End(ℤ²)` acting on `ℤ²`, with `r = p`, `s = w` and `a = (1, 0)`, they are different
    ((∀ x y : ℤ, p (x, y) = (x, 0)) ∧ (∀ x y : ℤ, w (x, y) = (y, x)) ∧
      right (right ((1, 0) : ℤ × ℤ) p) w = (0, 1) ∧ right ((1, 0) : ℤ × ℤ) (p * w) = (0, 0) ∧
      right (right ((1, 0) : ℤ × ℤ) p) w ≠ right ((1, 0) : ℤ × ℤ) (p * w)) := by
  have h1 : right (right ((1, 0) : ℤ × ℤ) p) w = (0, 1) := rfl
  have h2 : right ((1, 0) : ℤ × ℤ) (p * w) = (0, 0) := rfl
  refine ⟨fun R A _ _ _ a r s => ⟨(mul_smul s r a).symm, rfl⟩, fun R A _ _ _ a r s => ?_,
    fun _ _ => rfl, fun _ _ => rfl, h1, h2, ?_⟩
  · change s • r • a = (r * s) • a
    rw [mul_comm, mul_smul]
  · rw [h1, h2]; decide

end Arche.Developments.WhatARingDoes.Claim8
