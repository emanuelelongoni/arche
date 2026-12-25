import Arche.Lessons.Category.TerminalObjects

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
the answer to "Against the stream". `→+*` are the homomorphisms of rings, which send 1 to 1.
-/

open Polynomial

/-- Claim `m6`. There is no homomorphism from `ℤ/6` to `ℤ`. There are exactly two from `ℤ × ℤ`, namely
`(m, n) ↦ m` and `(m, n) ↦ n`. For every integer `k` the map `p ↦ p(k)` is a homomorphism from `ℤ[x]`, and
`k ↦ (p ↦ p(k))` is a bijection from the integers to all of them. -/
theorem certificate :
    IsEmpty (ZMod 6 →+* ℤ) ∧
    ((∃ f g : ℤ × ℤ →+* ℤ, (∀ m n, f (m, n) = m) ∧ (∀ m n, g (m, n) = n) ∧ f ≠ g ∧
      ∀ h : ℤ × ℤ →+* ℤ, h = f ∨ h = g) ∧ Nat.card (ℤ × ℤ →+* ℤ) = 2) ∧
    ∃ e : ℤ → (ℤ[X] →+* ℤ), (∀ k p, e k p = p.eval k) ∧ Function.Bijective e := by
  obtain ⟨none, ⟨two, differ⟩, value, only⟩ := Arche.Lessons.Category.TerminalObjects.counts
  refine ⟨none, ⟨⟨RingHom.fst ℤ ℤ, RingHom.snd ℤ ℤ, fun _ _ => rfl, fun _ _ => rfl, differ, two⟩, ?_⟩,
    Polynomial.evalRingHom, fun _ _ => rfl, fun k l h => ?_, fun g => ⟨g X, (only g).symm⟩⟩
  · exact Nat.card_eq_two_iff.mpr ⟨_, _, differ, Set.eq_univ_of_forall two⟩
  · rw [← value k, h, value l]

end Arche.Developments.CountingThrough.Claim6
