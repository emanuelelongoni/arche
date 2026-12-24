import Arche.Developments.RingSplittingIdempotentOneElement.Shared
import Arche.Lessons.Rings.Remainders

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim3
open Arche.RingSplitting Shared
open Ideal.Quotient (mk)

/-!
Certificate for the claim `m3` of `dev.ring.splitting.idempotent.one-element`, stated in the section
"From one element to a product".

The ring `S` need not be commutative, and `I` and `J` are two-sided (the text calls them `K` and `L`).
The isomorphism is the one of `ring.crt.preimage`, `Arche.Lessons.Rings.Remainders.remainderEquiv`: it
sends the class of `r` to the pair of the remainders of `r`.
-/

universe u

attribute [local instance] Arche.Lessons.Rings.Remainders.infTwoSided

/-- Modulo `I` the element `b = 1 - a` is `1`, and modulo `J` it is `0`. The same for `a`. -/
theorem remainders {S : Type u} [Ring S] {I J : Ideal S} [I.IsTwoSided] [J.IsTwoSided] {a b : S}
    (ha : a ∈ I) (hb : b ∈ J) (u : 1 = a + b) :
    mk I b = 1 ∧ mk J b = 0 ∧ mk I a = 0 ∧ mk J a = 1 := by
  have h1 : 1 - b ∈ I := by rwa [u, add_sub_cancel_right]
  have h2 : 1 - a ∈ J := by rwa [u, add_sub_cancel_left]
  exact ⟨(Ideal.Quotient.eq.mpr h1).symm, Ideal.Quotient.eq_zero_iff_mem.mpr hb,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha, (Ideal.Quotient.eq.mpr h2).symm⟩

/-- An integer is divisible by `2` and by `3` exactly if it is divisible by `6`. -/
theorem six : Ideal.span ({2} : Set ℤ) ⊓ Ideal.span {3} = Ideal.span {6} := by
  ext x
  rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  omega

/-- The claim `m3`. -/
theorem certificate :
    (∀ (S : Type u) [Ring S] (I J : Ideal S) [I.IsTwoSided] [J.IsTwoSided] (a b : S),
      a ∈ I → b ∈ J → 1 = a + b →
      -- the isomorphism, and the images of the two classes
      (∃ φ : S ⧸ (I ⊓ J) ≃+* (S ⧸ I) × (S ⧸ J), (∀ r, φ (mk _ r) = (mk I r, mk J r)) ∧
        φ (mk _ b) = (1, 0) ∧ φ (mk _ a) = (0, 1)) ∧
      -- both classes are central idempotents, and their sum is `1`
      (mk (I ⊓ J) b * mk _ b = mk _ b ∧ Central (mk (I ⊓ J) b)) ∧
      (mk (I ⊓ J) a * mk _ a = mk _ a ∧ Central (mk (I ⊓ J) a)) ∧
      mk (I ⊓ J) b + mk _ a = 1) ∧
    -- the ideals `(2)` and `(3)` of `ℤ`, and `1 = 4 + (-3)`
    ((4 : ℤ) ∈ Ideal.span ({2} : Set ℤ) ∧ (-3 : ℤ) ∈ Ideal.span ({3} : Set ℤ) ∧
      (1 : ℤ) = 4 + (-3) ∧
      Ideal.span ({2} : Set ℤ) ⊓ Ideal.span {3} = Ideal.span {6} ∧
      -- the classes of `-3` and `4` modulo `6` are `3` and `4`
      mk (Ideal.span ({6} : Set ℤ)) (-3) = mk _ 3 ∧
      ((-3 : ℤ) : ZMod 6) = 3 ∧ ((4 : ℤ) : ZMod 6) = 4) := by
  refine ⟨fun S _ I J _ _ a b ha hb u => ?_, ?_, ?_, by norm_num, six, ?_, by decide, by decide⟩
  · obtain ⟨b1, b0, a0, a1⟩ := remainders ha hb u
    let φ := Arche.Lessons.Rings.Remainders.remainderEquiv ha hb u.symm
    have hφ (r : S) : φ (mk _ r) = (mk I r, mk J r) := rfl
    have hφb : φ (mk _ b) = (1, 0) := by rw [hφ, b1, b0]
    have hφa : φ (mk _ a) = (0, 1) := by rw [hφ, a0, a1]
    refine ⟨⟨φ, hφ, hφb, hφa⟩, central_of_left φ hφb, central_of_right φ hφa, ?_⟩
    rw [← map_add, add_comm, ← u, map_one]
  · exact Ideal.mem_span_singleton.mpr (by norm_num)
  · exact Ideal.mem_span_singleton.mpr (by norm_num)
  · exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (by norm_num))

end Arche.Developments.RingSplittingIdempotentOneElement.Claim3
