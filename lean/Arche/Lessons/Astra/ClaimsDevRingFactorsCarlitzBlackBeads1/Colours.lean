import Arche.Lessons.Next.N1Circle.Carlitz

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Colours

open Ideal Arche.Lessons.Next.N1Circle.Carlitz

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The two constructions for given prime ideals. Only the orders of the
specified classes are required, even in the three-colour construction. -/
theorem m3 (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q) :
    (∀ n : ℕ, 3 ≤ n → orderOf (cls P) = n → cls Q = (cls P)⁻¹ →
      ∃ a b g : R, Irreducible a ∧ Irreducible b ∧ Irreducible g ∧
        span {a} = P ^ n ∧ span {b} = Q ^ n ∧ span {g} = P * Q ∧
        Associated (a * b) (g ^ n)) ∧
    (orderOf (cls P) = 2 → orderOf (cls Q) = 2 → cls P ≠ cls Q →
      ∀ S : Ideal R, Prime S → cls S = cls P * cls Q →
      ∃ d a b c : R, Irreducible d ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
        span {d} = P * Q * S ∧ span {a} = P ^ 2 ∧ span {b} = Q ^ 2 ∧ span {c} = S ^ 2 ∧
        Associated (d ^ 2) (a * b * c)) := by
  constructor
  · intro n hn hp hq
    have hp1 : cls P ≠ 1 := by intro e; rw [e, orderOf_one] at hp; omega
    obtain ⟨a, ha, ea⟩ := power hP hp (by omega)
    obtain ⟨b, hb, eb⟩ := power hQ (m := n) (by rw [hq, orderOf_inv, hp]) (by omega)
    obtain ⟨g, hg, eg⟩ := pair hP hQ (by rw [hq, mul_inv_cancel]) hp1
    refine ⟨a, b, g, ha, hb, hg, ea, eb, eg, span_singleton_eq_span_singleton.mp ?_⟩
    rw [← span_singleton_mul_span_singleton, ← span_singleton_pow, ea, eb, eg, mul_pow]
  · intro hp hq hne S hS hs
    have hp1 : cls P ≠ 1 := by intro e; rw [e, orderOf_one] at hp; omega
    have hq1 : cls Q ≠ 1 := by intro e; rw [e, orderOf_one] at hq; omega
    have ep : cls P ^ 2 = 1 := hp ▸ pow_orderOf_eq_one (cls P)
    have eq : cls Q ^ 2 = 1 := hq ▸ pow_orderOf_eq_one (cls Q)
    have es : cls S ^ 2 = 1 := by rw [hs, mul_pow, ep, eq, one_mul]
    have hs1 : cls S ≠ 1 := by
      intro e
      rw [hs] at e
      exact hne (mul_right_cancel (e.trans (by rw [← sq, eq])))
    obtain ⟨a, ha, ea⟩ := power hP hp (by decide)
    obtain ⟨b, hb, eb⟩ := power hQ hq (by decide)
    obtain ⟨c, hc, ec⟩ := pair hS hS (by rw [← sq, es]) hs1
    obtain ⟨d, hd, ed⟩ := triple hP hQ hS (by rw [← hs, ← sq, es]) hp1 hq1 hs1
    refine ⟨d, a, b, c, hd, ha, hb, hc, ed, ea, eb, by rw [ec, sq],
      span_singleton_eq_span_singleton.mp ?_⟩
    rw [← span_singleton_pow, ← span_singleton_mul_span_singleton,
      ← span_singleton_mul_span_singleton, ed, ea, eb, ec, mul_pow, mul_pow, sq S]

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Colours
