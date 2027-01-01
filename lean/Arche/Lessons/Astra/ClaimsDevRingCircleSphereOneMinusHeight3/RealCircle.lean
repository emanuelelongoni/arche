import Mathlib
import Arche.Lessons.Next.N1Circle.CircleRings
import Arche.Lessons.Next.N1Circle.Primes

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.RealCircle

open Arche.Lessons.Next.N1Circle

lemma real_circle (c : ℝ) :
    Prime (CircleRings.mk (MvPolynomial.C c - MvPolynomial.X 1) : CircleRings.Circ ℝ) ↔
      1 < c ∨ c < -1 := by
  have img : CircleRings.realIso.toMulEquiv
      (CircleRings.mk (MvPolynomial.C c - MvPolynomial.X 1)) = Degree.line c 0 (-1) := by
    change CircleRings.evalTrig (MvPolynomial.C c - MvPolynomial.X 1) = _
    simp [CircleRings.evalTrig,Degree.line,sub_eq_add_neg]
  rw [← MulEquiv.prime_iff CircleRings.realIso.toMulEquiv, img,
      Primes.prime_iff (Degree.deg_line (.inr (by norm_num)))]
  simp only [Degree.val_line, zero_mul, add_zero, neg_one_mul]
  constructor
  · intro h
    by_contra! k
    apply h (Real.arcsin c)
    rw [Real.sin_arcsin k.2 k.1, add_neg_cancel, Complex.ofReal_zero]
  · rintro (h|h) t ht
    · replace ht := Complex.ofReal_eq_zero.mp ht
      linarith [Real.sin_le_one t]
    · replace ht := Complex.ofReal_eq_zero.mp ht
      linarith [Real.neg_one_le_sin t]

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.RealCircle
