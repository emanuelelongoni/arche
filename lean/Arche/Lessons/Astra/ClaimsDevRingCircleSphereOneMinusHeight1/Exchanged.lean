import Arche.Lessons.Next.N1Circle.CircleRings
import Arche.Lessons.Next.N1Circle.SphereDegree

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Exchanged
open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle.CircleRings
open MvPolynomial (X)

/-- The three Laurent identities with the common denominator cleared. -/
private theorem identities {R : Type*} [CommRing R] (x y i s : R) (hi : i*i = -1)
    (hs : s = x + i*y) (hv : s*(x-i*y) = 1) :
    2*s*x = (s-i)*(s+i) ∧ 2*s*(1-y) = i*(s-i)^2 ∧ 2*s*(1+y) = -i*(s+i)^2 := by
  have a : s*s - 1 = 2*s*i*y := by linear_combination s * hs + hv
  have b : i*(s*s - 1) = -2*s*y := by linear_combination i * a + 2*s*y * hi
  refine ⟨?_,?_,?_⟩
  · linear_combination hv - s * hs + hi
  · linear_combination (2*s-i) * hi - b
  · linear_combination (2*s+i) * hi + b

/-- On the complex circle the two sides split into the same pieces up to
units. On the complex sphere the four linear factors are pairwise nonassociate. -/
theorem m5 :
    let x : Circ ℂ := mk (X 0)
    let y : Circ ℂ := mk (X 1)
    let i := const Complex.I
    let s := x + i*y
    let r := const (1/2) * (x-i*y)
    (IsUnit s ∧ s*(x-i*y) = 1 ∧ 2*s*r = 1 ∧ IsUnit r ∧ IsUnit (i*r) ∧ IsUnit (-i*r) ∧
      x = r*(s-i)*(s+i) ∧ 1-y = i*r*(s-i)^2 ∧ 1+y = -i*r*(s+i)^2 ∧
      (∃ e : LaurentPolynomial ℂ ≃+* Circ ℂ, (∀ a, e (LaurentPolynomial.C a) = const a) ∧
        e (LaurentPolynomial.T 1) = s ∧ e (LaurentPolynomial.T (-1)) = x-i*y)) ∧
    (let p := SphereDegree.mk (SphereDegree.linear 0 1 Complex.I 0)
     let q := SphereDegree.mk (SphereDegree.linear 0 1 (-Complex.I) 0)
     let a := SphereDegree.mk (SphereDegree.linear (1:ℂ) 0 0 (-1))
     let b := SphereDegree.mk (SphereDegree.linear (1:ℂ) 0 0 1)
     p*q = a*b ∧ (Irreducible p ∧ Irreducible q ∧ Irreducible a ∧ Irreducible b) ∧
       [p,q,a,b].Pairwise (fun u v => ¬ Associated u v)) := by
  intro x y i s r
  constructor
  · have hi : i*i = -1 := const_I
    have hu : IsUnit i := isUnit_iff_exists_inv.mpr ⟨-i, by rw [mul_neg, hi, neg_neg]⟩
    have hv : s*(x-i*y) = 1 := uUnit.val_inv
    have half : const (1/2) * 2 = 1 := by
      rw [← map_ofNat const 2, ← map_mul]
      norm_num
    have hr : 2*s*r = 1 := by
      unfold r
      rw [show 2*s*(const (1/2)*(x-i*y)) = (const (1/2)*2)*(s*(x-i*y)) by ring, half, hv, one_mul]
    have unit : IsUnit r := isUnit_iff_exists_inv.mpr ⟨2*s, by rw [mul_comm,hr]⟩
    obtain ⟨a,b,c⟩ := identities x y i s hi rfl hv
    refine ⟨uUnit.isUnit, hv, hr, unit, hu.mul unit, hu.neg.mul unit, ?_, ?_, ?_,
      complexIso, ?_, ?_, ?_⟩
    · linear_combination r * a - x * hr
    · linear_combination r * b - (1-y) * hr
    · linear_combination r * c - (1+y) * hr
    · intro a
      change toCirc _ = _
      rw [toCirc, LaurentPolynomial.eval₂_C]
    · change toCirc _ = _
      rw [toCirc, LaurentPolynomial.eval₂_T, zpow_one]
      rfl
    · change toCirc _ = _
      rw [toCirc, LaurentPolynomial.eval₂_T, zpow_neg_one]
      rfl
  · obtain ⟨eq,irr,dis⟩ := SphereDegree.two_factorisations Complex.I_mul_I
    exact ⟨eq, irr, dis.imp (fun h a => h a.dvd)⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Exchanged
