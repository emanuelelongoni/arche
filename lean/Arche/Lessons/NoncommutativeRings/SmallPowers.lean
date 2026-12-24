import Mathlib
namespace Arche.Lessons.NoncommutativeRings.SmallPowers
variable {R : Type*} [Ring R]

/-- ring.noncomm.small-powers.proof (a). -/
theorem squares (h : ∀ x : R, x^2 = x) :
    (∀ x y : R, x*y = y*x) ∧ ∀ x : R, x+x = 0 := by
  have two (x : R) : x+x = 0 := by
    have H := h (x+x)
    rw [sq, add_mul, mul_add, ← sq, h] at H
    exact add_left_cancel (H.trans (add_zero _).symm)
  refine ⟨fun x y => ?_, two⟩
  have H := h (x+y)
  rw [sq, add_mul, mul_add, mul_add, ← sq x, ← sq y, h, h] at H
  have H' : x*y + y*x = 0 := by
    linear_combination (norm := abel) H
  exact add_right_cancel (H'.trans (two _).symm)

lemma central (h : ∀ x : R, x^3 = x) (e : R) (he : e^2 = e) (x : R) :
    e*x = x*e := by
  have vanish (y : R) (hy : y*y = 0) : y = 0 := by
    calc
      y = y^3 := (h y).symm
      _ = 0 := by rw [pow_succ, sq, hy, zero_mul]
  rw [sq] at he
  have left : e*x - e*x*e = 0 := by
    let y := e*x - e*x*e
    have a : y*e = 0 := by simp [y, sub_mul, mul_assoc, he]
    have b : e*y = y := by simp [y, mul_sub, ← mul_assoc, he]
    exact vanish y (by calc
      y*y = y*(e*y) := by rw [b]
      _ = 0 := by rw [← mul_assoc, a, zero_mul])
  have right : x*e - e*x*e = 0 := by
    let y := x*e - e*x*e
    have a : e*y = 0 := by simp [y, mul_sub, ← mul_assoc, he]
    have b : y*e = y := by simp [y, sub_mul, mul_assoc, he]
    exact vanish y (by calc
      y*y = (y*e)*y := by rw [b]
      _ = 0 := by rw [mul_assoc, a, mul_zero])
  exact (sub_eq_zero.mp left).trans (sub_eq_zero.mp right).symm

/-- ring.noncomm.small-powers.proof (b). -/
theorem cubes (h : ∀ x : R, x^3 = x) (x y : R) : x*y = y*x := by
  have cen (a : R) := central h (a^2) (by
    rw [← pow_mul, show 2*2 = 3+1 by decide, pow_succ, h, sq]) y
  have expand : (x+x^2)^2 = x^2+x^2+(x+x) := by
    calc
      _ = x^2+x^2+(x^3+x^3) := by
        have h4 : x^4 = x^2 := by rw [pow_succ, h, sq]
        calc
          _ = x^2+x^4+(x^3+x^3) := by noncomm_ring
          _ = _ := by rw [h4]
      _ = _ := by rw [h]
  have two := cen (x+x^2)
  rw [expand, add_mul, mul_add, add_mul, mul_add, cen] at two
  have dbl := add_left_cancel two
  have triple : x+x+x = -(x^2+x^2+x^2) := by
    have H := h (x+x^2)
    rw [pow_succ, expand] at H
    have a : x^2*x = x := by rw [← pow_succ, h]
    have b : x*x^2 = x := by rw [← pow_succ', h]
    have c : x^2*x^2 = x^2 := by rw [← sq, ← pow_mul, show 2*2 = 3+1 by decide, pow_succ, h, sq]
    simp only [add_mul, mul_add, a, b, c, ← sq] at H
    linear_combination (norm := abel) H
  have tri : (x+x+x)*y = y*(x+x+x) := by
    rw [triple]; simp only [neg_mul, mul_neg, add_mul, mul_add, cen]
  rw [add_mul, mul_add, dbl] at tri
  exact add_left_cancel tri

/-- ring.noncomm.small-powers.proof: both power identities. -/
theorem certificate :
    ((∀ x : R, x^2 = x) → (∀ x y : R, x*y = y*x) ∧ ∀ x : R, x+x = 0) ∧
    ((∀ x : R, x^3 = x) → ∀ x y : R, x*y = y*x) :=
  ⟨squares, cubes⟩
end Arche.Lessons.NoncommutativeRings.SmallPowers
