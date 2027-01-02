import Mathlib

namespace Arche.Lessons.Astra.ClaimsDiophantine1.Bhaskara
open Real

/-- A lower approximation p/q to √61 forces a gap in possible y values:
the positive integer qx-py cannot lie strictly between zero and one. -/
private lemma gap {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (e : x^2-61*y^2 = 1)
    (p q d lo hi : ℤ) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (norm : 61*q^2-p^2 = d) (sl : 0 < 2*p-d*hi) (bound : q^2 < (2*p-d*hi)*lo)
    (start : lo ≤ y) : hi < y := by
  have eq : (q*x-p*y)*(q*x+p*y) = q^2 + d*y^2 := by
    linear_combination q^2*e + y^2*norm
  have pp : 0 < q*x+p*y := by positivity
  have pos : 0 < q*x-p*y := pos_of_mul_pos_left (eq.symm ▸ (by positivity : 0 < q^2+d*y^2)) pp.le
  have ge := mul_le_mul_of_nonneg_right (show 1 ≤ q*x-p*y by omega) pp.le
  by_contra! small
  have b := bound.trans_le (mul_le_mul_of_nonneg_left start sl.le)
  linarith [mul_le_mul_of_nonneg_left small (show 0 ≤ d*y by positivity)]

private lemma large {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (e : x^2-61*y^2 = 1) :
    50000 < y := by
  have a := gap hx hy e 39 5 4 1 12 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)
  have b := gap hx hy e 164 21 5 13 50 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)
  have c := gap hx hy e 1070 137 9 51 180 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)
  have d := gap hx hy e 5639 722 3 181 2000 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)
  exact gap hx hy e 29718 3805 1 2001 50000 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)

/-- A smaller solution divided into the proposed one would give a second
positive solution, with the two y coordinates unable to be large together. -/
private lemma least {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (e : x^2-61*y^2 = 1) :
    1766319049 ≤ x ∧ 226153980 ≤ y := by
  have ly : 226153980 ≤ y := by
    by_contra! lt
    let b := 226153980*x-1766319049*y
    let a := 1766319049*x-61*226153980*y
    have eq : b*(226153980*x+1766319049*y) = 226153980^2 - y^2 := by
      unfold b
      linear_combination 226153980^2*e
    have bp : 0 < b := pos_of_mul_pos_left
      (eq.symm ▸ (show 0 < 226153980^2-y^2 by nlinarith)) (by positivity)
    have en : a^2-61*b^2 = 1 := by
      unfold a b
      linear_combination e
    have ap : 0 < |a| := abs_pos.mpr (by intro z; rw [z] at en; nlinarith [sq_nonneg b])
    have lb := large ap bp (by rw [sq_abs,en])
    have ly := large hx hy e
    nlinarith [mul_le_mul_of_nonneg_right lb.le
      (show 0 ≤ 226153980*x+1766319049*y by positivity)]
  exact ⟨by nlinarith,ly⟩

theorem certificate :
    let w := (39+5*√61)/2
    w^3 = 29718+3805*√61 ∧ (29718:ℤ)^2-61*3805^2 = -1 ∧
    w^6 = 1766319049+226153980*√61 ∧ (1766319049:ℤ)^2-61*226153980^2 = 1 ∧
    ∀ x y : ℤ, 0 < x → 0 < y → x^2-61*y^2 = 1 → 1766319049 ≤ x ∧ 226153980 ≤ y := by
  intro w
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 61)
  have h : w^2 = 39*w+1 := by unfold w; linear_combination 25/4*sq
  have cube : w^3 = 29718+3805*√61 := by
    rw [pow_succ,h,add_mul,mul_assoc,← pow_two,h]
    unfold w
    ring
  refine ⟨cube,by norm_num,?_,by norm_num,fun _ _ => least⟩
  rw [show 6 = 3*2 by decide,pow_mul,cube]
  linear_combination 3805^2*sq

end Arche.Lessons.Astra.ClaimsDiophantine1.Bhaskara
