import Mathlib
namespace Arche.Lessons.Astra.ClaimsConstructible1.Periods
open Complex

lemma distinct (u v w : ℂ) (s : u+v+w = -1)
    (a : u*v = v-1) (b : v*w = w-1) (c : w*u = u-1) : u ≠ v := by
  rintro rfl
  have hu : u ≠ 0 := by intro h; simp [h] at a
  have he : w = u := mul_right_cancel₀ hu (c.trans a.symm)
  rw [he] at s
  have e : u = -1/3 := by linear_combination s/3
  rw [e] at a
  ring_nf at a
  norm_num at a

def orbit (k : ℕ) : Finset ℕ := (Finset.range 4).image fun j => (k * 5^j) % 13

theorem certificate :
    let z := exp (2 * Real.pi * I / 13)
    let u := z^1+z^5+z^8+z^12
    let v := z^2+z^3+z^10+z^11
    let w := z^4+z^6+z^7+z^9
    (orbit 1 = {1,5,8,12} ∧ orbit 2 = {2,3,10,11} ∧ orbit 4 = {4,6,7,9} ∧
      orbit 1 ∪ orbit 2 ∪ orbit 4 = Finset.Icc 1 12) ∧
    u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
    ∀ t : ℂ, t^3 + t^2 - 4*t + 1 = 0 ↔ t = u ∨ t = v ∨ t = w := by
  intro z u v w
  refine ⟨by decide, ?_⟩
  have h : IsPrimitiveRoot z 13 := by simpa [z] using isPrimitiveRoot_exp 13 (by decide)
  have hp := h.pow_eq_one
  have hs := h.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hs
  have s : u+v+w = -1 := by unfold u v w; linear_combination hs
  have h0 : u*v = v-1 := by
    unfold u v
    linear_combination (z^2+z^3+z^5+z^6+z^1+z^2+z^9+z^10) * hp + hs
  have h1 : v*w = w-1 := by
    unfold v w
    linear_combination (z^1+z^3+z^4+z^6+z^2+z^4+z^5+z^7) * hp + hs
  have h2 : w*u = u-1 := by
    unfold w u
    linear_combination (z^3+z^1+z^5+z^2+z^6+z^1+z^4+z^8) * hp + hs
  refine ⟨distinct u v w s h0 h1 h2,distinct v w u (by linear_combination s) h1 h2 h0,
    distinct w u v (by linear_combination s) h2 h0 h1,?_⟩
  intro t
  have p : u*v*w = -1 := by linear_combination w*h0 + h1
  have f : t^3 + t^2 - 4*t + 1 = (t-u)*(t-v)*(t-w) := by
    linear_combination (t^2-t)*s - t*(h0+h1+h2) + p
  rw [f]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

end Arche.Lessons.Astra.ClaimsConstructible1.Periods
