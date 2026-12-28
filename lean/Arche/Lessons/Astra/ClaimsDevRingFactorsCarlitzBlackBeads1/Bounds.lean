import Mathlib
import Arche.Lessons.Next.N1Circle.Numbers
import Arche.Lessons.Next.N1Circle.Carlitz

open Ideal Arche.Lessons.Next.N1Circle.Numbers
open scoped nonZeroDivisors
namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Bounds

theorem small {a b : ℤ} (ha : 0 < a) (hb : |2*b| ≤ a) (hs : a^2 ≤ b^2 + 14)
    (hd : a ∣ b^2 + 14) :
    (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = -1) := by
  have hh := abs_le.mp hb
  have le : a ≤ 4 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a - 2*b by omega) (show 0 ≤ a + 2*b by omega)]
  have l : -2 ≤ b := by omega
  have u : b ≤ 2 := by omega
  interval_cases b <;> norm_num at hd ⊢ <;> interval_cases a <;> norm_num at *

open FractionalIdeal in
theorem dedekind (H : ∀ I : Ideal W, I ≠ 0 → ∃ J : Ideal W, ∃ z : W, z ≠ 0 ∧
    I * J = Ideal.span {z}) : IsDedekindDomain W := by
  let K := FractionRing W
  apply (isDedekindDomain_iff_mul_inv_cancel (K := K)).mpr
  intro I hI
  obtain ⟨a,J,ha,rfl⟩ := exists_eq_spanSingleton_mul I
  have hj : J ≠ 0 := by
    rintro rfl
    simp at hI
  obtain ⟨L,z,hz,e⟩ := H J hj
  rw [mul_inv_cancel_iff_isUnit]
  apply IsUnit.mul
  · rw [← mul_inv_cancel_iff_isUnit]
    exact spanSingleton_mul_inv K (inv_ne_zero (mt IsFractionRing.to_map_eq_zero_iff.mp ha))
  · have u : IsUnit ((J : FractionalIdeal W⁰ K) * L) := by
      rw [← coeIdeal_mul, e, ← mul_inv_cancel_iff_isUnit]
      exact coeIdeal_span_singleton_mul_inv K hz
    exact isUnit_of_mul_isUnit_left u

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Bounds
