import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Divide
open Polynomial

theorem remainders :
    (∀ {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
      (f g q r : R[X]) (a : A), g = q*f+r →
      ((aeval a f = 0 ∧ aeval a g = 0) ↔ (aeval a f = 0 ∧ aeval a r = 0))) ∧
    gcd (X^4-1 : ℚ[X]) (X^6-1) = X^2-1 ∧
    gcd (X^2+1 : ℚ[X]) (X^3-X-1) = 1 := by
  refine ⟨?_,?_,?_⟩
  · intro R A _ _ _ f g q r a e
    rw [e,map_add,map_mul]
    exact and_congr_right fun h => by rw [h,mul_zero,zero_add]
  · have h : (X^4-1 : ℚ[X]) ∣ (X^6-1) - (X^2-1) := ⟨X^2,by ring⟩
    rw [gcd_eq_of_dvd_sub_right h]
    have mon : (X^2-1 : ℚ[X]).Monic := monic_X_pow_sub_one (by decide)
    exact (gcd_eq_right_iff (X^4-1 : ℚ[X]) (X^2-1) mon.normalize_eq_self).mpr
      ⟨X^2+1,by ring⟩
  · have h : (X^2+1 : ℚ[X]) ∣ (X^3-X-1) - (-2*X-1) := ⟨X,by ring⟩
    have d : (-2*X-1 : ℚ[X]) ∣ (X^2+1) - C (5/4) := by
      refine ⟨C (-1/2)*X + C (1/4),?_⟩
      let t := C (1/4 : ℚ)
      have ht : 4*t = 1 := by
        unfold t
        rw [← map_ofNat C 4, ← map_mul, show (4 : ℚ)*(1/4) = 1 by norm_num,map_one]
      rw [show C (5/4 : ℚ) = 5*t by
            unfold t; rw [← map_ofNat C 5,← map_mul]; congr 1; norm_num,
          show C (-1/2 : ℚ) = -2*t by
            unfold t; rw [← map_ofNat C 2,← map_neg,← map_mul]; congr 1; norm_num]
      linear_combination -(X^2+1)*ht
    rw [gcd_eq_of_dvd_sub_right h,gcd_eq_of_dvd_sub_left d]
    rw [← normalize_gcd,normalize_eq_one]
    exact isUnit_of_dvd_unit (gcd_dvd_left _ _) ((isUnit_iff_ne_zero.mpr
      (by norm_num : (5/4 : ℚ) ≠ 0)).map C)

theorem allRoots {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f g : K[X]) (hf : Irreducible f) (a : L) (fa : aeval a f = 0) (ga : aeval a g = 0) :
    f ∣ g ∧ ∀ (E : Type*) [Field E] [Algebra K E] (b : E), aeval b f = 0 → aeval b g = 0 := by
  have div : f ∣ g := by
    by_contra h
    obtain ⟨u,v,e⟩ := hf.coprime_iff_not_dvd.mpr h
    have eq := congrArg (aeval a) e
    simp [fa,ga] at eq
  refine ⟨div,?_⟩
  obtain ⟨q,rfl⟩ := div
  intro E _ _ b hb
  rw [map_mul,hb,zero_mul]

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Divide
