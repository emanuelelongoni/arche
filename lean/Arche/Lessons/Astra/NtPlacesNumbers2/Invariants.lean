import Arche.Lessons.Astra.NtPlacesNumbers2.Basis

/-! The discriminant, signature, unit rank and the strict Minkowski bound. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Invariants

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open InfinitePlace
variable {K : Type*} [Field K] [NumberField K] (m : Model K)

include m

theorem discriminant : discr K = -972 := by
  have t0 : Algebra.trace ℤ (𝓞 K) 1 = 3 := by simpa [elem] using Norm.traceZ m 1 0 0
  have t1 : Algebra.trace ℤ (𝓞 K) m.t = 0 := by simpa [elem] using Norm.traceZ m 0 1 0
  have t2 : Algebra.trace ℤ (𝓞 K) (m.t^2) = 0 := by simpa [elem] using Norm.traceZ m 0 0 1
  have t3 : Algebra.trace ℤ (𝓞 K) 6 = 18 := by simpa [elem] using Norm.traceZ m 6 0 0
  have t4 : Algebra.trace ℤ (𝓞 K) (6*m.t) = 0 := by simpa [elem] using Norm.traceZ m 0 6 0
  have mat : Algebra.traceMatrix ℤ (Basis.basisZ m) = !![3,0,0; 0,0,18; 0,18,0] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    have aa : m.t * m.t = m.t^2 := (sq _).symm
    have ab : m.t * m.t^2 = 6 := by rw [← pow_succ',m.cube]
    have ba : m.t^2 * m.t = 6 := by rw [← pow_succ,m.cube]
    have bb : m.t^2 * m.t^2 = 6*m.t := by rw [← pow_add]; exact (pow_succ _ 3).trans (by rw [m.cube])
    fin_cases i <;> fin_cases j <;>
      simp [Basis.basisZ,Basis.vec,aa,ab,ba,bb,t0,t1,t2,t3,t4]
  rw [← NumberField.discr_eq_discr K (Basis.basisZ m),Algebra.discr_def,mat,Matrix.det_fin_three]
  norm_num

theorem signature : nrRealPlaces K = 1 ∧ nrComplexPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [degree m] at h
  have pos : nrComplexPlaces K ≠ 0 := by
    intro e
    have s := sign_discr K
    rw [discriminant m,e,pow_zero] at s
    contradiction
  omega

theorem rank : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,
    (signature m).1,(signature m).2]

theorem bound : minkowskiNormBound K < 9 := by
  unfold minkowskiNormBound
  rw [(signature m).2,degree m,discriminant m,pow_one]
  norm_num [Nat.factorial]
  have low := Real.pi_gt_d2
  have sq : Real.sqrt 972 < 31.2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have pi := Real.pi_pos
  field_simp
  linarith

end Arche.Lessons.Astra.NtPlacesNumbers2.Invariants
