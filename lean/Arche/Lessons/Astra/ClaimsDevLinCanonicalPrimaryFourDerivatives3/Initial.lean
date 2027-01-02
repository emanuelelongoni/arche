import Arche.Lessons.Next.LinCanonical.Derivatives
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives3.Initial

open Arche.Lessons.Next.LinCanonical.Derivatives
open Real

def solves (p q r s : ℝ) (y : ℝ → ℝ) :=
  Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
  Differentiable ℝ (deriv (deriv y)) ∧ Differentiable ℝ (deriv (deriv (deriv y))) ∧
  deriv (deriv (deriv (deriv y))) = y ∧
  y 0 = p ∧ deriv y 0 = q ∧ deriv (deriv y) 0 = r ∧ deriv (deriv (deriv y)) 0 = s

theorem certificate (p q r s : ℝ) :
    let f := fun x => ((p+q+r+s)/4)*exp x + ((p-q+r-s)/4)*exp (-x) +
      ((p-r)/2)*cos x + ((q-s)/2)*sin x
    (∃! y, solves p q r s y) ∧ solves p q r s f := by
  let a := (p+q+r+s)/4
  let b := (p-q+r-s)/4
  let c := (p-r)/2
  let d := (q-s)/2
  have e : solves p q r s (comb a b c d) := by
    obtain ⟨h,i,j,k,l⟩ := comb_mem a b c d
    refine ⟨h,i,j,k,l,?_⟩
    simp only [(comb_deriv ..).2]
    simp [comb,a,b,c,d]
    and_intros <;> ring
  refine ⟨⟨_,e,?_⟩,e⟩
  rintro y ⟨h,i,j,k,l,x,u,v,w⟩
  obtain ⟨A,B,C,D,rfl⟩ := comb_surj (y := y) ⟨h,i,j,k,l⟩
  simp only [(comb_deriv ..).2] at u v w
  simp [comb] at x u v w
  have ha : A = a := by unfold a; linarith
  have hb : B = b := by unfold b; linarith
  have hc : C = c := by unfold c; linarith
  have hd : D = d := by unfold d; linarith
  rw [ha,hb,hc,hd]

example : solves 1 0 (-1) 0 cos := by
  simpa using (certificate 1 0 (-1) 0).2

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives3.Initial
