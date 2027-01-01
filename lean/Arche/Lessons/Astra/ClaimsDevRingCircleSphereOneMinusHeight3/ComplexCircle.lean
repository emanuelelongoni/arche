import Mathlib
import Arche.Lessons.Next.N1Circle.CircleRings

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.ComplexCircle

open Arche.Lessons.Next.N1Circle CircleRings
open MvPolynomial (C X)
variable {K : Type} [Field K]

-- The slice y = c retains the quadratic relation even for a double root.
lemma not_dvd (c r : K) :
    ¬ (mk (C c - X 1) : Circ K) ∣ mk (X 0 - C r) := by
  rintro ⟨u,hu⟩
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective u
  have he : mk ((X 0 - C r) - (C c - X 1)*q) = (0 : Circ K) := by
    rw [map_sub,map_mul,sub_eq_zero]
    exact hu
  obtain ⟨p,hp⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  let ev := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C c]
  have hit := congrArg ev hp
  simp only [map_mul,map_add,map_sub,map_pow,map_one,ev,MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,sub_self,zero_mul,sub_zero] at hit
  have dvd : Polynomial.X^2 + Polynomial.C (c^2-1) ∣ Polynomial.X - Polynomial.C r := by
    refine ⟨ev p,?_⟩
    rw [map_sub,map_pow,map_one,← add_sub_assoc]
    exact hit
  have le := Polynomial.natDegree_le_of_dvd dvd (Polynomial.X_sub_C_ne_zero r)
  rw [Polynomial.natDegree_X_sub_C,Polynomial.natDegree_X_pow_add_C] at le
  omega

lemma split (c r : K) (h : r^2 = 1 - c^2) :
    ¬ Prime (mk (C c - X 1) : Circ K) := by
  intro hp
  apply not_dvd c (-r)
  apply (hp.dvd_or_dvd (b := mk (X 0 - C (-r))) (a := mk (X 0 - C r)) ?_).resolve_left
    (not_dvd c r)
  refine ⟨mk (C c + X 1),?_⟩
  have eq : mk (C r)^2 = (1:Circ K) - mk (C c)^2 := by
    rw [← map_pow, ← map_pow, h,map_sub,map_one,map_pow,map_sub,map_one,map_pow]
  simp only [map_sub,map_add,map_neg]
  linear_combination circle_eq (K := K) - eq

lemma complex_circle (c : ℝ) : ¬ Prime (mk (C (c:ℂ) - X 1) : Circ ℂ) := by
  obtain ⟨r,h⟩ := IsAlgClosed.exists_pow_nat_eq (1 - (c:ℂ)^2) two_pos
  exact split _ r h

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.ComplexCircle
