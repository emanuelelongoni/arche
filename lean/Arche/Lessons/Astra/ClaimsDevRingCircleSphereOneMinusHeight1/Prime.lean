import Arche.Lessons.Next.N1Circle.Sphere
import Mathlib.Algebra.DualNumber

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Prime

open Arche.Lessons.Next.N1Circle MvPolynomial
noncomputable section

/-- Setting y to 1 leaves a nonzero square-zero x, witnessed by the dual numbers. -/
theorem circle (K : Type*) [Field K] :
    ¬ _root_.Prime (1 - CircleRings.mk (X 1) : CircleRings.Circ K) := by
  let x : CircleRings.Circ K := CircleRings.mk (X 0)
  let y : CircleRings.Circ K := CircleRings.mk (X 1)
  let φ : MvPolynomial (Fin 2) K →ₐ[K] DualNumber K :=
    MvPolynomial.aeval ![DualNumber.eps, 1]
  have rel : φ (X 0 ^ 2 + X 1 ^ 2 - 1) = 0 := by
    simp [φ, pow_two, DualNumber.eps_mul_eps]
  let ψ : CircleRings.Circ K →+* DualNumber K := Ideal.Quotient.lift _ φ.toRingHom (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change φ _ = 0
    rw [map_mul,rel,zero_mul])
  have px : ψ x = DualNumber.eps := by
    change φ (X 0) = _
    simp [φ]
  have py : ψ y = 1 := by
    change φ (X 1) = _
    simp [φ]
  have no : ¬ (1-y) ∣ x := by
    rintro ⟨u,hu⟩
    have e := congrArg ψ hu
    rw [px,map_mul,map_sub,map_one,py,sub_self,zero_mul] at e
    have := congrArg TrivSqZeroExt.snd e
    simp [DualNumber.snd_eps] at this
  have prod : 1-y ∣ x*x := by
    refine ⟨1+y,?_⟩
    have h : x^2 + y^2 = 1 := CircleRings.circle_eq
    linear_combination h
  intro hp
  exact (hp.dvd_or_dvd prod).elim no no

open SphereDegree in
theorem complex_sphere : ¬ _root_.Prime (1 - mk (X 2) : S ℂ) := by
  rw [show (1 - mk (X 2) : S ℂ) = mk (linear 1 0 0 (-1)) by
    simp [linear,sub_eq_add_neg]]
  intro hp
  obtain ⟨e,_,_⟩ := two_factorisations Complex.I_mul_I
  have no (b : ℂ) : ¬ mk (linear 1 0 0 (-1)) ∣ mk (linear 0 1 b 0) := by
    intro d
    obtain ⟨c,_,bad,_,_⟩ := linear_dvd (by simp) (by simp) d
    simp at bad
  exact (hp.dvd_or_dvd ⟨_,e⟩).elim (no _) (no _)

theorem m2 :
    _root_.Prime (1 - SphereDegree.mk (X 2) : SphereDegree.S ℝ) ∧
    ¬ _root_.Prime (1 - SphereDegree.mk (X 2) : SphereDegree.S ℂ) ∧
    ¬ _root_.Prime (1 - CircleRings.mk (X 1) : CircleRings.Circ ℝ) ∧
    ¬ _root_.Prime (1 - CircleRings.mk (X 1) : CircleRings.Circ ℂ) :=
  ⟨Sphere.w_prime,complex_sphere,circle ℝ,circle ℂ⟩

end
end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Prime
