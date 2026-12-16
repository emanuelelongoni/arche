import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Polynomial Arche.Vanishing

example {K : Type*} [Field K] (S : Set K) (f : K[X]) :
    f ∈ vanish S ↔ ∀ z ∈ S, f.eval z = 0 := Iff.rfl

example {K : Type*} [Field K] (g : K[X]) (z : K) :
    z ∈ points (Ideal.span {g}) ↔ g.eval z = 0 := generator g z

example (f : ℂ[X]) (hf : f.eval Complex.I = 0) (hg : f.eval (-Complex.I) = 0) :
    ∃ h : ℂ[X], f = (X - C Complex.I) * h ∧
      -2 * Complex.I * h.eval (-Complex.I) = 0 ∧ h.eval (-Complex.I) = 0 :=
  removeFirst hf hg

example : vanish {Complex.I, -Complex.I} = Ideal.span {(X^2 + 1 : ℂ[X])} := twoDots
example : points (Ideal.span {(X^2 + 1 : ℂ[X])}) = {Complex.I, -Complex.I} ∧
    points (Ideal.span {(X^2 + 1 : ℂ[X])^2}) = {Complex.I, -Complex.I} := draw

example : let p : ℂ[X] := X^2 + 1
          let J : Ideal ℂ[X] := Ideal.span {p^2}
          vanish (points J) = Ideal.span {p} ∧ J.radical = Ideal.span {p} ∧
            p ∈ J.radical ∧ p ∉ J ∧ J < J.radical := comparison

#print axioms vanish
#print axioms generator
#print axioms removeFirst
#print axioms twoDots
#print axioms draw
#print axioms comparison

example : let p : ℝ[X] := X^2 + 1
          let B : Ideal ℝ[X] := Ideal.span {p}
          (∀ x : ℝ, 0 < p.eval x) ∧ p.natDegree = 2 ∧ Irreducible p ∧
            B.IsPrime ∧ B.radical = B ∧ points B = ∅ ∧ vanish (points B) = ⊤ ∧
            B.radical < vanish (points B) := realFailure
example : (X^2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ) = X^2 + 1 ∧
    (∀ z : ℂ, eval z (X^2 + 1) = 0 ↔ z ∈ ({Complex.I, -Complex.I} : Set ℂ)) ∧
    Complex.conjAe Complex.I = -Complex.I ∧ Complex.conjAe (-Complex.I) = Complex.I ∧
    minpoly ℝ Complex.I = X^2 + 1 ∧ minpoly ℝ (-Complex.I) = X^2 + 1 ∧
    (∀ f : ℝ[X], aeval Complex.I f = 0 ↔ aeval (-Complex.I) f = 0) ∧
    eval Complex.I (X - C Complex.I) = 0 ∧ eval (-Complex.I) (X - C Complex.I) =
      -2 * Complex.I ∧ -2 * Complex.I ≠ 0 := orbit

#print axioms realFailure
#print axioms orbit

section
open MvPolynomial
variable {K σ : Type*} [Field K]
example (S : Set (σ → K)) (f g : MvPolynomial σ K) (hf : f ∈ vanishingIdeal K S)
    (hg : g ∈ vanishingIdeal K S) :
    0 ∈ vanishingIdeal K S ∧ f + g ∈ vanishingIdeal K S ∧
      ∀ p : MvPolynomial σ K, p * f ∈ vanishingIdeal K S := idealLaws S f g hf hg
#print axioms idealLaws
example (S : Set (σ → K)) :
    (vanishingIdeal K S).radical = vanishingIdeal K S := pointTest S
example (J : Ideal (MvPolynomial σ K)) :
    J.radical ≤ vanishingIdeal K (zeroLocus K J) := forward J
example (S : Set (σ → K)) (h : S.Finite) :
    zeroLocus K (vanishingIdeal K S) = S := finiteReturn h
example [Finite σ] [IsAlgClosed K] (J : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K J) = J.radical := strong J
#print axioms pointTest
#print axioms forward
#print axioms finiteReturn
#print axioms strong
end

example : (∀ x : ℝ, 1 ≤ eval x (X^2 + 1)) ∧
    points (Ideal.span {(X^2 + 1 : ℝ[X])}) = ∅ ∧
    vanish (points (Ideal.span {(X^2 + 1 : ℝ[X])})) = ⊤ ∧
    (Ideal.span {(X^2 + 1 : ℝ[X])}).radical = Ideal.span {(X^2 + 1 : ℝ[X])} ∧
    (Ideal.span {(X^2 + 1 : ℝ[X])}).radical <
      vanish (points (Ideal.span {(X^2 + 1 : ℝ[X])})) ∧
    ((X^2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ) = X^2 + 1) ∧
    (∀ z : ℂ, eval z (X^2 + 1) = 0 ↔ z ∈ ({Complex.I, -Complex.I} : Set ℂ)) ∧
    minpoly ℝ Complex.I = X^2 + 1 ∧ minpoly ℝ (-Complex.I) = X^2 + 1 ∧
    (∀ f : ℝ[X], aeval Complex.I f = 0 ↔ aeval (-Complex.I) f = 0) ∧
    Complex.conjAe Complex.I = -Complex.I ∧ Complex.conjAe (-Complex.I) = Complex.I ∧
    (∃ f : ℂ[X], eval Complex.I f = 0 ∧ eval (-Complex.I) f ≠ 0) := fieldAnswer

#print axioms fieldAnswer
