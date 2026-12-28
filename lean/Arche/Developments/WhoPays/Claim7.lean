import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.NumberTheory.Padics.PadicNumbers

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.places.approximation.who-pays`, stated in the section
"Places".

`MvPolynomial (Fin m) ℚ` are the polynomials in `m` unknowns with fractions as coefficients.
`MvPolynomial.aeval b P` is the value of `P` at the point `b`, whose coordinates may lie in a larger
field.
-/

/-- A zero in fractions is a zero in every field that contains the fractions. -/
theorem zero_of_zero {K : Type*} [Field K] [Algebra ℚ K] {m : ℕ} (P : MvPolynomial (Fin m) ℚ)
    (a : Fin m → ℚ) (h : MvPolynomial.eval a P = 0) :
    MvPolynomial.aeval (fun i => algebraMap ℚ K (a i)) P = 0 := by
  have := MvPolynomial.comp_aeval_apply (f := a) (Algebra.ofId ℚ K) P
  rw [MvPolynomial.aeval_eq_eval, h, map_zero] at this
  exact this.symm

/-- The claim `m7`. -/
theorem certificate (m : ℕ) (P : MvPolynomial (Fin m) ℚ) (a : Fin m → ℚ)
    (h : MvPolynomial.eval a P = 0) :
    MvPolynomial.aeval (fun i => (a i : ℝ)) P = 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], MvPolynomial.aeval (fun i => (a i : ℚ_[p])) P = 0 :=
  ⟨zero_of_zero P a h, fun _ _ => zero_of_zero P a h⟩

end Arche.Developments.WhoPays.Claim7
