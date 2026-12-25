import Arche.Developments.AroundAPrime.Claim1
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.points.near.around-a-prime`, stated in "What is still in view?".
`ℝ[X][Y]` is the ring of the polynomials in `X` and `Y` with real coefficients, written as polynomials in `Y` whose
coefficients are polynomials in `X`. So `X` is `C X` there, and `f.evalEval x y` is the value of `f` at `(x, y)`.
-/

open Polynomial Polynomial.Bivariate Claim1

/-- The prime ideals inside `(5)`. -/
theorem below_five (Q : Ideal ℤ) : (Q.IsPrime ∧ Q ≤ five) ↔ Q = five ∨ Q = ⊥ := by
  constructor
  · rintro ⟨hQ, le⟩
    by_cases h : Q = ⊥
    · exact Or.inr h
    · exact Or.inl ((hQ.isMaximal h).eq_of_le five_prime.ne_top le)
  · rintro (rfl | rfl)
    · exact ⟨five_prime, le_rfl⟩
    · exact ⟨Ideal.isPrime_bot, bot_le⟩

/-- The polynomials that are zero at the point `(0, 0)`. -/
noncomputable def atOrigin : Ideal ℝ[X][Y] := RingHom.ker (evalEvalRingHom 0 0)

theorem mem_atOrigin {f : ℝ[X][Y]} : f ∈ atOrigin ↔ f.evalEval 0 0 = 0 := Iff.rfl

/-- A polynomial is a multiple of `Y` exactly if it is zero on the line `Y = 0`. -/
theorem on_line (f : ℝ[X][Y]) : f ∈ Ideal.span {(Y : ℝ[X][Y])} ↔ ∀ t : ℝ, f.evalEval t 0 = 0 := by
  have e (t : ℝ) : f.evalEval t 0 = (f.coeff 0).eval t := by
    rw [evalEval, C_0, coeff_zero_eq_eval_zero]
  rw [Ideal.mem_span_singleton, X_dvd_iff]
  simp only [e]
  exact ⟨fun h t => by rw [h, eval_zero], fun h => Polynomial.funext fun t => by rw [h, eval_zero]⟩

/-- The multiples of `X - 1` form a prime ideal. -/
theorem prime_line : (Ideal.span {(C X - 1 : ℝ[X][Y])}).IsPrime := by
  have e : (C X - 1 : ℝ[X][Y]) = C (X - C 1) := by simp
  have p : Prime (C X - 1 : ℝ[X][Y]) := by
    rw [e]
    exact prime_C_iff.2 (prime_X_sub_C 1)
  exact (Ideal.span_singleton_prime p.ne_zero).2 p

/-- The prime ideals of `R/P` are the prime ideals of `R` that contain `P`. -/
theorem quotient_primes (R : Type*) [CommRing R] (P : Ideal R) :
    ∃ e : {Q : Ideal (R ⧸ P) // Q.IsPrime} ≃o {Q : Ideal R // Q.IsPrime ∧ P ≤ Q},
      ∀ Q, (e Q).1 = Q.1.comap (Ideal.Quotient.mk P) := by
  have surj : Function.Surjective (Ideal.Quotient.mk P) := Ideal.Quotient.mk_surjective
  have above (Q : Ideal (R ⧸ P)) : P ≤ Q.comap (Ideal.Quotient.mk P) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact Q.zero_mem
  exact ⟨{
    toFun := fun Q => ⟨Q.1.comap (Ideal.Quotient.mk P), Q.2.comap _, above Q.1⟩
    invFun := fun Q => ⟨Q.1.map (Ideal.Quotient.mk P),
      by
      have := Q.2.1
      exact Ideal.map_isPrime_of_surjective surj (by rw [Ideal.mk_ker]; exact Q.2.2)⟩
    left_inv := fun Q => Subtype.ext (Ideal.map_comap_of_surjective _ surj Q.1)
    right_inv := fun Q => Subtype.ext (Ideal.comap_map_mk Q.2.2)
    map_rel_iff' := fun {Q Q'} => Ideal.comap_le_comap_iff_of_surjective _ surj Q.1 Q'.1 }, fun _ => rfl⟩

/-- The claim `m3`. -/
theorem certificate :
    (∀ Q : Ideal ℤ, (Q.IsPrime ∧ Q ≤ Ideal.span {5}) ↔ Q = Ideal.span {5} ∨ Q = ⊥) ∧
    ((∀ f : ℝ[X][Y], f ∈ atOrigin ↔ f.evalEval 0 0 = 0) ∧ atOrigin.IsPrime ∧
      (Ideal.span {(Y : ℝ[X][Y])}).IsPrime ∧ Ideal.span {(Y : ℝ[X][Y])} ≤ atOrigin ∧
      (∀ f : ℝ[X][Y], f ∈ Ideal.span {(Y : ℝ[X][Y])} ↔ ∀ t : ℝ, f.evalEval t 0 = 0) ∧
      (Ideal.span {(C X - 1 : ℝ[X][Y])}).IsPrime ∧ ¬ Ideal.span {(C X - 1 : ℝ[X][Y])} ≤ atOrigin) ∧
    ∀ (R : Type*) [CommRing R] (P : Ideal R),
      ∃ e : {Q : Ideal (R ⧸ P) // Q.IsPrime} ≃o {Q : Ideal R // Q.IsPrime ∧ P ≤ Q},
        ∀ Q, (e Q).1 = Q.1.comap (Ideal.Quotient.mk P) := by
  refine ⟨below_five, ⟨fun f => mem_atOrigin, RingHom.ker_isPrime _,
    (Ideal.span_singleton_prime X_ne_zero).2 prime_X, fun f hf => (on_line f).1 hf 0, on_line, prime_line, ?_⟩,
    fun R _ P => quotient_primes R P⟩
  rw [Ideal.span_singleton_le_iff_mem, mem_atOrigin]
  simp [evalEval]

end Arche.Developments.AroundAPrime.Claim3
