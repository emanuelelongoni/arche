import Arche.Lessons.Completion.Adic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Rat.Cast.CharZero

/-! Completion does not keep every injective map: the integers in the rational numbers. -/

namespace Arche.Lessons.Completion.FalseExact

open Adic

/-- The inclusion of the integers in the rational numbers. -/
abbrev inclusion : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ

/-- `pⁿℚ = ℚ`. -/
theorem rational_deep {p : ℕ} (hp : p.Prime) (n : ℕ) (x : ℚ) :
    x ∈ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ ℚ) := by
  have hne : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h : x = ((p : ℤ) ^ n) • (x / (p : ℚ) ^ n) := by
    rw [zsmul_eq_mul]; push_cast; field_simp
  rw [h]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial

/-- The completion of the rational numbers is zero. -/
theorem rational_zero {p : ℕ} (hp : p.Prime) (x : AdicCompletion (Ideal.span {(p : ℤ)}) ℚ) :
    x = 0 := by
  obtain ⟨y, hy, rfl⟩ := exists_elt x
  exact elt_eq_zero_iff.2 fun n => rational_deep hp n _

/-- The completion of the integers is not zero, because `ℤ/pℤ` is not zero. -/
theorem integers_ne_zero {p : ℕ} (hp : p.Prime) :
    AdicCompletion.of (Ideal.span {(p : ℤ)}) ℤ 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ => x.val 1) h
  have h2 : (1 : ℤ) ∈ (Ideal.span {(p : ℤ)} ^ 1 • ⊤ : Submodule ℤ ℤ) :=
    (Submodule.Quotient.mk_eq_zero _).1 h1
  rw [pow_one, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h2
  have h3 : p ∣ 1 := by exact_mod_cast h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

/-- ring.completion.false-exact.witness. For every prime `p` the inclusion `ℤ → ℚ` is injective,
the completion of `ℤ` is not zero, the completion of `ℚ` is zero and the completed map is not
injective. So the claim over all Noetherian rings is false. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → Function.Injective inclusion ∧
      Nontrivial (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) ∧
      Subsingleton (AdicCompletion (Ideal.span {(p : ℤ)}) ℚ) ∧
      ¬ Function.Injective (AdicCompletion.map (Ideal.span {(p : ℤ)}) inclusion)) ∧
    ¬ ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (A B : Type)
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B),
      Function.Injective f → Function.Injective (AdicCompletion.map I f) := by
  have hinj : Function.Injective inclusion := fun a b h => Int.cast_injective (α := ℚ) h
  have main : ∀ p : ℕ, p.Prime →
      ¬ Function.Injective (AdicCompletion.map (Ideal.span {(p : ℤ)}) inclusion) := by
    intro p hp h
    refine integers_ne_zero hp (h ?_)
    rw [map_zero]
    exact rational_zero hp _
  refine ⟨fun p hp => ⟨hinj, ⟨_, _, integers_ne_zero hp⟩,
    ⟨fun x y => (rational_zero hp x).trans (rational_zero hp y).symm⟩, main p hp⟩, ?_⟩
  intro h
  exact main 2 Nat.prime_two (h ℤ (Ideal.span {((2 : ℕ) : ℤ)}) ℤ ℚ inclusion hinj)

end Arche.Lessons.Completion.FalseExact
