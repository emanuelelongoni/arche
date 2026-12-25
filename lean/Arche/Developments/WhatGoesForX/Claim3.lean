import Arche.Lessons.First.W6Polynomials.Fibonacci
import Mathlib.Algebra.Module.End
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.free.universal.what-goes-for-x`, stated in the section "Putting something in".
Rings have a `1` and need not be commutative.
-/

open Polynomial
open Arche.Lessons.First.W6Polynomials

/-- The claim `m3`. The module structure on `A` over `R[X]` is `m`, and modules are left modules. -/
theorem certificate :
    -- one linear map gives exactly one module structure over the polynomials
    (∀ (R A : Type*) [Ring R] [AddCommGroup A] [Module R A] (J : A →+ A),
      (∀ (a : R) (x : A), J (a • x) = a • J x) →
      ∃! m : Module R[X] A,
        (∀ (a : R) (x : A), m.smul (C a) x = a • x) ∧ ∀ x : A, m.smul X x = J x) ∧
    -- in every module over the polynomials `X` acts as such a map
    (∀ (R A : Type*) [Ring R] [AddCommGroup A] [Module R[X] A],
      (∀ x y : A, (X : R[X]) • (x + y) = (X : R[X]) • x + (X : R[X]) • y) ∧
      ∀ (a : R) (x : A), (X : R[X]) • (C a : R[X]) • x = (C a : R[X]) • (X : R[X]) • x) ∧
    -- the integer sequences with the rule of Fibonacci
    ∀ a : ℕ → ℤ, (∀ n, a (n + 2) = a (n + 1) + a n) →
      ∀ n, 1 ≤ n → a n = Nat.fib n * a 1 + Nat.fib (n - 1) * a 0 := by
  refine ⟨fun R A _ _ _ J hJ => ?_, fun R A _ _ _ => ⟨fun x y => smul_add _ x y, fun a x => ?_⟩,
    fun a ha => Fibonacci.sequences ⟨a, ha⟩⟩
  · -- the action of `R` as a homomorphism to the ring of additive maps, and `J` as an element
    let φ : R →+* AddMonoid.End A := Module.toAddMonoidEnd R A
    let j : AddMonoid.End A := J
    have hj : ∀ a, j * φ a = φ a * j := fun a => AddMonoidHom.ext fun x => hJ a x
    let F := Universal.hom φ j hj
    refine ⟨Module.compHom A F, ⟨fun a x => ?_, fun x => ?_⟩, fun m hm => ?_⟩
    · exact DFunLike.congr_fun (Universal.hom_C φ j hj a) x
    · exact DFunLike.congr_fun (Universal.hom_X φ j hj) x
    · have h : @Module.toAddMonoidEnd R[X] A _ _ m = F := Universal.unique
        (fun a => (AddMonoidHom.ext fun x => hm.1 a x).trans (Universal.hom_C φ j hj a).symm)
        ((AddMonoidHom.ext fun x => hm.2 x).trans (Universal.hom_X φ j hj).symm)
      exact Module.ext' m _ fun p x => DFunLike.congr_fun (DFunLike.congr_fun h p) x
  · rw [smul_smul, smul_smul, X_mul_C]

end Arche.Developments.WhatGoesForX.Claim3
