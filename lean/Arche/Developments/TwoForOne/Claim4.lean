import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.dimension.equal.two-for-one`,
stated in the section "Where it stops".

`ℕ →₀ K` is the space of the sequences `a 0, a 1, a 2, ...` with entries in `K` of which only
finitely many are different from 0.
-/

/-- The shift `T (a_0, a_1, ...) = (0, a_0, a_1, ...)`. -/
noncomputable def shift (K : Type*) [Field K] : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.lmapDomain K K Nat.succ

/-- The map `S (a_0, a_1, a_2, ...) = (a_1, a_2, ...)` that drops the first entry. -/
noncomputable def drop (K : Type*) [Field K] : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.lcomapDomain Nat.succ Nat.succ_injective

variable {K : Type*} [Field K]

theorem shift_zero (a : ℕ →₀ K) : shift K a 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range a 0 (by rintro ⟨n, hn⟩; exact Nat.succ_ne_zero n hn)

theorem shift_succ (a : ℕ →₀ K) (n : ℕ) : shift K a (n + 1) = a n :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective a n

theorem drop_apply (a : ℕ →₀ K) (n : ℕ) : drop K a n = a (n + 1) := rfl

theorem drop_shift (a : ℕ →₀ K) : drop K (shift K a) = a :=
  Finsupp.ext fun n => by rw [drop_apply, shift_succ]

/-- The claim `m4`, over every field `K`. The sequence `(1, 0, 0, ...)` is `Finsupp.single 0 1`. -/
theorem certificate (K : Type*) [Field K] :
    -- the entries of `T a` and of `S a`
    (∀ a : ℕ →₀ K, shift K a 0 = 0 ∧ ∀ n, shift K a (n + 1) = a n) ∧
    (∀ (a : ℕ →₀ K) (n : ℕ), drop K a n = a (n + 1)) ∧
    -- `T` is injective and does not reach `(1, 0, 0, ...)`
    Function.Injective (shift K) ∧ (∀ a, shift K a ≠ Finsupp.single 0 1) ∧
    -- `S` is surjective and not injective
    Function.Surjective (drop K) ∧ ¬ Function.Injective (drop K) ∧
    -- `S T = 1` and `T S` is not 1
    drop K ∘ₗ shift K = LinearMap.id ∧ shift K ∘ₗ drop K ≠ LinearMap.id ∧
    -- an injective map from a finite set to itself is surjective
    (∀ (X : Type*) [Finite X] (f : X → X), Function.Injective f → Function.Surjective f) ∧
    -- `n ↦ n + 1` on `0, 1, 2, ...` is injective and does not reach 0
    (Function.Injective (fun n : ℕ => n + 1) ∧ ∀ n : ℕ, n + 1 ≠ 0) := by
  have hS : drop K (Finsupp.single 0 1) = 0 := Finsupp.ext fun n => by
    rw [drop_apply, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n)]; rfl
  have h1 : (Finsupp.single 0 1 : ℕ →₀ K) ≠ 0 := by simp
  refine ⟨fun a => ⟨shift_zero a, shift_succ a⟩, drop_apply,
    Function.LeftInverse.injective drop_shift, fun a h => ?_,
    Function.RightInverse.surjective drop_shift, fun h => ?_, LinearMap.ext drop_shift,
    fun h => ?_, fun X _ f hf => Finite.surjective_of_injective hf, Nat.succ_injective,
    Nat.succ_ne_zero⟩
  · have := shift_zero a
    rw [h] at this
    simp at this
  · exact h1 (h (by rw [hS, map_zero]))
  · have := LinearMap.congr_fun h (Finsupp.single 0 1)
    rw [LinearMap.comp_apply, hS, map_zero] at this
    exact h1 this.symm

end Arche.Developments.TwoForOne.Claim4
