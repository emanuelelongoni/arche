import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.LinearMap.DivisionRing

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.dimension.equal.two-for-one`,
stated in the pause on one equation.

`Module.finrank K V` is the dimension of `V`. Mathlib gives it the value 0 where the dimension is
infinite, so `finrank K V = n` with `n ≥ 1` says that `V` has the finite dimension `n`.
-/

/-- The kernel of a linear map to the scalars that is not 0 has dimension `n - 1`. -/
theorem finrank_ker {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank K V = n) {T : V →ₗ[K] K} (hT : T ≠ 0) :
    Module.finrank K (LinearMap.ker T) = n - 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hT), finrank_top, Module.finrank_self] at h
  omega

/-- The solutions in `K^n` of the one equation `a_1 x_1 + ... + a_n x_n = 0`, as a subspace. -/
def solutions {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) : Submodule K (Fin n → K) where
  carrier := {x | ∑ i, a i * x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : ∑ i, a i * x i = 0 := hx
    have hy' : ∑ i, a i * y i = 0 := hy
    simp [mul_add, Finset.sum_add_distrib, hx', hy']
  smul_mem' c x hx := by
    have hx' : ∑ i, a i * x i = 0 := hx
    simp [mul_left_comm _ c, ← Finset.mul_sum, hx']

/-- The claim `m3`, over every field `K`. -/
theorem certificate (K : Type*) [Field K] :
    -- the kernel of a linear map to the scalars that is not 0 has dimension `n - 1`
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (n : ℕ), 1 ≤ n → Module.finrank K V = n →
      ∀ T : V →ₗ[K] K, T ≠ 0 →
        FiniteDimensional K V ∧ Module.finrank K (LinearMap.ker T) = n - 1) ∧
    -- so the solutions of one equation whose coefficients are not all 0 have dimension `n - 1`
    (∀ (n : ℕ) (a : Fin n → K), (∃ i, a i ≠ 0) →
      (∀ x, x ∈ solutions a ↔ ∑ i, a i * x i = 0) ∧
      Module.finrank K (solutions a) = n - 1) := by
  refine ⟨fun V _ _ n hn hV T hT =>
    ⟨Module.finite_of_finrank_pos (by omega), finrank_ker hn hV hT⟩, ?_⟩
  rintro n a ⟨i, hi⟩
  refine ⟨fun x => Iff.rfl, ?_⟩
  let T : (Fin n → K) →ₗ[K] K := ∑ j, a j • LinearMap.proj j
  have hTx : ∀ x, T x = ∑ j, a j * x j := fun x => by simp [T]
  have hT : T ≠ 0 := fun h => hi (by
    have := hTx (Pi.single i 1)
    simpa [h, Pi.single_apply] using this.symm)
  have hker : solutions a = LinearMap.ker T := by
    ext x
    rw [LinearMap.mem_ker, hTx]
    exact Iff.rfl
  rw [hker]
  exact finrank_ker (by have := i.2; omega) (by simp) hT

end Arche.Developments.TwoForOne.Claim3
