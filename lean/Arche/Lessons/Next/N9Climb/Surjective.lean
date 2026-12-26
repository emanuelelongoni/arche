import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic

/-!
# Onto means one to one if nothing climbs for ever

Certificate for `ring.climb.surjective.proof`: the kernels of the powers of the map climb.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.Surjective

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every sequence `N 0 ⊆ N 1 ⊆ ⋯` of submodules becomes constant. -/
def ClimbsStop (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : ℕ → Submodule R M, (∀ k, N k ≤ N (k + 1)) → ∃ n, ∀ m, n ≤ m → N m = N n

/-- The kernels of the powers form a climb. -/
theorem ker_pow_le (f : M →ₗ[R] M) (k : ℕ) :
    LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [pow_succ', mul_apply_eq_comp, hx, map_zero]

/-- Step 1. Two consecutive kernels agree. -/
theorem kernels_agree (h : ClimbsStop R M) (f : M →ₗ[R] M) :
    ∃ n, 1 ≤ n ∧ LinearMap.ker (f ^ n) = LinearMap.ker (f ^ (n + 1)) := by
  obtain ⟨n, hn⟩ := h (fun k => LinearMap.ker (f ^ (k + 1))) (fun k => ker_pow_le f (k + 1))
  exact ⟨n + 1, by omega, (hn (n + 1) (by omega)).symm⟩

/-- The powers of a surjective map are surjective. -/
theorem pow_surjective (f : M →ₗ[R] M) (hf : Function.Surjective f) (n : ℕ) :
    Function.Surjective (f ^ n) := by
  induction n with
  | zero => exact fun x => ⟨x, rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨y, rfl⟩ := hf x
    obtain ⟨z, rfl⟩ := ih y
    exact ⟨z, by rw [pow_succ', mul_apply_eq_comp]⟩

/-- Step 2. An element that `f` sends to `0` is `0`. -/
theorem eq_zero (h : ClimbsStop R M) (f : M →ₗ[R] M) (hf : Function.Surjective f) (x : M)
    (hx : f x = 0) : x = 0 := by
  obtain ⟨n, -, hn⟩ := kernels_agree h f
  obtain ⟨y, rfl⟩ := pow_surjective f hf n x
  have hy : y ∈ LinearMap.ker (f ^ (n + 1)) := by
    rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, hx]
  rw [← hn] at hy
  exact hy

/-- `ring.climb.surjective.proof`: if every climb of submodules of `M` stops, then every surjective
linear map of `M` to itself is injective. -/
theorem surjective (h : ClimbsStop R M) (f : M →ₗ[R] M) (hf : Function.Surjective f) :
    Function.Injective f := by
  intro x y hxy
  exact sub_eq_zero.mp (eq_zero h f hf (x - y) (by rw [map_sub, hxy, sub_self]))

end Arche.Lessons.Next.N9Climb.Surjective
