import Mathlib.Algebra.Module.Submodule.Ker

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.spaces.solutions.one-and-all`, stated in
"Every solution can be the first".
-/

/-- The claim `m4`. -/
theorem certificate (K V Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] (T : V →ₗ[K] Y) :
    -- for `b ≠ 0` the solutions do not contain 0, and so they are not a subspace
    (∀ b : Y, b ≠ 0 → (0 : V) ∉ {v | T v = b}) ∧
    (∀ b : Y, b ≠ 0 → ¬ ∃ W : Submodule K V, (W : Set V) = {v | T v = b}) ∧
    -- the sum of a solution for `b` and one for `b'` is a solution for `b + b'`
    (∀ (b b' : Y) (v v' : V), T v = b → T v' = b' → T (v + v') = b + b') ∧
    -- from any solution to any other there is exactly one step in the kernel
    (∀ (b : Y) (v v' : V), T v = b → T v' = b → ∃! k, k ∈ LinearMap.ker T ∧ v + k = v') := by
  have h0 : ∀ b : Y, b ≠ 0 → (0 : V) ∉ {v | T v = b} :=
    fun b hb h => hb ((map_zero T).symm.trans h).symm
  refine ⟨h0, fun b hb => ?_, fun b b' v v' h h' => by rw [map_add, h, h'],
    fun b v v' h h' => ⟨v' - v, ⟨?_, add_sub_cancel v v'⟩, ?_⟩⟩
  · rintro ⟨W, hW⟩
    exact h0 b hb (hW ▸ W.zero_mem)
  · rw [LinearMap.mem_ker, map_sub, h, h', sub_self]
  · rintro k ⟨-, rfl⟩
    exact (add_sub_cancel_left v k).symm

end Arche.Developments.OneAndAll.Claim4
