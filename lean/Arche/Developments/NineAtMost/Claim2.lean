import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Ring.Basic

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.few-divisors.nine-at-most`, stated in the section
"One small accident".

The set of all `y a` is the range of the map `y ↦ y a`, and `Nat.card` and `Set.ncard` count.
-/

/-- The claim `m2`. -/
theorem certificate (R : Type*) [Ring R] (a : R) :
    -- if the values `y a` and the `y` with `y a = 0` are finitely many, then `R` is finite
    ((Set.range fun y : R => y * a).Finite → {y : R | y * a = 0}.Finite →
      Finite R ∧
        -- and its size is the product of the two numbers
        Nat.card R = (Set.range fun y : R => y * a).ncard * {y : R | y * a = 0}.ncard) ∧
    -- the `y` with the same value as `y'` are the `y' + k` with `k a = 0`,
    (∀ y' : R, {y : R | y * a = y' * a} = (fun k => y' + k) '' {y : R | y * a = 0}) ∧
    -- and there are as many of them as there are such `k`, also if there are infinitely many
    (∀ y' : R, Nonempty ({y : R | y * a = y' * a} ≃ {y : R | y * a = 0})) ∧
    ∀ y' : R, {y : R | y * a = y' * a}.ncard = {y : R | y * a = 0}.ncard := by
  have fibre : ∀ y' : R, {y : R | y * a = y' * a} = (fun k => y' + k) '' {y : R | y * a = 0} := by
    intro y'
    ext y
    constructor
    · intro hy
      exact ⟨y - y', (sub_mul y y' a).trans (sub_eq_zero.mpr hy), add_sub_cancel y' y⟩
    · rintro ⟨k, hk, rfl⟩
      exact (add_mul y' k a).trans (by rw [show k * a = 0 from hk, add_zero])
  refine ⟨fun hI hK => ?_, fibre, fun y' => ?_, fun y' => ?_⟩
  · let f : R →+ R := AddMonoidHom.mulRight a
    have hker : Nat.card f.ker = {y : R | y * a = 0}.ncard := rfl
    have hran : Nat.card f.range = (Set.range fun y : R => y * a).ncard := rfl
    have count : Nat.card R =
        (Set.range fun y : R => y * a).ncard * {y : R | y * a = 0}.ncard := by
      rw [← hker, ← hran, ← AddSubgroup.index_ker, mul_comm, AddSubgroup.card_mul_index]
    refine ⟨Nat.finite_of_card_ne_zero ?_, count⟩
    rw [count]
    exact mul_ne_zero (Set.ncard_ne_zero_of_mem ⟨0, rfl⟩ hI)
      (Set.ncard_ne_zero_of_mem (a := 0) (zero_mul a) hK)
  · rw [fibre y']
    exact ⟨(Equiv.Set.image _ _ (add_right_injective y')).symm⟩
  · rw [fibre y', Set.ncard_image_of_injective _ (add_right_injective y')]

end Arche.Developments.NineAtMost.Claim2
