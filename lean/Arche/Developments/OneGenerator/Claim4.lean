import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.first.cyclic.one-element`, stated in the section
"What the walk forgets". The ring need not be commutative, and modules are left modules.
-/

/-- The claim `m4`. -/
theorem certificate (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (x : M) :
    -- `rx = sx` exactly when `(r - s)x = 0`
    (∀ r s : R, r • x = s • x ↔ (r - s) • x = 0) ∧
    -- the `r` with `rx = sx` are the coset `s + ann(x)`
    (∀ s : R, {r : R | r • x = s • x} = {r | ∃ a : R, a • x = 0 ∧ r = s + a}) ∧
    -- and `ann(x)` is a left ideal
    ∃ I : Submodule R R, (I : Set R) = {a | a • x = 0} := by
  have h : ∀ r s : R, r • x = s • x ↔ (r - s) • x = 0 := fun r s => by
    rw [sub_smul, sub_eq_zero]
  refine ⟨h, fun s => Set.ext fun r => ⟨fun hr => ⟨r - s, (h r s).1 hr, by abel⟩, ?_⟩,
    ⟨⟨⟨{a | a • x = 0}, fun {a b} ha hb => ?_⟩, zero_smul R x⟩, fun t a ha => ?_⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    change (s + a) • x = s • x
    rw [add_smul, ha, add_zero]
  · change (a + b) • x = 0
    rw [add_smul, show a • x = 0 from ha, show b • x = 0 from hb, add_zero]
  · change (t * a) • x = 0
    rw [mul_smul, show a • x = 0 from ha, smul_zero]

end Arche.Developments.OneGenerator.Claim4
