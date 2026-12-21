import Mathlib

namespace Arche.Lessons.Actions.TransporterSides
open MulAction

variable {G X : Type*} [Group G] [MulAction G X]

-- grp.actions.transporter-is-right-coset.proof-conjugate-the-stabiliser
theorem transporterSides (x : X) (h : G) :
    {g : G | g • x = h • x} = (fun s => h * s) '' (stabilizer G x : Set G) ∧
    (fun s => h * s) '' (stabilizer G x : Set G) =
      (fun s => s * h) '' (stabilizer G (h • x) : Set G) := by
  constructor
  · ext g
    constructor
    · intro hg
      exact ⟨h⁻¹ * g, mem_stabilizer_iff.mpr (by
        rw [mul_smul, show g • x = h • x from hg, inv_smul_smul]), mul_inv_cancel_left _ _⟩
    · rintro ⟨s, hs, rfl⟩
      change (h * s) • x = h • x
      rw [mul_smul, mem_stabilizer_iff.mp hs]
  · rw [stabilizer_smul_eq_stabilizer_map_conj]
    ext g
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨h * s * h⁻¹, ⟨s, hs, rfl⟩, inv_mul_cancel_right _ _⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (inv_mul_cancel_right (h * s) h).symm⟩

end Arche.Lessons.Actions.TransporterSides
