import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the margin note "You have seen this proof". The proof is the one of the note: take the least
positive exponent and divide by it with remainder.
-/

/-- The claim `m2`: if some positive power of `g` is the identity, there is a smallest positive
integer `d` with `g ^ d = 1`, and the integers `k` with `g ^ k = 1` are the multiples of `d`. -/
theorem certificate (G : Type*) [Group G] (g : G) (h : ∃ k : ℤ, 0 < k ∧ g ^ k = 1) :
    ∃ d : ℤ, IsLeast {k : ℤ | 0 < k ∧ g ^ k = 1} d ∧ ∀ k : ℤ, g ^ k = 1 ↔ d ∣ k := by
  obtain ⟨d, ⟨pos, hd⟩, least⟩ := Int.exists_least_of_bdd ⟨0, fun _ hz => hz.1.le⟩ h
  refine ⟨d, ⟨⟨pos, hd⟩, fun k hk => least k hk⟩, fun k => ⟨fun hk => ?_, ?_⟩⟩
  · -- the remainder `r` also has `g ^ r = 1`, and it is smaller than `d`
    have hr : g ^ (k % d) = 1 := by
      have := hk
      rwa [← Int.mul_ediv_add_emod k d, zpow_add, zpow_mul, hd, one_zpow, one_mul] at this
    refine Int.dvd_of_emod_eq_zero ?_
    by_contra hne
    have := least (k % d) ⟨lt_of_le_of_ne (Int.emod_nonneg k pos.ne') (Ne.symm hne), hr⟩
    exact absurd (Int.emod_lt_of_pos k pos) (not_lt.mpr this)
  · rintro ⟨q, rfl⟩
    rw [zpow_mul, hd, one_zpow]

end Arche.Developments.OneEquationOrNone.Claim2
