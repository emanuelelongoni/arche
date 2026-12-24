import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check08

/-- There is a ring map `ZMod 12 → ZMod n` for `n = 1, 4, 6` and none for `n = 5, 8`. -/
theorem certificate :
    Nonempty (ZMod 12 →+* ZMod 1) ∧
    Nonempty (ZMod 12 →+* ZMod 4) ∧
    ¬ Nonempty (ZMod 12 →+* ZMod 5) ∧
    Nonempty (ZMod 12 →+* ZMod 6) ∧
    ¬ Nonempty (ZMod 12 →+* ZMod 8) := by
  have none (n : ℕ) (hn : (12 : ZMod n) ≠ 0) : ¬ Nonempty (ZMod 12 →+* ZMod n) := by
    rintro ⟨f⟩
    apply hn
    have h : (12 : ZMod 12) = 0 := by decide
    simpa [h, eq_comm] using map_ofNat f 12
  exact ⟨⟨ZMod.castHom (by decide : 1 ∣ 12) (ZMod 1)⟩,
    ⟨ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)⟩,
    none 5 (by decide),
    ⟨ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6)⟩,
    none 8 (by decide)⟩

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check08
