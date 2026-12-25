import Arche.Developments.MissingBorder.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"A sheet that cannot exist", on cutting.
The descent itself is `no_sheet` in `Basic.lean`; it uses no parity and no factorisation.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- two squares cut from a sheet of `P` by `Q` on the border leave a smaller one on the border
    (∀ P Q : ℤ, 0 < P → 0 < Q → P ^ 2 = 2 * Q ^ 2 →
      (Q < P ∧ P < 2 * Q) ∧ 0 < 2 * Q - P ∧ 0 < P - Q ∧
        (2 * Q - P) ^ 2 = 2 * (P - Q) ^ 2 ∧ P - Q < Q) ∧
    -- so there is none
    (¬ ∃ P Q : ℤ, 0 < P ∧ 0 < Q ∧ P ^ 2 = 2 * Q ^ 2) ∧
    -- the calculation
    (∀ P Q : ℤ, (2 * Q - P) ^ 2 - 2 * (P - Q) ^ 2 = -(P ^ 2 - 2 * Q ^ 2)) :=
  ⟨fun _ _ => cut, fun ⟨P, Q, p, q, h⟩ => no_sheet _ P Q rfl p q h, fun _ _ => by ring⟩

end Arche.Developments.MissingBorder.Claim2
