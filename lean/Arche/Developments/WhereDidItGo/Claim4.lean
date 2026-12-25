import Arche.Lessons.First.G1Affine.LinesConverse

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim4

open Arche.Lessons.First.G1Affine.LinesConverse

/-!
Certificate for the claim `m4` of `dev.geo.affine.lines.where-did-it-go`, stated in the section
"Where is the square root of two?". The steps are those of `geo.affine.lines.proof`, which the page
follows: `fix_rat`, `aut_real_lt` and `aut_real`, where the last one takes a rational number between
`a` and `σ(a)`.
-/

/-- The claim `m4`. An automorphism is, as on the page, a bijection that respects sums and
products. -/
theorem certificate (σ : ℝ → ℝ) (hσ : Function.Bijective σ) (hadd : ∀ x y, σ (x + y) = σ x + σ y)
    (hmul : ∀ x y, σ (x * y) = σ x * σ y) :
    -- it fixes every rational number
    (∀ r : ℚ, σ r = r) ∧
    -- `σ(√2)² = 2`, and `σ(√2)` is not negative, so it is `√2`
    σ √2 ^ 2 = 2 ∧ 0 ≤ σ √2 ∧ σ √2 = √2 ∧
    -- the positive numbers are the squares of the numbers different from 0
    (∀ x : ℝ, 0 < x ↔ ∃ s : ℝ, s ≠ 0 ∧ x = s ^ 2) ∧
    -- positive numbers go to positive numbers, and the order is respected
    (∀ x, 0 < x → 0 < σ x) ∧ (∀ a b, a < b → σ a < σ b) ∧
    -- it is the identity
    ∀ a, σ a = a := by
  let e : ℝ ≃+* ℝ := { Equiv.ofBijective σ hσ with map_mul' := hmul, map_add' := hadd }
  have hrat : ∀ r : ℚ, σ r = r := fix_rat e
  have hsq : σ √2 ^ 2 = 2 := by
    rw [sq, ← hmul, Real.mul_self_sqrt (by norm_num)]
    exact_mod_cast hrat 2
  have hpos : ∀ x, 0 < x → 0 < σ x := fun x hx => by
    have h1 : σ 0 < σ x := aut_real_lt e hx
    rwa [show σ 0 = 0 from map_zero e] at h1
  have h0 : 0 < σ √2 := hpos _ (Real.sqrt_pos.2 (by norm_num))
  refine ⟨hrat, hsq, h0.le, ?_, fun x => ⟨fun hx => ?_, ?_⟩, hpos, fun a b => aut_real_lt e,
    fun a => ?_⟩
  · calc σ √2 = √(σ √2 ^ 2) := (Real.sqrt_sq h0.le).symm
      _ = √2 := by rw [hsq]
  · exact ⟨√x, (Real.sqrt_pos.2 hx).ne', (Real.sq_sqrt hx.le).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact sq_pos_of_ne_zero hs
  · exact congrArg (fun u : ℝ ≃+* ℝ => u a) (aut_real e)

end Arche.Developments.WhereDidItGo.Claim4
