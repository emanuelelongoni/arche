import Arche.Lessons.GroupProofs.ProductsSemidirect1.Shared

/-! The affine group of a line is sharply two-transitive. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.AffineLineTwoTransitive

open Shared

variable {F : Type*} [Field F]

/-- The two equations force `a = (v - u) / (y - x)` and `b = u - a x`. -/
theorem solve {x y : F} (hxy : x ≠ y) (u v a b : F) :
    a * x + b = u ∧ a * y + b = v ↔ a = (v - u) / (y - x) ∧ b = u - a * x := by
  have h : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  rw [eq_div_iff h]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h2 - h1, by linear_combination h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h2, by linear_combination h1 + h2⟩

theorem sharp {x y u v : F} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃! g : Aff F, g.1 x = u ∧ g.1 y = v := by
  have ha : (v - u) / (y - x) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 huv.symm) (sub_ne_zero.2 hxy.symm)
  refine ⟨aff (Units.mk0 _ ha) (u - (v - u) / (y - x) * x), ?_, fun g hg => ?_⟩
  · exact (solve hxy u v _ _).2 ⟨rfl, rfl⟩
  · obtain ⟨a, b, rfl⟩ := exists_aff g
    obtain ⟨h1, h2⟩ := (solve hxy u v _ _).1 hg
    exact aff_inj.2 ⟨Units.ext h1, by rw [h2, h1]⟩

/-- Certifies `grp.products.affine-line-sharp-two-transitivity.proof-solve-the-two-equations`. -/
theorem solveTheTwoEquations :
    (∀ x y u v : F, x ≠ y → u ≠ v → ∃! g : Aff F, g.1 x = u ∧ g.1 y = v) ∧
    (∀ g : Aff F, g ≠ 1 → {x : F | g.1 x = x}.Subsingleton) ∧
    (Finite F → Nat.card (Aff F) = Nat.card F * (Nat.card F - 1)) := by
  refine ⟨fun _ _ _ _ => sharp, fun g hg x hx y hy => ?_, fun _ => ?_⟩
  · by_contra hxy
    exact hg ((sharp hxy hxy).unique ⟨hx, hy⟩ ⟨rfl, rfl⟩)
  · rw [← Nat.card_congr affEquiv, Nat.card_prod, card_units_field, mul_comm]

end Arche.Lessons.GroupProofs.ProductsSemidirect1.AffineLineTwoTransitive
