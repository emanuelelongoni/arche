import Mathlib.Algebra.Group.Action.Defs
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check05

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-05`.

For a group `G` acting on `X`, a point `x₁ = a • x₀` and `y = g • x₁`, the coordinate of `y`
from `x₀` is `g * a` (for a free action it is the unique `k` with `y = k • x₀`).
The three wrong options `a * g`, `g * a⁻¹`, `a⁻¹ * g * a` fail in the torsor `S₃` acting on itself
by left multiplication (with `x₀ = 1`), which is free.
The remark of the explanation is the identity `1 • (a • x₀) = a • x₀`.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- Correct answer, any group and any action: `g • (a • x₀) = (g * a) • x₀`. -/
theorem coordinate_eq {G X : Type} [Group G] [MulAction G X] (g a : G) (x₀ : X) :
    g • (a • x₀) = (g * a) • x₀ :=
  (mul_smul g a x₀).symm

/-- For a free action the coordinate is unique, so it is `g * a`. -/
theorem coordinate_unique {G X : Type} [Group G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (g a k : G) (x₀ : X)
    (h : g • (a • x₀) = k • x₀) : k = g * a := by
  rw [coordinate_eq] at h
  have h2 : (k⁻¹ * (g * a)) • x₀ = x₀ := by
    rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  have h3 := hfree _ _ h2
  exact inv_mul_eq_one.mp h3

/-- `S₃` acts freely on itself by left multiplication. -/
theorem S3_free : ∀ g x : S3, g * x = x → g = 1 := by
  intro g x h
  exact mul_eq_right.mp h

/-- Option `a g` is wrong. -/
theorem option_ag_wrong : ∃ a g : S3, g * (a * 1) ≠ (a * g) * 1 := by decide

/-- Option `g a⁻¹` is wrong. -/
theorem option_gainv_wrong : ∃ a g : S3, g * (a * 1) ≠ (g * a⁻¹) * 1 := by decide

/-- Option `a⁻¹ g a` is wrong. -/
theorem option_ainvga_wrong : ∃ a g : S3, g * (a * 1) ≠ (a⁻¹ * g * a) * 1 := by decide

/-- The point `x₁` (coordinate `1` from `x₁`) has coordinate `a` from `x₀`. -/
theorem origin_point {G X : Type} [Group G] [MulAction G X] (a : G) (x₀ : X) :
    (1 : G) • (a • x₀) = a • x₀ :=
  one_smul G _

/-- The certificate for check 05. -/
theorem certificate :
    (∀ (G X : Type) [Group G] [MulAction G X] (g a : G) (x₀ : X),
        g • (a • x₀) = (g * a) • x₀ ∧
        ((∀ (g : G) (x : X), g • x = x → g = 1) →
          ∀ k : G, g • (a • x₀) = k • x₀ → k = g * a)) ∧
    (∀ g x : S3, g * x = x → g = 1) ∧
    (∃ a g : S3, g * (a * 1) ≠ (a * g) * 1) ∧
    (∃ a g : S3, g * (a * 1) ≠ (g * a⁻¹) * 1) ∧
    (∃ a g : S3, g * (a * 1) ≠ (a⁻¹ * g * a) * 1) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (a : G) (x₀ : X),
        (1 : G) • (a • x₀) = a • x₀) :=
  ⟨fun _ _ _ _ g a x₀ =>
      ⟨coordinate_eq g a x₀, fun hfree k hk => coordinate_unique hfree g a k x₀ hk⟩,
    S3_free, option_ag_wrong, option_gainv_wrong, option_ainvga_wrong,
    fun _ _ _ _ a x₀ => origin_point a x₀⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check05
