import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check07

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-07`.

For `G` acting on `X`, `x y : X` with the transporter `T = {g | g • x = y}` non-empty, the
elements `a` with `a * g ∈ T` for every `g ∈ T` are exactly the stabiliser of `y` (option `G_y`),
and, on the right, the elements `s` with `g * s ∈ T` for every `g ∈ T` are exactly the stabiliser
of `x`. In `S₃` acting on `Fin 3` (points `1,2,3` are `0,1,2`) with `x = 0`, `y = 1`, the options
`G_x`, `G_x ∩ G_y` and `G` are refuted by explicit elements. The subgroups `G_x`, `G_y` are
described as explicit sets of permutations (`g 0 = 0 ↔ g = 1 ∨ g = swap 1 2`, and so on), not as
`Subgroup` terms.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The correct answer, in general: left multiplication by `a` sends `T` into `T` iff `a • y = y`. -/
theorem left_stabiliser {G X : Type} [Group G] [MulAction G X] (x y : X)
    (hT : ∃ g : G, g • x = y) :
    ∀ a : G, (∀ g : G, g • x = y → (a * g) • x = y) ↔ a • y = y := by
  obtain ⟨g₀, hg₀⟩ := hT
  intro a
  constructor
  · intro h
    have := h g₀ hg₀
    rwa [mul_smul, hg₀] at this
  · intro h g hg
    rw [mul_smul, hg]
    exact h

/-- The explanation's right-hand statement, in general: `g ↦ g * s` preserves `T` iff `s • x = x`. -/
theorem right_stabiliser {G X : Type} [Group G] [MulAction G X] (x y : X)
    (hT : ∃ g : G, g • x = y) :
    ∀ s : G, (∀ g : G, g • x = y → (g * s) • x = y) ↔ s • x = x := by
  obtain ⟨g₀, hg₀⟩ := hT
  intro s
  constructor
  · intro h
    have h1 := h g₀ hg₀
    rw [mul_smul] at h1
    exact MulAction.injective g₀ (h1.trans hg₀.symm)
  · intro h g hg
    rw [mul_smul, h, hg]

/-- `T = {(1 2), (1 2 3)}` in `S₃` for `x = 1`, `y = 2`. -/
theorem transporter_S3 :
    ∀ g : S3, g 0 = 1 ↔ (g = Equiv.swap 0 1 ∨ g = finRotate 3) := by decide

/-- `G_x = {e, (2 3)}`. -/
theorem stabiliser_x_S3 :
    ∀ g : S3, g 0 = 0 ↔ (g = 1 ∨ g = Equiv.swap 1 2) := by decide

/-- `G_y = {e, (1 3)}`. -/
theorem stabiliser_y_S3 :
    ∀ g : S3, g 1 = 1 ↔ (g = 1 ∨ g = Equiv.swap 0 2) := by decide

/-- Option `G_x` is wrong (and `G` too): `(2 3)` fixes the point `1` and `(1 2) ∈ T`, but
`(2 3)(1 2)` does not send `1` to `2`, and equals `(1 3 2) = (1 2 3)⁻¹`. -/
theorem option_Gx_wrong :
    Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧
    ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : S3) 0) ≠ 1 ∧
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = (finRotate 3)⁻¹ := by decide

/-- Option "all of `G`" is wrong: the same witness `(2 3)` does not send `T` into `T`. -/
theorem option_G_wrong :
    ¬ ∀ a : S3, ∀ g : S3, g 0 = 1 → (a * g) 0 = 1 := by decide

/-- Option `G_x ∩ G_y` is wrong: `(1 3)` sends `T` into `T`, but does not fix `1`; and
`G_x ∩ G_y` is trivial; also `(1 3)(1 2) = (1 2 3)`. -/
theorem option_Gx_inter_Gy_wrong :
    (∀ g : S3, g 0 = 1 → ((Equiv.swap (0 : Fin 3) 2 * g : S3) 0) = 1) ∧ Equiv.swap (0 : Fin 3) 2 0 ≠ 0 ∧
    (∀ g : S3, g 0 = 0 → g 1 = 1 → g = 1) ∧
    Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 := by decide

/-- The certificate for check 07. -/
theorem certificate :
    (∀ (G X : Type) [Group G] [MulAction G X] (x y : X), (∃ g : G, g • x = y) →
      ∀ a : G, (∀ g : G, g • x = y → (a * g) • x = y) ↔ a • y = y) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (x y : X), (∃ g : G, g • x = y) →
      ∀ s : G, (∀ g : G, g • x = y → (g * s) • x = y) ↔ s • x = x) ∧
    (∀ g : S3, g 0 = 1 ↔ (g = Equiv.swap 0 1 ∨ g = finRotate 3)) ∧
    (∀ g : S3, g 0 = 0 ↔ (g = 1 ∨ g = Equiv.swap 1 2)) ∧
    (∀ g : S3, g 1 = 1 ↔ (g = 1 ∨ g = Equiv.swap 0 2)) ∧
    (Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : S3) 0) ≠ 1 ∧
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = (finRotate 3)⁻¹) ∧
    (¬ ∀ a : S3, ∀ g : S3, g 0 = 1 → (a * g) 0 = 1) ∧
    ((∀ g : S3, g 0 = 1 → ((Equiv.swap (0 : Fin 3) 2 * g : S3) 0) = 1) ∧ Equiv.swap (0 : Fin 3) 2 0 ≠ 0 ∧
      (∀ g : S3, g 0 = 0 → g 1 = 1 → g = 1) ∧
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3) :=
  ⟨fun _ _ _ _ x y hT => left_stabiliser x y hT, fun _ _ _ _ x y hT => right_stabiliser x y hT,
    transporter_S3, stabiliser_x_S3, stabiliser_y_S3, option_Gx_wrong, option_G_wrong,
    option_Gx_inter_Gy_wrong⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check07
