import Mathlib.Basic.Nontrivial.Defs

set_option autoImplicit false

namespace Arche.Developments.RockScissorsPaper.Claim4

/-!
Certificate for the claim `m4` of `dev.alg.laws.derivation.rock-scissors-paper`, the problem "How
little is a group?". The set `G` carries a product `mul`, a map `inv` and an element `e`, and nothing
else is assumed.
-/

universe u

/-- The claim `m4`. -/
theorem certificate :
    -- the associative law, `ex = x` and `x⁻¹x = e` give `xx⁻¹ = e` and `xe = x`
    (∀ (G : Type u) (mul : G → G → G) (inv : G → G) (e : G),
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) → (∀ x, mul e x = x) →
        (∀ x, mul (inv x) x = e) → (∀ x, mul x (inv x) = e) ∧ ∀ x, mul x e = x) ∧
    -- on any set with at least two elements and any `e` in it, `xy = y` and `x⁻¹ = e` satisfy the
    -- associative law, `ex = x` and `xx⁻¹ = e`; but `xe = e`, which is not `x` if `x ≠ e`, and there
    -- is such an `x`
    (∀ (G : Type u) [Nontrivial G] (e : G) (mul : G → G → G) (inv : G → G), (∀ x y, mul x y = y) →
      (∀ x, inv x = e) →
        (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧ (∀ x, mul e x = x) ∧
        (∀ x, mul x (inv x) = e) ∧ (∀ x, mul x e = e) ∧ (∀ x, x ≠ e → mul x e ≠ x) ∧
        ∃ x, mul x e ≠ x) ∧
    -- so `xe = x` does not follow from the associative law, `ex = x` and `xx⁻¹ = e`
    ¬ ∀ (G : Type u) (mul : G → G → G) (inv : G → G) (e : G),
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) → (∀ x, mul e x = x) →
        (∀ x, mul x (inv x) = e) → ∀ x, mul x e = x := by
  have silly : ∀ (G : Type u) [Nontrivial G] (e : G) (mul : G → G → G) (inv : G → G),
      (∀ x y, mul x y = y) → (∀ x, inv x = e) →
        (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧ (∀ x, mul e x = x) ∧
        (∀ x, mul x (inv x) = e) ∧ (∀ x, mul x e = e) ∧ (∀ x, x ≠ e → mul x e ≠ x) ∧
        ∃ x, mul x e ≠ x := by
    intro G _ e mul inv hm hi
    have ne : ∀ x, x ≠ e → mul x e ≠ x := fun x hx => by rw [hm]; exact hx.symm
    obtain ⟨x, hx⟩ := exists_ne e
    exact ⟨fun x y z => by simp only [hm], fun x => hm _ _, fun x => by rw [hm, hi],
      fun x => hm _ _, ne, x, ne x hx⟩
  refine ⟨fun G mul inv e assoc one left => ?_, silly, fun h => ?_⟩
  · have right : ∀ x, mul x (inv x) = e := by
      intro x
      -- write `y` for `x⁻¹`, as the solution does
      generalize hy : inv x = y
      have yx : mul y x = e := hy ▸ left x
      calc mul x y = mul e (mul x y) := (one _).symm
        _ = mul (mul (inv y) y) (mul x y) := by rw [left]
        _ = mul (inv y) (mul (mul y x) y) := by rw [assoc, assoc y x y]
        _ = mul (inv y) (mul e y) := by rw [yx]
        _ = mul (inv y) y := by rw [one]
        _ = e := left y
    refine ⟨right, fun x => ?_⟩
    calc mul x e = mul x (mul (inv x) x) := by rw [left]
      _ = mul (mul x (inv x)) x := (assoc _ _ _).symm
      _ = mul e x := by rw [right]
      _ = x := one x
  · have : Nontrivial (ULift.{u} Bool) :=
      ⟨⟨true⟩, ⟨false⟩, fun h => Bool.noConfusion (congrArg ULift.down h)⟩
    obtain ⟨h1, h2, h3, -, -, x, hx⟩ := silly (ULift.{u} Bool) ⟨true⟩ (fun _ y => y)
      (fun _ => ⟨true⟩) (fun _ _ => rfl) fun _ => rfl
    exact hx (h _ (fun _ y => y) (fun _ => ⟨true⟩) ⟨true⟩ h1 h2 h3 x)

end Arche.Developments.RockScissorsPaper.Claim4
