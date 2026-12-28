import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinInvariantFlagPointLinePlane1.Rotate

open MulAction

theorem rotate {n p : ℕ} (hp : p.Prime) (A : Matrix (Fin n) (Fin n) ℕ) :
    Nat.card {w : ZMod p → Fin n // ∀ i, A (w i) (w (i+1)) = 1} ≡
    Nat.card {x : Fin n // A x x = 1} [MOD p] := by
  let := Fact.mk hp
  let C := Multiplicative (ZMod p)
  let W := {w : ZMod p → Fin n // ∀ i, A (w i) (w (i+1)) = 1}
  let shift : C → W → W := fun g w =>
    ⟨fun i => w.val (g.toAdd + i), fun i => by
      simpa only [add_assoc] using w.property (g.toAdd + i)⟩
  let act : MulAction C W := {
    smul := shift
    one_smul := fun w => Subtype.ext (funext fun i => congrArg w.val (zero_add i))
    mul_smul := fun g h w => Subtype.ext (funext fun i => congrArg w.val
      (show g.toAdd + h.toAdd + i = h.toAdd + (g.toAdd + i) by abel)) }
  have constant (w : fixedPoints C W) (i : ZMod p) : w.val.val i = w.val.val 0 := by
    have h := congrFun (congrArg Subtype.val (w.property (Multiplicative.ofAdd i))) 0
    change w.val.val (i + 0) = w.val.val 0 at h
    rwa [add_zero] at h
  let e : fixedPoints C W ≃ {x : Fin n // A x x = 1} := {
    toFun := fun w => ⟨w.val.val 0, by
      have h := w.val.property 0
      rwa [constant w (0+1)] at h⟩
    invFun := fun x => ⟨⟨fun _ => x.val, fun _ => x.property⟩, fun _ => rfl⟩
    left_inv := fun w => Subtype.ext (Subtype.ext (funext fun i => (constant w i).symm))
    right_inv := fun _ => rfl }
  have hC : IsPGroup p C := IsPGroup.of_card (n := 1) (by
    rw [pow_one]; exact Nat.card_zmod p)
  rw [← Nat.card_congr e]
  exact hC.card_modEq_card_fixedPoints W

end Arche.Lessons.Astra.ClaimsDevLinInvariantFlagPointLinePlane1.Rotate
