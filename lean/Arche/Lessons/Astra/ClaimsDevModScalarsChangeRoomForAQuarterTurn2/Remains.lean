import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Remains
open MeasureTheory Set Real Filter Topology
noncomputable section

open TensorProduct
open scoped Pointwise

lemma cyclic (n : ℕ) : Nat.card (ZMod n ⊗[ℤ] ZMod 12) *
    Nat.card {x : ZMod 12 // ∃ y : ZMod 12, (n : ZMod 12)*y = x} = 12 := by
  let I := Ideal.span {(n : ℤ)}
  let L := I • (⊤ : Submodule ℤ (ZMod 12))
  let e : ZMod n ≃ₗ[ℤ] (ℤ ⧸ I) := (Int.quotientSpanNatEquivZMod n).symm.toAddEquiv.toIntLinearEquiv
  let w := (TensorProduct.congr e (LinearEquiv.refl ℤ (ZMod 12))).trans
    (quotTensorEquivQuotSMul (ZMod 12) I)
  have hc : Nat.card L = Nat.card {x : ZMod 12 // ∃ y : ZMod 12, (n : ZMod 12)*y = x} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl (ZMod 12))
    intro x
    simp [L,I,Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists,
      zsmul_eq_mul]
  rw [Nat.card_congr w.toEquiv,← hc,← Submodule.card_eq_card_quotient_mul_card,Nat.card_zmod]

theorem certificate :
    Nat.card (ℚ ⊗[ℤ] ZMod 12) = 1 ∧ Nat.card (ZMod 8 ⊗[ℤ] ZMod 12) = 4 ∧
    Nat.card (ZMod 5 ⊗[ℤ] ZMod 12) = 1 ∧ Nat.card (ZMod 6 ⊗[ℤ] ℤ) = 6 := by
  have zero (z : ℚ ⊗[ℤ] ZMod 12) : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [ha,hb,add_zero]
    | tmul q x =>
      have eq : (12:ℤ) • (q/12) = q := by norm_num [zsmul_eq_mul]; ring
      rw [← eq,smul_tmul,show (12:ℤ) • x = 0 from (by decide : ∀ y : ZMod 12, (12:ℤ) • y = 0) x,
        tmul_zero]
  have a := cyclic 8
  have b := cyclic 5
  rw [Nat.card_eq_fintype_card (α := {x : ZMod 12 // ∃ y : ZMod 12, (↑(8:ℕ): ZMod 12)*y = x})] at a
  rw [Nat.card_eq_fintype_card (α := {x : ZMod 12 // ∃ y : ZMod 12, (↑(5:ℕ): ZMod 12)*y = x})] at b
  have ha : Fintype.card {x : ZMod 12 // ∃ y : ZMod 12, (↑(8:ℕ): ZMod 12)*y = x} = 3 := by decide
  have hb : Fintype.card {x : ZMod 12 // ∃ y : ZMod 12, (↑(5:ℕ): ZMod 12)*y = x} = 12 := by decide
  rw [ha] at a
  rw [hb] at b
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (zero x).trans (zero y).symm⟩,inferInstance⟩,
    by omega, by omega, (Nat.card_congr (TensorProduct.rid ℤ (ZMod 6)).toEquiv).trans (Nat.card_zmod _)⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Remains
