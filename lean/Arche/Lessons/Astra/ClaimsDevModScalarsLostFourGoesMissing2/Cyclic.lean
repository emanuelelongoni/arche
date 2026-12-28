import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing2.Cyclic
open MeasureTheory Set Real Filter Topology
noncomputable section

open TensorProduct
open scoped Pointwise

def quot (n : ℕ) (A : Type) [AddCommGroup A] :
    ZMod n ⊗[ℤ] A ≃ₗ[ℤ] A ⧸ ((n:ℤ) • (⊤ : Submodule ℤ A)) := by
  let I := Ideal.span {(n:ℤ)}
  let e : ZMod n ≃ₗ[ℤ] (ℤ ⧸ I) := (Int.quotientSpanNatEquivZMod n).symm.toAddEquiv.toIntLinearEquiv
  exact ((TensorProduct.congr e (LinearEquiv.refl ℤ A)).trans
    (quotTensorEquivQuotSMul A I)).trans (Submodule.quotEquivOfEq _ _
      (Submodule.ideal_span_singleton_smul _ _))

lemma count (m n : ℕ) [NeZero n] :
    Nat.card {x : ZMod n // m • x = 0} = n.gcd m := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod n) m
  rw [Nat.card_zmod] at h
  exact h

theorem lost :
    Nat.card {x : ZMod 15 // (10:ℕ) • x = 0} = 5 ∧
    Nat.card {x : ZMod 14 // (9:ℕ) • x = 0} = 1 ∧
    Nat.card {x : ZMod 32 // (12:ℕ) • x = 0} = 4 ∧
    Nat.card {x : ZMod 9 // (9:ℕ) • x = 0} = 9 := by
  simp only [count]
  decide

lemma size (m n : ℕ) [NeZero n] : Nat.card (ZMod m ⊗[ℤ] ZMod n) = n.gcd m := by
  let f := (m:ℤ) • (LinearMap.id : ZMod n →ₗ[ℤ] ZMod n)
  have range : LinearMap.range f = (m:ℤ) • (⊤ : Submodule ℤ (ZMod n)) := by
    ext x
    simp [Submodule.mem_smul_pointwise_iff_exists,f]
  have ker : Nat.card (LinearMap.ker f) = n.gcd m := by
    rw [← count]
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    simp [f]
  rw [Nat.card_congr (quot m (ZMod n)).toEquiv,← range,← ker]
  have a := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv,mul_comm] at a
  have b := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  exact mul_left_cancel₀ (Nat.card_pos (α := LinearMap.range f)).ne' (b.symm.trans a)

theorem certificate :
    Nat.card (ZMod 12 ⊗[ℤ] ZMod 8) = 4 ∧ Nat.card (ZMod 9 ⊗[ℤ] ZMod 10) = 1 ∧
    Nat.card (ZMod 6 ⊗[ℤ] (ZMod 2 × ℤ)) = 12 ∧
    Nat.card (ZMod 3 ⊗[ℤ] (ZMod 6 × ZMod 9)) = 9 := by
  rw [Nat.card_congr (prodRight ℤ ℤ (ZMod 6) (ZMod 2) ℤ).toEquiv,
    Nat.card_congr (prodRight ℤ ℤ (ZMod 3) (ZMod 6) (ZMod 9)).toEquiv,
    Nat.card_prod,Nat.card_prod,Nat.card_congr (TensorProduct.rid ℤ (ZMod 6)).toEquiv,Nat.card_zmod]
  simp only [size]
  decide

lemma test {A : Type} [AddCommGroup A] (x : A) :
    (1:ZMod 4) ⊗ₜ[ℤ] x = 0 ↔ ∃ y : A, (4:ℤ) • y = x := by
  let I := Ideal.span {((4:ℕ):ℤ)}
  let e : ZMod 4 ≃ₗ[ℤ] (ℤ ⧸ I) := (Int.quotientSpanNatEquivZMod 4).symm.toAddEquiv.toIntLinearEquiv
  have h : e 1 = 1 := map_one (Int.quotientSpanNatEquivZMod 4).symm
  rw [← (TensorProduct.congr e (LinearEquiv.refl ℤ A)).map_eq_zero_iff,
    TensorProduct.congr_tmul,h,LinearEquiv.refl_apply,
    ← (quotTensorEquivQuotSMul A I).map_eq_zero_iff,quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]
  unfold I
  rw [Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
  simp

abbrev multiples (n : ℤ) := AddSubgroup.zmultiples n
def twelve (n : ℤ) (h : n ∣ 12) : multiples n := ⟨12, Int.mem_zmultiples_iff.mpr h⟩

lemma testSub (n : ℤ) (h : n ∣ 12) : (1:ZMod 4) ⊗ₜ[ℤ] twelve n h = 0 ↔ n ∣ 3 := by
  rw [test]
  constructor
  · rintro ⟨y,hy⟩
    have he : (4:ℤ)*y.val = 12 := by
      change (4:ℤ) • y.val = (12:ℤ)
      exact congrArg Subtype.val hy
    have h3 : y.val = 3 := by omega
    rw [← h3]
    exact Int.mem_zmultiples_iff.mp y.property
  · intro hn
    exact ⟨⟨3,Int.mem_zmultiples_iff.mpr hn⟩,Subtype.ext (by rfl)⟩

theorem whereZero :
    (1:ZMod 4) ⊗ₜ[ℤ] (12:ℤ) = 0 ∧
    (1:ZMod 4) ⊗ₜ[ℤ] twelve 2 (by decide) ≠ 0 ∧
    (1:ZMod 4) ⊗ₜ[ℤ] twelve 3 (by decide) = 0 ∧
    (1:ZMod 4) ⊗ₜ[ℤ] twelve 12 (by decide) ≠ 0 := by
  refine ⟨(test _).mpr ⟨3,by decide⟩,?_⟩
  simp only [ne_eq,testSub]
  decide

end
end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing2.Cyclic
