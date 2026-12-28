import Arche.Lessons.ExactSequences.CyclicHom
import Arche.Lessons.Next.N9Scalars.Watts

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Values
noncomputable section

open Arche.Lessons.Next.N9Scalars.Watts
open Arche.Lessons.ExactSequences TensorProduct DirectSum
open scoped Pointwise

variable (n : ℕ) (M : Type*) [AddCommGroup M]

def times : M →ₗ[ℤ] M := n • (LinearMap.id : M →ₗ[ℤ] M)

private def reduce : (ZMod n ⊗[ℤ] M) ≃ₗ[ℤ] M ⧸ (times n M).range := by
  let e : (ℤ ⧸ Ideal.span {(n:ℤ)}) ≃ₗ[ℤ] ZMod n :=
    (Int.quotientSpanNatEquivZMod n).toAddEquiv.toIntLinearEquiv
  refine (TensorProduct.congr e.symm (LinearEquiv.refl ℤ M)).trans
    ((TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {(n:ℤ)})).trans
      (Submodule.quotEquivOfEq _ _ ?_))
  rw [Submodule.ideal_span_singleton_smul]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp [times]

private theorem cyclic (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (ZMod n ⊗[ℤ] ZMod k) = n.gcd k := by
  obtain ⟨e⟩ := (CyclicHom.compute n k hn hk).1
  letI : NeZero (n.gcd k) := ⟨(Nat.gcd_pos_of_pos_left k hn).ne'⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

private theorem count [Finite M] :
    Nat.card {x : M // n • x = 0} = Nat.card (M ⧸ (times n M).range) := by
  let f := times n M
  change Nat.card f.ker = Nat.card (M ⧸ f.range)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.range from Nat.card_pos)
  rw [← Submodule.card_eq_card_quotient_mul_card, mul_comm,
    ← Nat.card_congr f.quotKerEquivRange.toEquiv,← Submodule.card_eq_card_quotient_mul_card]

theorem finiteCount (hn : 1 ≤ n) [Finite M] :
    Nat.card {x : M // n • x = 0} = Nat.card (M ⧸ (times n M).range) ∧
    ∀ k : ℕ, 1 ≤ k →
      Nat.card {x : ZMod k // n • x = 0} = n.gcd k ∧
      Nat.card (ZMod k ⧸ (times n (ZMod k)).range) = n.gcd k := by
  refine ⟨count n M, ?_⟩
  intro k hk
  letI : NeZero k := ⟨by omega⟩
  rw [count, ← Nat.card_congr (reduce n (ZMod k)).toEquiv, cyclic n hn k hk]
  exact ⟨rfl,rfl⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Values
