import Arche.Lessons.ExactSequences.CyclicHom

namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Clocks

noncomputable section
open scoped TensorProduct Pointwise

variable (m : ℕ) (M : Type*) [AddCommGroup M]

private def times : M →ₗ[ℤ] M := m • (LinearMap.id : M →ₗ[ℤ] M)

/-- Tensoring by one clock amounts to reduction modulo the image of multiplication. -/
private def reduce : (ZMod m ⊗[ℤ] M) ≃ₗ[ℤ] M ⧸ (times m M).range := by
  let e : (ℤ ⧸ Ideal.span {(m:ℤ)}) ≃ₗ[ℤ] ZMod m := (Int.quotientSpanNatEquivZMod m).toAddEquiv.toIntLinearEquiv
  refine (TensorProduct.congr e.symm (LinearEquiv.refl ℤ M)).trans
    ((TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {(m:ℤ)})).trans
      (Submodule.quotEquivOfEq _ _ ?_))
  rw [Submodule.ideal_span_singleton_smul]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp [times,LinearMap.mem_range]

private theorem count [Finite M] :
    Nat.card (ZMod m ⊗[ℤ] M) = Nat.card {x : M // m • x = 0} := by
  let f := times m M
  rw [Nat.card_congr (reduce m M).toEquiv]
  change Nat.card (M ⧸ f.range) = Nat.card f.ker
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.range from Nat.card_pos)
  rw [mul_comm,← Submodule.card_eq_card_quotient_mul_card,
    ← Nat.card_congr f.quotKerEquivRange.toEquiv,← Submodule.card_eq_card_quotient_mul_card]

private def killed (h : ∀ x : M, m • x = 0) : (ZMod m ⊗[ℤ] M) ≃ₗ[ℤ] M := by
  let i := (LinearMap.id : M →ₗ[ℤ] M)
  refine (reduce m M).trans ((Submodule.quotEquivOfEq _ _ ?_).trans
    (i.quotKerEquivOfSurjective (fun x => ⟨x,rfl⟩)))
  have eq : times m M = 0 := LinearMap.ext h
  simp [eq,i]

theorem certificate (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (M : Type*) [AddCommGroup M] [Finite M] :
    Nonempty ((ZMod m ⊗[ℤ] ZMod n) ≃ₗ[ℤ] ZMod (m.gcd n)) ∧
    Nat.card (ZMod m ⊗[ℤ] M) = Nat.card {x : M // m • x = 0} ∧
    ((∀ x : M, m • x = 0) → Nonempty ((ZMod m ⊗[ℤ] M) ≃ₗ[ℤ] M)) :=
  ⟨(ExactSequences.CyclicHom.compute m n hm hn).1, count m M, fun h => ⟨killed m M h⟩⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Clocks
