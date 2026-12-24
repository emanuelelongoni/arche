import Arche.Lessons.HopfAlgebras.Taft
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # An antipode of order four, and antipodes of every even order -/

namespace Arche.Lessons.HopfAlgebras.FalseAntipode

open TaftAlgebra Taft HopfAlgebra

lemma order_neg_one : orderOf (-1 : ℚ) = 2 := by
  rw [orderOf_eq_prime_iff]
  norm_num

/-- `S(x) = -gx`, as `g⁻¹ = g`. -/
lemma S_x_eq : S le_rfl order_neg_one (x (-1 : ℚ) 2) = -(g (-1) 2 * x (-1) 2) := by
  rw [S_x, xi, gi, Nat.add_one_sub_one, pow_one]

/-- `S²(x) = S(-gx) = -S(x)S(g) = gxg = -x`. -/
lemma S_S_x_eq : S le_rfl order_neg_one (S le_rfl order_neg_one (x (-1 : ℚ) 2)) = -x (-1) 2 := by
  have hg : g (-1 : ℚ) 2 * g (-1) 2 = 1 := by rw [← pow_two, g_pow]
  have hxg : x (-1 : ℚ) 2 * g (-1) 2 = -(g (-1) 2 * x (-1) 2) := by
    rw [x_mul_g, neg_one_smul]
  rw [S_x_eq, map_neg, S_mul, S_x_eq, S_g, gi, Nat.add_one_sub_one, pow_one, neg_mul, neg_neg,
    mul_assoc, hxg, mul_neg, ← mul_assoc, hg, one_mul]

/-- `x ≠ -x`. -/
lemma neg_x_ne : -x (-1 : ℚ) 2 ≠ x (-1) 2 := by
  intro h
  have h2 : (2 : ℚ) • x (-1 : ℚ) 2 = 0 := by
    rw [two_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  exact x_ne_zero le_rfl order_neg_one ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- **ring.hopf.false-antipode.witness.** It is false that `S(S(h)) = h` in every Hopf algebra.
For `k = ℚ`, `n = 2`, `q = -1` the algebra of Taft has the basis `1, g, x, gx`, with `g² = 1`,
`x² = 0`, `xg = -gx`; there `S(x) = -gx`, `S²(x) = -x ≠ x`, and `S` has the order `4`.
Over `ℂ` there is for each `n ≥ 2` a Hopf algebra whose antipode has the order `2n`. -/
theorem false_antipode :
    (letI : HopfAlgebra ℚ (Taft (-1 : ℚ) 2) := hopf le_rfl order_neg_one;
      (∃ b : Module.Basis (Fin 2 × Fin 2) ℚ (Taft (-1 : ℚ) 2),
        b (0, 0) = 1 ∧ b (1, 0) = g (-1) 2 ∧ b (0, 1) = x (-1) 2 ∧
          b (1, 1) = g (-1) 2 * x (-1) 2) ∧
      g (-1 : ℚ) 2 ^ 2 = 1 ∧ x (-1 : ℚ) 2 ^ 2 = 0 ∧
      x (-1 : ℚ) 2 * g (-1) 2 = -(g (-1) 2 * x (-1) 2) ∧
      antipode ℚ (x (-1 : ℚ) 2) = -(g (-1) 2 * x (-1) 2) ∧
      antipode ℚ (antipode ℚ (x (-1 : ℚ) 2)) = -x (-1) 2 ∧ -x (-1 : ℚ) 2 ≠ x (-1) 2 ∧
      orderOf (G := Module.End ℚ (Taft (-1 : ℚ) 2)) (antipode ℚ) = 4) ∧
    (¬ ∀ (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] (h : H),
      antipode k (antipode k h) = h) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℂ H),
      orderOf (G := Module.End ℂ H) (antipode ℂ) = 2 * n := by
  refine ⟨⟨⟨basis (-1) le_rfl (by norm_num), ?_⟩, g_pow _ _, x_pow _ _, ?_, S_x_eq, S_S_x_eq,
    neg_x_ne, orderOf_S le_rfl order_neg_one⟩, ?_, ?_⟩
  · simp [basis_apply]
  · rw [x_mul_g, neg_one_smul]
  · intro h
    let _ : HopfAlgebra ℚ (Taft (-1 : ℚ) 2) := hopf le_rfl order_neg_one
    exact neg_x_ne (S_S_x_eq.symm.trans (h ℚ (Taft (-1 : ℚ) 2) (x (-1) 2)))
  · intro n hn
    have hq : orderOf (Complex.exp (2 * Real.pi * Complex.I / n)) = n :=
      (Complex.isPrimitiveRoot_exp n (by omega)).eq_orderOf.symm
    exact ⟨Taft _ n, inferInstance, hopf hn hq, orderOf_S hn hq⟩

end Arche.Lessons.HopfAlgebras.FalseAntipode
