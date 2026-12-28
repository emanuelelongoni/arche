import Arche.Lessons.CertFour.LinBasics.KernelOfDet
import Arche.Lessons.CertFour.LinBasics.OrderByBases

namespace Arche.Lessons.CertFour.LinBasics.OrderSLByIndex

open Matrix Shared

/-- grp.linear.order-of-sl.proof-index-of-the-kernel.

`OrderOfSL F n` for every finite field `F` and `n ≥ 1`: with `q = |F|`,
`|SL_n(F)| = |GL_n(F)| / (q - 1) = q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1)`, the division being exact, and
`SL_1(F)` is trivial. -/
theorem order (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 1 ≤ n) : OrderOfSL F n := by
  have : NeZero n := ⟨by omega⟩
  -- the index of the kernel of the determinant
  have index : (SL F n).index = Nat.card F - 1 := (KernelOfDet.normal F n).2.1.2.2.2.2 inferInstance
  -- Lagrange
  have lagrange : Nat.card (SL F n) * (SL F n).index = Nat.card (GL (Fin n) F) :=
    (SL F n).card_mul_index
  rw [index, Nat.card_congr (slEquiv F n).toEquiv, mul_comm] at lagrange
  exact order_of_quotient hn (OrderByBases.order F n) lagrange

end Arche.Lessons.CertFour.LinBasics.OrderSLByIndex
