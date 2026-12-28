import Arche.Lessons.CertFour.LinBasics.CountTuples
import Arche.Lessons.CertFour.LinBasics.RegularAction

namespace Arche.Lessons.CertFour.LinBasics.OrderByBases

open Matrix Shared

/-- grp.linear.order-of-gl.proof-count-ordered-bases.

`OrderOfGL F n` holds for every finite field `F` and every `n`: with `q = |F|`,
`|GL_n(F)| = ∏_{i<n} (q^n - q^i) = q^(n(n-1)/2) ∏_{i=1}^n (q^i - 1)`, and if `q` is a power of the
prime `p` then no `q^i - 1` is divisible by `p` and the largest power of `p` dividing the order is
`q^(n(n-1)/2)`. -/
theorem order (F : Type*) [Field F] [Finite F] (n : ℕ) : OrderOfGL F n := by
  apply order_of_first
  -- a matrix is its list of columns, an ordered basis
  have columns : Nat.card (GL (Fin n) F) = Nat.card (Frames F n) :=
    Nat.card_congr (Equiv.ofBijective _ RegularAction.columns_bijective)
  -- an ordered basis is an independent `n`-tuple
  have bases : Nat.card (Frames F n) = Nat.card (Tuples F n n) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨And.left, fun h => ⟨h, spans h⟩⟩)
  rw [columns, bases]
  exact CountTuples.count F n n le_rfl

end Arche.Lessons.CertFour.LinBasics.OrderByBases
