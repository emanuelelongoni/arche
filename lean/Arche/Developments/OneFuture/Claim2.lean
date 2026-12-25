import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.contract.picard.one-future`, stated in
the section "A law as a step".
-/

open Set Filter Topology Function

/-- The claim `m2`. -/
theorem certificate {n : ℕ} (F : States n → States n) (hF : Continuous F) (T : ℝ) (hT : 0 < T)
    (p : States n) (x : ℝ → States n) :
    -- `x' = F(x)` on `[0,T]`, one-sided at the ends, and `x(0) = p`
    ((∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t) ∧ x 0 = p) ↔
      ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t = p + ∫ s in (0 : ℝ)..t, F (x s) :=
  trueOn_iff hF hT.le p x

end Arche.Developments.OneFuture.Claim2
