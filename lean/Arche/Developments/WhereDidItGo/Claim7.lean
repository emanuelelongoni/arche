import Arche.Lessons.First.G1Affine.Lines

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim7

open Arche.Lessons.First.G1Affine.Lines

/-!
Certificate for the claim `m7` of `dev.geo.affine.lines.where-did-it-go`, the exercise "Sums in one
direction".
-/

/-- The claim `m7`. The dimension of `V` is the cardinal `Module.rank K V`, so it may be infinite.
Of `W` only the addition is used. -/
theorem certificate {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    (hV : 2 ≤ Module.rank K V) (g : V → W) (h0 : g 0 = 0)
    (hg : ∀ v w : V, LinearIndependent K ![v, w] → g (v + w) = g v + g w) :
    ∀ v w : V, g (v + w) = g v + g w := by
  intro v w
  by_cases hv : v = 0
  · rw [hv, zero_add, h0, zero_add]
  by_cases hw : w = 0
  · rw [hw, add_zero, h0, add_zero]
  by_cases hi : LinearIndependent K ![v, w]
  · exact hg v w hi
  -- `w = c v`; choose `u` that is not a multiple of `v`
  rw [LinearIndependent.pair_iff' hv] at hi
  push Not at hi
  obtain ⟨c, rfl⟩ := hi
  obtain ⟨u, hu⟩ := exists_outside hV v
  -- first way
  have h1 : g (v + (c • v + u)) = g v + (g (c • v) + g u) := by
    rw [hg v (c • v + u) ((LinearIndependent.pair_iff' hv).2 fun a ha =>
        hu (a - c) (by rw [sub_smul, ha, add_sub_cancel_left])),
      hg (c • v) u ((LinearIndependent.pair_iff' hw).2 fun a ha =>
        hu (a * c) (by rw [mul_smul, ha]))]
  -- second way
  have h2 : g ((v + c • v) + u) = g (v + c • v) + g u := by
    by_cases hs : v + c • v = 0
    · rw [hs, zero_add, h0, zero_add]
    · exact hg _ _ ((LinearIndependent.pair_iff' hs).2 fun a ha =>
        hu (a * (1 + c)) (by rw [mul_smul, add_smul, one_smul, ha]))
  apply add_right_cancel (b := g u)
  rw [← h2, add_assoc, h1, add_assoc]

end Arche.Developments.WhereDidItGo.Claim7
