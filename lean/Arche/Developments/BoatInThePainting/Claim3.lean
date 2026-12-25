import Arche.Developments.BoatInThePainting.Claim2

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.geo.infinity.frames.boat-in-the-painting`: the square and the
kite. The map and the affine part are those of the certificate of `geo.infinity.false-four-points`;
that there is only one such projective map is taken here from the theorem on frames (claim `m4`).
-/

namespace Arche.Developments.BoatInThePainting.Claim3

open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Averages (IsAffine)
open Arche.Lessons.First.G1Infinity.AffineMaps (IsProjective pmap)
open Arche.Lessons.First.G1Infinity.FalseFourPoints (pl A₀ image_fourth maps_four formula)
open Claim2 (four_points det)

/-- The claim `m3`. -/
theorem certificate :
    -- an affine map with the first three images sends the fourth corner to `(1, 1)`
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f → f (0, 0) = (0, 0) → f (1, 0) = (1, 0) →
      f (0, 1) = (0, 1) → f (1, 1) = (1, 1)) ∧
    -- so no affine map sends the square to the kite
    (¬ ∃ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ f (0, 0) = (0, 0) ∧ f (1, 0) = (1, 0) ∧
      f (0, 1) = (0, 1) ∧ f (1, 1) = (2, 2)) ∧
    ∃ g : ℙ ℝ (ℝ × (ℝ × ℝ)) → ℙ ℝ (ℝ × (ℝ × ℝ)),
      -- the map `g` comes from a linear bijection and has the given formula
      IsProjective g ∧
      (∀ x y : ℝ, 3 - x - y ≠ 0 →
        g (pl x y) = pl (2 * x / (3 - x - y)) (2 * y / (3 - x - y))) ∧
      -- it sends the square to the kite
      (g (pl 0 0) = pl 0 0 ∧ g (pl 1 0) = pl 1 0 ∧ g (pl 0 1) = pl 0 1 ∧ g (pl 1 1) = pl 2 2) ∧
      -- and it is the only projective map that does
      ∀ g' : ℙ ℝ (ℝ × (ℝ × ℝ)) → ℙ ℝ (ℝ × (ℝ × ℝ)), IsProjective g' → g' (pl 0 0) = pl 0 0 →
        g' (pl 1 0) = pl 1 0 → g' (pl 0 1) = pl 0 1 → g' (pl 1 1) = pl 2 2 → g' = g := by
  refine ⟨fun f h hA hB hC => image_fourth h hA hB hC, ?_, pmap A₀, ⟨A₀, rfl⟩,
    fun x y => formula, maps_four, fun g' hg h1 h2 h3 h4 => ?_⟩
  · rintro ⟨f, h, hA, hB, hC, hD⟩
    rw [image_fourth h hA hB hC] at hD
    norm_num at hD
  · refine (four_points (A := (0, 0)) (B := (1, 0)) (C := (0, 1)) (D := (1, 1)) (A' := (0, 0))
      (B' := (1, 0)) (C' := (0, 1)) (D' := (2, 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).unique
      ⟨hg, h1, h2, h3, h4⟩ ⟨⟨A₀, rfl⟩, maps_four⟩ <;> norm_num [det]

end Arche.Developments.BoatInThePainting.Claim3
