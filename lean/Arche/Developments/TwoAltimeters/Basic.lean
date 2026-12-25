import Arche.Lessons.First.W5Linearise.Growth

set_option autoImplicit false

/-!
Roads made of segments, for the claims `m6` and `m7` of
`dev.ana.linearise.antiderivatives.two-altimeters`.
-/

namespace Arche.Developments.TwoAltimeters.Basic

open Set

/-- `Road 𝕜 U a b L`: there is a road in `U` from `a` to `b` of the length `L`. It consists of finitely
many segments in `U`, each beginning where the last one ended, and `L` is the sum of their lengths.
The segment from `b` to `c` is the set of the points `b + t (c - b)` with `0 ≤ t ≤ 1`. -/
inductive Road (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (U : Set V) (a : V) : V → ℝ → Prop
  /-- the road that stays at a point of `U` -/
  | stay : a ∈ U → Road 𝕜 U a a 0
  /-- one more segment -/
  | go (b c : V) (L : ℝ) : Road 𝕜 U a b L →
      (∀ t ∈ Icc (0 : ℝ) 1, b + (t : 𝕜) • (c - b) ∈ U) → Road 𝕜 U a c (L + ‖c - b‖)

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V}

/-- The bounds of the segments add up. -/
theorem road_bound {f : V → W} {D : V → V →L[𝕜] W} {M : ℝ}
    (hf : ∀ x ∈ U, HasFDerivAt f (D x) x) (hM : ∀ x ∈ U, ‖D x‖ ≤ M) {a b : V} {L : ℝ}
    (h : Road 𝕜 U a b L) : ‖f b - f a‖ ≤ M * L := by
  induction h with
  | stay _ => simp
  | go b c L _ hseg ih =>
    have key := Arche.Lessons.First.W5Linearise.Growth.part_a hf hseg (fun t ht => hM _ (hseg t ht))
    calc ‖f c - f a‖ = ‖(f c - f b) + (f b - f a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ M * ‖c - b‖ + M * L := (norm_add_le _ _).trans (add_le_add key ih)
      _ = M * (L + ‖c - b‖) := by ring

end Arche.Developments.TwoAltimeters.Basic
