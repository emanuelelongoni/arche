import Arche.Developments.OneProof.Pictures

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in
the section "A picture is a point".
-/

open Set Metric Pictures

/-- The claim `m1`. -/
theorem certificate :
    -- there is one function that gives the smallest `r ≥ 0` of the two lines, and it is a metric
    (∃ d : Picture → Picture → ℝ,
      (∀ K L, IsLeast {r : ℝ | 0 ≤ r ∧ (∀ x ∈ K, ∃ y ∈ L, ‖x - y‖ ≤ r) ∧
        ∀ y ∈ L, ∃ x ∈ K, ‖y - x‖ ≤ r} (d K L)) ∧
      (∀ K L, d K L = 0 ↔ K = L) ∧ (∀ K L, d K L = d L K) ∧
      (∀ K L M, d K M ≤ d K L + d L M) ∧
      -- it is the distance that Mathlib gives to the non-empty compact sets
      ∀ K L, d K L = dist K L) ∧
    -- one round has the factor of the maps
    ∀ (m : ℕ) [NeZero m] (S : Fin m → Plane → Plane) (q : ℝ) (h : Shorten q S),
      (∀ K : Picture, (round S h K : Set Plane) = ⋃ i, S i '' K) ∧
      ∀ K L : Picture, dist (round S h K) (round S h L) ≤ q * dist K L := by
  refine ⟨⟨dist, fun K L => ?_, fun K L => dist_eq_zero, dist_comm, dist_triangle,
    fun _ _ => rfl⟩, fun m _ S q h => ⟨fun K => rfl, dist_round_le ?_ h⟩⟩
  · simpa only [Within, dist_eq_norm] using! isLeast_dist K L
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne Plane
    exact nonneg_of_mul_nonneg_left (dist_nonneg.trans (h 0 x y)) (dist_pos.2 hxy)

end Arche.Developments.OneProof.Claim1
