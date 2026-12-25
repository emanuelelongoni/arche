import Arche.Developments.OneProof.Pictures

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.contract.banach.one-proof-many-spaces`, the indented
statement on copies in the section "A picture is a point".
-/

open Set Metric Pictures Filter Topology

/-- The claim `m2`. -/
theorem certificate (m : ℕ) [NeZero m] (S : Fin m → Plane → Plane) (q : ℝ) (hq : 0 ≤ q)
    (hq1 : q < 1) (h : ∀ i x y, ‖S i x - S i y‖ ≤ q * ‖x - y‖) :
    -- exactly one picture is made of its copies
    (∃! K : Picture, (K : Set Plane) = ⋃ i, S i '' K) ∧
    -- every walk of pictures comes to it, and `T^n(L)` is what it should be
    (∀ K : Picture, (K : Set Plane) = ⋃ i, S i '' K → ∀ L : Picture,
      ∃ w : ℕ → Picture, w 0 = L ∧ (∀ n, (w (n + 1) : Set Plane) = ⋃ i, S i '' (w n)) ∧
        Tendsto w atTop (𝓝 K) ∧ ∀ n, dist (w n) K ≤ q ^ n * dist L K) ∧
    -- all the maps keep us in a large disc
    ∀ R : ℝ, (∀ i, ‖S i 0‖ ≤ (1 - q) * R) →
      ∀ i, MapsTo (S i) (closedBall 0 R) (closedBall 0 R) := by
  have h : Shorten q S := fun i x y => by simpa only [dist_eq_norm] using h i x y
  have fix (K : Picture) (hK : (K : Set Plane) = ⋃ i, S i '' K) : round S h K = K :=
    TopologicalSpace.NonemptyCompacts.ext hK.symm
  refine ⟨?_, fun K hK L => ?_, fun R hR => disc hq h hR⟩
  · obtain ⟨K, hK⟩ := exists_fixed hq hq1 h
    exact ⟨K, (congrArg (fun A : Picture => (A : Set Plane)) hK).symm,
      fun L hL => round_unique hq hq1 h (fix L hL) hK⟩
  · have b (n : ℕ) : dist ((round S h)^[n] L) K ≤ q ^ n * dist L K := by
      have := dist_iterate_le hq h L K n
      rwa [Function.iterate_fixed (fix K hK)] at this
    refine ⟨fun n => (round S h)^[n] L, rfl, fun n => ?_, ?_, b⟩
    · simp only [Function.iterate_succ_apply']; rfl
    · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) b ?_)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (dist L K)

end Arche.Developments.OneProof.Claim2
