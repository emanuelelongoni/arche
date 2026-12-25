import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.near.nested.nowhere-to-meet`, stated in the problem
"Measured by the largest gap". The proof is the one of the solution: first the limit at each single
`x`, then one `N` for all `x`, then three steps for the continuity. That Mathlib knows the space to
be complete is not used.
-/

namespace Arche.Developments.NowhereToMeet.Claim7

open Filter Topology Set

/-- The distance of two continuous functions is the largest value of `|f x - g x|`. -/
theorem largest_gap (f g : C(Icc (0 : ℝ) 1, ℝ)) :
    IsGreatest (range fun x => |f x - g x|) (dist f g) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((f - g).continuous.abs.continuousOn (s := univ))
  have top : ∀ y, |f y - g y| ≤ |f x - g x| := fun y => hx (mem_univ y)
  refine ⟨⟨x, le_antisymm (ContinuousMap.dist_apply_le_dist x) ?_⟩, ?_⟩
  · exact (ContinuousMap.dist_le (abs_nonneg _)).2 top
  · rintro _ ⟨y, rfl⟩
    exact ContinuousMap.dist_apply_le_dist y

/-- The limit of a sequence that settles for the largest gap. -/
theorem limit (f : ℕ → C(Icc (0 : ℝ) 1, ℝ)) (hf : CauchySeq f) : ∃ g, Tendsto f atTop (𝓝 g) := by
  -- the numbers `f n x` settle, for each `x`
  have settle : ∀ x, CauchySeq fun n => f n x := fun x => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
    exact ⟨N, fun m hm n hn => (ContinuousMap.dist_apply_le_dist x).trans_lt (hN m hm n hn)⟩
  choose g hg using fun x => cauchySeq_tendsto_of_complete (settle x)
  -- let `m` grow: one `N` for all `x`
  have near : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (g x) (f n x) ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
    refine ⟨N, fun n hn x => le_of_tendsto ((hg x).dist tendsto_const_nhds) ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((ContinuousMap.dist_apply_le_dist x).trans_lt (hN m hm n hn)).le
  -- `g` is continuous at `p`
  have cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := near (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 ((f N).continuous.tendsto p) (ε / 3) (by positivity)]
      with x hx
    have h1 := hN N le_rfl x
    have h2 := hN N le_rfl p
    rw [dist_comm] at h2
    linarith [dist_triangle4 (g x) (f N x) (f N p) (g p)]
  refine ⟨⟨g, cont⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm]
  exact ((ContinuousMap.dist_le (by positivity)).2 (hN n hn)).trans_lt (by linarith)

/-- The claim `m7`. That `dist` satisfies the laws of a metric is in the type of `C(Icc 0 1, ℝ)`. -/
theorem certificate :
    (∀ f g : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range fun x => |f x - g x|) (dist f g)) ∧
    CompleteSpace C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨largest_gap, Metric.complete_of_cauchySeq_tendsto limit⟩

end Arche.Developments.NowhereToMeet.Claim7
