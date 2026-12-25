import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Basic

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.series.rearrangement.the-head-start`, stated in the
section "When no head start counts". The terms are `a 1, a 2, a 3, …`; the number `a 0` plays no
part.
-/

open Filter Topology Finset

/-- The partial sum `a 1 + … + a n`. -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, a k

/-- The number `T` is the sum of all `|a k|` with `k > N`. -/
def Tail (a : ℕ → ℝ) (N : ℕ) (T : ℝ) : Prop :=
  Tendsto (fun n => ∑ k ∈ Ioc N n, |a k|) atTop (𝓝 T)

/-- The estimate of the prose: where the two partial sums differ, there are only terms with numbers
larger than `N`, each at most once. -/
theorem estimate {a : ℕ → ℝ} {σ : ℕ → ℕ} (hσ : Set.BijOn σ (Set.Ici 1) (Set.Ici 1)) {N : ℕ}
    {T : ℝ} (hT : Tail a N T) {M : ℕ} (hM : Icc 1 N ⊆ (Icc 1 M).image σ) {m l : ℕ} (hm : M ≤ m)
    (hl : N ≤ l) : |S (fun n => a (σ n)) m - S a l| ≤ T := by
  let A := (Icc 1 m).image σ
  have hA : S (fun n => a (σ n)) m = ∑ k ∈ A, a k := by
    refine (sum_image fun i hi j hj e => ?_).symm
    exact hσ.injOn (Set.mem_Ici.2 (mem_Icc.1 hi).1) (Set.mem_Ici.2 (mem_Icc.1 hj).1) e
  have cover : Icc 1 N ⊆ A := hM.trans (image_subset_image (Icc_subset_Icc_right hm))
  have dis : Disjoint (A \ Icc 1 l) (Icc 1 l \ A) := disjoint_sdiff_sdiff
  let U := A \ Icc 1 l ∪ Icc 1 l \ A
  have late : U ⊆ Ioc N (U.sup id) := by
    intro k hk
    refine mem_Ioc.2 ⟨?_, le_sup (f := id) hk⟩
    by_contra h
    have one : 1 ≤ k := by
      rcases mem_union.1 hk with h' | h'
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_sdiff.1 h').1
        exact hσ.mapsTo (Set.mem_Ici.2 (mem_Icc.1 hj).1)
      · exact (mem_Icc.1 (mem_sdiff.1 h').1).1
    have hN : k ∈ Icc 1 N := mem_Icc.2 ⟨one, not_lt.1 h⟩
    rcases mem_union.1 hk with h' | h'
    · exact (mem_sdiff.1 h').2 (Icc_subset_Icc_right hl hN)
    · exact (mem_sdiff.1 h').2 (cover hN)
  have small : ∑ k ∈ U, |a k| ≤ T := by
    refine ge_of_tendsto hT ((eventually_ge_atTop (U.sup id)).mono fun n hn => ?_)
    exact sum_le_sum_of_subset_of_nonneg (late.trans (Ioc_subset_Ioc_right hn))
      fun _ _ _ => abs_nonneg _
  rw [hA, S, ← sum_sdiff_sub_sum_sdiff]
  refine le_trans ?_ small
  rw [sum_union dis]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))

/-- The claim `m4`. -/
theorem certificate (a : ℕ → ℝ) (ha : ∃ A, Tendsto (S fun n => |a n|) atTop (𝓝 A)) (σ : ℕ → ℕ)
    (hσ : Set.BijOn σ (Set.Ici 1) (Set.Ici 1)) :
    -- for every `ε > 0` there is an `N` such that the terms after `a N` together have a size less
    -- than `ε`
    (∀ ε > 0, ∃ N T, Tail a N T ∧ T < ε) ∧
    -- for every such `N`
    (∀ ε > 0, ∀ N T, Tail a N T → T < ε →
      -- there is an `M` such that `1, …, N` are among `σ 1, …, σ M`
      (∃ M, Icc 1 N ⊆ (Icc 1 M).image σ) ∧
      -- and for every such `M` the partial sums from there on differ by less than `ε`
      ∀ M, Icc 1 N ⊆ (Icc 1 M).image σ → ∀ m ≥ M, ∀ l ≥ N,
        |S (fun n => a (σ n)) m - S a l| < ε) ∧
    -- so both have a value, and it is the same
    ∃ s, Tendsto (S a) atTop (𝓝 s) ∧ Tendsto (S fun n => a (σ n)) atTop (𝓝 s) := by
  have tails : ∀ ε > 0, ∃ N T, Tail a N T ∧ T < ε := by
    intro ε hε
    obtain ⟨A, hA⟩ := ha
    obtain ⟨N, hN⟩ := (hA.eventually (lt_mem_nhds (show A - ε < A by linarith))).exists
    refine ⟨N, A - S (fun n => |a n|) N, ?_, by linarith⟩
    refine (hA.sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [sub_eq_iff_eq_add']
    exact (sum_Ioc_consecutive (fun k => |a k|) (Nat.zero_le N) hn).symm
  have covers (N : ℕ) : ∃ M, Icc 1 N ⊆ (Icc 1 M).image σ := by
    have h : ∀ k ∈ Set.Ici 1, ∃ j, 1 ≤ j ∧ σ j = k := fun k hk => hσ.surjOn hk
    choose! g hg using h
    refine ⟨(Icc 1 N).sup g, fun k hk => ?_⟩
    have := hg k (Set.mem_Ici.2 (mem_Icc.1 hk).1)
    exact mem_image.2 ⟨g k, mem_Icc.2 ⟨this.1, le_sup hk⟩, this.2⟩
  refine ⟨tails, fun ε _ N T hT h => ⟨covers N, fun M hM m hm l hl =>
    (estimate hσ hT hM hm hl).trans_lt h⟩, ?_⟩
  -- the old partial sums converge: the estimate for the order that changes nothing
  obtain ⟨s, hs⟩ : ∃ s, Tendsto (S a) atTop (𝓝 s) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, T, hT, h⟩ := tails ε hε
    refine ⟨N, fun m hm l hl => ?_⟩
    rw [Real.dist_eq]
    exact (estimate (σ := id) (Set.bijOn_id _) hT (by rw [image_id]) hm hl).trans_lt h
  refine ⟨s, hs, ?_⟩
  have diff : Tendsto (fun n => S (fun n => a (σ n)) n - S a n) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, T, hT, h⟩ := tails ε hε
    obtain ⟨M, hM⟩ := covers N
    refine ⟨max M N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (estimate hσ hT hM (le_of_max_le_left hn) (le_of_max_le_right hn)).trans_lt h
  simpa using diff.add hs

end Arche.Developments.TheHeadStart.Claim4
