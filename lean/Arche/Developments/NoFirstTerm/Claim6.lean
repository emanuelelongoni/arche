import Arche.Developments.NoFirstTerm.Claim2
import Mathlib.Order.OrderIsoNat

set_option autoImplicit false

namespace Arche.Developments.NoFirstTerm.Claim6

/-!
Certificate for the claim `m6` of `dev.top.filters.unordered-sums.no-first-term`: the problem "If
every order works". The definitions are those of `Claim1` and `Claim2`.

The order is built in blocks `E 1 ⊆ E 2 ⊆ ⋯` of finite sets of indices. The `n`-th block contains
the first `n` indices and has a sum greater than `n`. All indices of a block come before all others.
-/

open Set Filter Topology Claim1 Claim2 Arche.Lessons.First.W4Topology

/-- If the finite sums are not bounded from above, one can enlarge every finite set so that its sum
exceeds a given bound. -/
theorem grow {a : ℕ+ → ℝ} (h : ¬ BoundedSums a) (E : Finset ℕ+) (C : ℝ) :
    ∃ F, E ⊆ F ∧ C < ∑ k ∈ F, a k := by
  classical
  have h' : ∀ M : ℝ, ∃ G : Finset ℕ+, M < ∑ k ∈ G, a k := by
    by_contra! hM
    exact h hM
  obtain ⟨G, hG⟩ := h' (C + ∑ k ∈ E, |a k|)
  refine ⟨G ∪ (E \ G), fun k hk => by simp [hk], ?_⟩
  rw [Finset.sum_union Finset.disjoint_sdiff]
  have h1 : ∑ k ∈ E \ G, |a k| ≤ ∑ k ∈ E, |a k| :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => abs_nonneg _
  have h2 := (abs_le.1 (Finset.abs_sum_le_sum_abs a (E \ G))).1
  linarith

/-- A finite set of indices that contains with each index all smaller ones is `{1, …, m}`. -/
theorem initial (T : Finset ℕ+) (h : ∀ k ∈ T, ∀ j ≤ k, j ∈ T) :
    ∃ m, T = UnorderedSums.upTo m := by
  refine ⟨T.sup fun k => (k : ℕ), Finset.ext fun k => ?_⟩
  rw [mem_upTo]
  refine ⟨fun hk => Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hk, fun hk => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact absurd hk (by simp)
  · obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup T hT fun k : ℕ+ => (k : ℕ)
    exact h j hj k (by rw [e] at hk; exact_mod_cast hk)

/-- For a growing sequence of finite sets that together contain all indices there is an order in
which each of these sets comes before all other indices. -/
theorem exists_order (E : ℕ → Finset ℕ+) (mono : Monotone E) (all : ∀ k, ∃ n, k ∈ E n) :
    ∃ σ : Equiv.Perm ℕ+, ∀ n, ∃ m, (UnorderedSums.upTo m).map σ.toEmbedding = E n := by
  classical
  let l : ℕ+ → ℕ := fun k => Nat.find (all k)
  have hl : ∀ k n, k ∈ E n ↔ l k ≤ n := fun k n =>
    ⟨fun h => Nat.find_min' _ h, fun h => mono h (Nat.find_spec (all k))⟩
  -- places for the blocks: the indices of level `n` get places from `M n` on and before `M (n + 1)`
  let M : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, ((E i).sup (fun k => (k : ℕ)) + 1)
  have hM : ∀ n, M (n + 1) = M n + ((E n).sup (fun k => (k : ℕ)) + 1) := fun n =>
    Finset.sum_range_succ _ _
  have Mm : Monotone M := monotone_nat_of_le_succ fun n => by rw [hM]; omega
  let g : ℕ+ → ℕ := fun k => M (l k) + k
  have hg : ∀ k n, k ∈ E n ↔ g k < M (n + 1) := by
    intro k n
    rw [hl]
    constructor
    · intro h
      have h1 := Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) ((hl k (l k)).2 le_rfl)
      have h2 := hM (l k)
      have h3 := Mm (Nat.succ_le_succ h)
      simp only [Nat.succ_eq_add_one] at h1 h3
      change M (l k) + k < _
      omega
    · intro h
      by_contra! hn
      have h1 : M (n + 1) ≤ M (l k) := Mm hn
      change M (l k) + k < _ at h
      omega
  have inj : Function.Injective g := by
    intro j k h
    have e : l j = l k := le_antisymm
      ((hl _ _).1 ((hg _ _).2 (h ▸ (hg _ _).1 ((hl k _).2 le_rfl))))
      ((hl _ _).1 ((hg _ _).2 (h ▸ (hg _ _).1 ((hl j _).2 le_rfl))))
    have h' : M (l j) + j = M (l k) + k := h
    rw [e] at h'
    exact PNat.eq (Nat.add_left_cancel h')
  have : Infinite (range g) := (infinite_range_of_injective inj).to_subtype
  let e : ℕ ≃o range g := Nat.Subtype.orderIsoOfNat (range g)
  let σ : Equiv.Perm ℕ+ :=
    Equiv.pnatEquivNat.trans (e.toEquiv.trans (Equiv.ofInjective g inj).symm)
  have hσ : ∀ k, g (σ k) = e k.natPred := fun k => Equiv.apply_ofInjective_symm inj _
  have mon : ∀ j k, j ≤ k → g (σ j) ≤ g (σ k) := by
    intro j k h
    rw [hσ, hσ]
    exact e.monotone (PNat.natPred_le_natPred.2 h)
  refine ⟨σ, fun n => ?_⟩
  obtain ⟨m, hm⟩ := initial ((E n).map σ.symm.toEmbedding) (by
    intro k hk j hj
    rw [Finset.mem_map_equiv, Equiv.symm_symm, hg] at hk ⊢
    exact (mon j k hj).trans_lt hk)
  refine ⟨m, ?_⟩
  rw [← hm, Finset.map_map]
  ext k
  simp

/-- If the finite sums are not bounded from above, neither are the partial sums in a suitable
order. -/
theorem unbounded_above {a : ℕ+ → ℝ} (h : ¬ BoundedSums a) :
    ∃ σ : Equiv.Perm ℕ+, ∀ C : ℝ, ∃ n, C < partialSum (fun k => a (σ k)) n := by
  classical
  choose G hG hs using grow h
  let E : ℕ → Finset ℕ+ := fun n => Nat.rec ∅ (fun n F => G (insert n.succPNat F) n) n
  have hE : ∀ n, E (n + 1) = G (insert n.succPNat (E n)) n := fun n => rfl
  obtain ⟨σ, hσ⟩ := exists_order E
    (monotone_nat_of_le_succ fun n => (Finset.subset_insert _ _).trans (hG _ _))
    fun k => ⟨k.natPred + 1, hG _ _ (by simp)⟩
  refine ⟨σ, fun C => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨m, hm⟩ := hσ (n + 1)
  refine ⟨m, hn.trans ?_⟩
  have h1 := hs (insert n.succPNat (E n)) n
  rw [← hE, ← hm, Finset.sum_map] at h1
  exact h1

/-- If there is no unordered sum, the partial sums in a suitable order are not bounded. -/
theorem unbounded {a : ℕ+ → ℝ} (h : ¬ ∃ s, IsUnorderedSum a s) :
    ∃ σ : Equiv.Perm ℕ+, ¬ ∃ M, ∀ n, |partialSum (fun k => a (σ k)) n| ≤ M := by
  by_cases hp : BoundedSums a
  · have hn : ¬ BoundedSums fun k => -a k := by
      rintro ⟨N, hN⟩
      obtain ⟨M, hM⟩ := hp
      refine h ((sum_iff a).2 ⟨M + N, fun E => ?_⟩)
      have h1 := hM (E.filter fun k => 0 ≤ a k)
      have h2 := hN (E.filter fun k => ¬ 0 ≤ a k)
      rw [← Finset.sum_filter_add_sum_filter_not E fun k => 0 ≤ a k]
      refine add_le_add (le_of_eq_of_le ?_ h1) (le_of_eq_of_le ?_ h2)
      · exact Finset.sum_congr rfl fun k hk => abs_of_nonneg (Finset.mem_filter.1 hk).2
      · exact Finset.sum_congr rfl fun k hk => abs_of_neg (not_le.1 (Finset.mem_filter.1 hk).2)
    obtain ⟨σ, hσ⟩ := unbounded_above hn
    refine ⟨σ, fun ⟨M, hM⟩ => ?_⟩
    obtain ⟨n, h1⟩ := hσ M
    have h2 := (abs_le.1 (hM n)).1
    rw [partialSum, Finset.sum_neg_distrib] at h1
    unfold partialSum at h2
    linarith
  · obtain ⟨σ, hσ⟩ := unbounded_above hp
    refine ⟨σ, fun ⟨M, hM⟩ => ?_⟩
    obtain ⟨n, h1⟩ := hσ M
    exact absurd ((le_abs_self _).trans (hM n)) (not_le.2 h1)

/-- The claim `m6`.
1. If `a 1, a 2, …` have no unordered sum, there is a bijection `σ` of the positive integers for
   which the partial sums of `a (σ 1) + a (σ 2) + ⋯` are not bounded.
2. If the series has some sum in every order, it converges absolutely, there is an unordered sum,
   and this is the sum in every order. -/
theorem certificate :
    (∀ a : ℕ+ → ℝ, (¬ ∃ s, IsUnorderedSum a s) →
      ∃ σ : Equiv.Perm ℕ+, ¬ ∃ M, ∀ n, |partialSum (fun k => a (σ k)) n| ≤ M) ∧
    ∀ a : ℕ+ → ℝ, (∀ σ : Equiv.Perm ℕ+, ∃ s, IsSeriesSum (fun k => a (σ k)) s) →
      ConvergesAbsolutely a ∧
      ∃ s, IsUnorderedSum a s ∧ ∀ σ : Equiv.Perm ℕ+, IsSeriesSum (fun k => a (σ k)) s := by
  refine ⟨fun a => unbounded, fun a h => ?_⟩
  have hs : ∃ s, IsUnorderedSum a s := by
    by_contra hno
    obtain ⟨σ, hσ⟩ := unbounded hno
    obtain ⟨s, hs⟩ := h σ
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hs).exists_norm_le
    exact hσ ⟨M, fun n => hM _ (mem_range_self n)⟩
  obtain ⟨s, hs⟩ := hs
  exact ⟨((series_iff a s).1 hs).1, s, hs, fun σ => ((series_iff _ _).1 (reorder hs σ)).2⟩

end Arche.Developments.NoFirstTerm.Claim6
