import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim6

open Filter Topology

/-!
Certificate for the claim `m6` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
section "The converse". The terms are numbered from 0. That `k n > n` and that the `k n` increase
means the same for both ways of numbering.
-/

/-- A Cauchy sequence without a limit stays away from every point, apart from the terms that are
equal to the point: no terms pile up anywhere. -/
theorem away {X : Type*} [MetricSpace X] {x : ℕ → X} (hx : CauchySeq x)
    (bad : ∀ l, ¬ Tendsto x atTop (𝓝 l)) (y : X) :
    (∃ N, ∀ m ≥ N, x m ≠ y) ∧ ∃ r > 0, ∀ m, x m ≠ y → r ≤ dist (x m) y := by
  have late : ∃ r > 0, ∃ N, ∀ m ≥ N, r ≤ dist (x m) y := by
    by_contra! hno
    refine bad y (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx (ε / 2) (half_pos hε)
    obtain ⟨m, hm, h⟩ := hno (ε / 2) (half_pos hε) N
    exact ⟨N, fun n hn => by linarith [dist_triangle (x n) (x m) y, hN n hn m hm]⟩
  obtain ⟨r, hr, N, hN⟩ := late
  refine ⟨⟨N, fun m hm e => ?_⟩, ?_⟩
  · have := hN m hm
    rw [e, dist_self] at this
    linarith
  · have early (M : ℕ) : ∃ s > 0, ∀ m < M, x m ≠ y → s ≤ dist (x m) y := by
      induction M with
      | zero => exact ⟨1, one_pos, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      | succ M ih =>
        obtain ⟨s, hs, h⟩ := ih
        by_cases e : x M = y
        · refine ⟨s, hs, fun m hm ne => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
          · exact h m h' ne
          · exact absurd e ne
        · refine ⟨min s (dist (x M) y), lt_min hs (dist_pos.2 e), fun m hm ne => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
          · exact (min_le_left _ _).trans (h m h' ne)
          · exact min_le_right _ _
    obtain ⟨s, hs, h⟩ := early N
    refine ⟨min r s, lt_min hr hs, fun m ne => ?_⟩
    rcases lt_or_ge m N with h' | h'
    · exact (min_le_right _ _).trans (h m h' ne)
    · exact (min_le_left _ _).trans (hN m h')

/-- The claim `m6`. -/
theorem certificate :
    -- the map `x/2` on the numbers `0 < x ≤ 1`
    ((∀ x ∈ Set.Ioc (0 : ℝ) 1, x / 2 ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ x y : ℝ, |x / 2 - y / 2| = 1 / 2 * |x - y|) ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, x / 2 ≠ x) ∧
    ∀ (X : Type*) [MetricSpace X] (x : ℕ → X), CauchySeq x → (∀ l, ¬ Tendsto x atTop (𝓝 l)) →
      -- no subsequence converges, and by leaving out terms one can make all terms different
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ l, ¬ Tendsto (x ∘ φ) atTop (𝓝 l)) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (x ∘ φ)) ∧
      (Function.Injective x →
        IsClosed (Set.range x) ∧
        (∀ n, ∃ ρ > 0, ∀ m, m ≠ n → ρ ≤ dist (x n) (x m)) ∧
        ∀ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) → (∀ n m, m ≠ n → ρ n ≤ dist (x n) (x m)) →
          -- there are places `k n` as wanted
          (∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, n < k n) ∧
            ∀ n, ∀ i ≥ k n, ∀ j ≥ k n, dist (x i) (x j) ≤ ρ n / 2) ∧
          -- and for all such places the jump is a contraction of the set of terms without a
          -- fixed point
          ∀ k : ℕ → ℕ, StrictMono k → (∀ n, n < k n) →
            (∀ n, ∀ i ≥ k n, ∀ j ≥ k n, dist (x i) (x j) ≤ ρ n / 2) →
            ∃ T : Set.range x → Set.range x, (∀ n, (T ⟨x n, n, rfl⟩ : X) = x (k n)) ∧
              (∀ p q, dist (T p) (T q) ≤ dist p q / 2) ∧ ∀ p, T p ≠ p) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro x ⟨h1, h2⟩
    constructor <;> linarith
  · intro x y
    rw [← sub_div, abs_div, abs_of_pos (two_pos (α := ℝ))]
    ring
  · rintro x ⟨h1, -⟩ h
    linarith
  intro X _ x hx bad
  refine ⟨fun φ hφ l h => bad l (tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop h),
    ?_, fun inj => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨φ, -, h⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ => True)
      (fun i j => i < j ∧ x i ≠ x j) (fun s _ => by
        have ev : ∀ᶠ j in atTop, ∀ i ∈ s, i < j ∧ x i ≠ x j := by
          refine (eventually_all_finset s).2 fun i _ => (eventually_gt_atTop i).and ?_
          obtain ⟨N, hN⟩ := (away hx bad (x i)).1
          exact eventually_atTop.2 ⟨N, fun m hm => (hN m hm).symm⟩
        obtain ⟨j, hj⟩ := ev.exists
        exact ⟨j, trivial, hj⟩)
    refine ⟨φ, fun i j hij => (h i j hij).1, fun i j e => ?_⟩
    rcases lt_trichotomy i j with hl | hl | hl
    · exact absurd e (h i j hl).2
    · exact hl
    · exact absurd e.symm (h j i hl).2
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro y hy
    obtain ⟨r, hr, h⟩ := (away hx bad y).2
    refine ⟨r, hr, ?_⟩
    rintro _ hz ⟨m, rfl⟩
    exact absurd (Metric.mem_ball.1 hz) (h m fun e => hy ⟨m, e⟩).not_gt
  · intro n
    obtain ⟨r, hr, h⟩ := (away hx bad (x n)).2
    exact ⟨r, hr, fun m hm => by rw [dist_comm]; exact h m (inj.ne hm)⟩
  · intro ρ pos sep
    constructor
    · obtain ⟨k, hk, h⟩ := extraction_forall_of_eventually'
        (P := fun n k => n < k ∧ ∀ i ≥ k, ∀ j ≥ k, dist (x i) (x j) ≤ ρ n / 2) (fun n => by
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx (ρ n / 2) (half_pos (pos n))
          refine ⟨max N (n + 1), fun k hk => ⟨?_, fun i hi j hj => ?_⟩⟩
          · exact lt_of_lt_of_le (Nat.lt_succ_self n) ((le_max_right _ _).trans hk)
          · have := (le_max_left _ _).trans hk
            exact (hN i (this.trans hi) j (this.trans hj)).le)
      exact ⟨k, hk, fun n => (h n).1, fun n => (h n).2⟩
    · intro k mono ahead tail
      let e := Equiv.ofInjective x inj
      have he (n : ℕ) : e n = ⟨x n, n, rfl⟩ := rfl
      have key (n m : ℕ) (h : n < m) : dist (x (k n)) (x (k m)) ≤ dist (x n) (x m) / 2 := by
        linarith [tail n _ le_rfl _ (mono h).le, sep n m h.ne']
      refine ⟨fun p => e (k (e.symm p)), fun n => ?_, fun p q => ?_, fun p => ?_⟩
      · rw [← he]
        simp only [Equiv.symm_apply_apply]
        rfl
      · obtain ⟨n, rfl⟩ := e.surjective p
        obtain ⟨m, rfl⟩ := e.surjective q
        simp only [Equiv.symm_apply_apply]
        change dist (x (k n)) (x (k m)) ≤ dist (x n) (x m) / 2
        rcases lt_trichotomy n m with h | rfl | h
        · exact key n m h
        · simp
        · rw [dist_comm, dist_comm (x n)]
          exact key m n h
      · obtain ⟨n, rfl⟩ := e.surjective p
        simp only [Equiv.symm_apply_apply]
        exact fun h => (ahead n).ne' (e.injective h)

end Arche.Developments.WhatFixedPointsKnow.Claim6
