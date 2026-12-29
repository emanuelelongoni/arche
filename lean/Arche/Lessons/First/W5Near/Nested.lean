import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Nested sets, closed subsets and completeness

Certificates for `ana.near.nested.proof`, `ana.near.closed.proof` and `ana.near.false-nested.witness`.
The sets of a chain are numbered from `0`. The diameter `Metric.ediam` is the least upper bound of
the distances, and it may be `∞`.
-/

namespace Arche.Lessons.First.W5Near.Nested

open Filter Topology Metric Set
open scoped ENNReal

/-! ## `ana.near.nested.proof` -/

section Chain

variable {X : Type*} [MetricSpace X]

/-- A chain of nonempty closed sets, each of which contains the next, with diameters that tend to
`0`. -/
structure Shrinking (A : ℕ → Set X) : Prop where
  succ_subset : ∀ n, A (n + 1) ⊆ A n
  nonempty : ∀ n, (A n).Nonempty
  closed : ∀ n, IsClosed (A n)
  diam : Tendsto (fun n => ediam (A n)) atTop (𝓝 0)

/-- Step 1. Points chosen in the sets form a Cauchy sequence. -/
theorem cauchy_of_mem {A : ℕ → Set X} (hA : Shrinking A) {x : ℕ → X} (hx : ∀ n, x n ∈ A n) :
    CauchySeq x := by
  have hanti : Antitone A := antitone_nat_of_succ_le hA.succ_subset
  rw [EMetric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (hA.diam.eventually_lt_const hε).exists
  exact ⟨N, fun m hm n hn =>
    (edist_le_ediam_of_mem (hanti hm (hx m)) (hanti hn (hx n))).trans_lt hN⟩

/-- Step 1. In a complete space some point lies in all the sets. -/
theorem common_point [CompleteSpace X] {A : ℕ → Set X} (hA : Shrinking A) : ∃ p, ∀ n, p ∈ A n := by
  choose x hx using hA.nonempty
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchy_of_mem hA hx)
  refine ⟨p, fun N => (hA.closed N).mem_of_tendsto hp ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact antitone_nat_of_succ_le hA.succ_subset hn (hx n)

/-- Step 2. At most one point lies in all the sets. -/
theorem at_most_one {A : ℕ → Set X} (hA : Shrinking A) {p q : X} (hp : ∀ n, p ∈ A n)
    (hq : ∀ n, q ∈ A n) : p = q := by
  have h : edist p q ≤ 0 :=
    ge_of_tendsto' hA.diam fun n => edist_le_ediam_of_mem (hp n) (hq n)
  exact edist_le_zero.1 h

/-- Step 3. The tail `{xₙ, xₙ₊₁, …}`. -/
def tail (x : ℕ → X) (n : ℕ) : Set X := x '' Ici n

/-- Step 3. The set of all limits of sequences in `T`. -/
def limits (T : Set X) : Set X := {p | ∃ y : ℕ → X, (∀ k, y k ∈ T) ∧ Tendsto y atTop (𝓝 p)}

/-- Step 3. The set of the limits is the closure: the smallest closed set that contains `T`. -/
theorem limits_eq_closure (T : Set X) : limits T = closure T :=
  Set.ext fun _ => mem_closure_iff_seq_limit.symm

theorem limits_smallest (T : Set X) :
    IsClosed (limits T) ∧ T ⊆ limits T ∧ ∀ C, IsClosed C → T ⊆ C → limits T ⊆ C := by
  rw [limits_eq_closure]
  exact ⟨isClosed_closure, subset_closure, fun _ hC h => closure_minimal h hC⟩

/-- Step 3. A bound for the distances in `T` holds for the limits too. -/
theorem dist_limits {T : Set X} {ε : ℝ} (h : ∀ a ∈ T, ∀ b ∈ T, dist a b ≤ ε) :
    ∀ p ∈ limits T, ∀ q ∈ limits T, dist p q ≤ ε := by
  rintro p ⟨y, hy, hyp⟩ q ⟨z, hz, hzq⟩
  exact le_of_tendsto' (hyp.dist hzq) fun k => h _ (hy k) _ (hz k)

/-- Step 3. The closed tails of a Cauchy sequence are a shrinking chain. -/
theorem shrinking_tails {x : ℕ → X} (hx : CauchySeq x) : Shrinking fun n => limits (tail x n) where
  succ_subset n := by
    rintro p ⟨y, hy, hyp⟩
    exact ⟨y, fun k => image_mono (Ici_subset_Ici.2 n.le_succ) (hy k), hyp⟩
  nonempty n := ⟨x n, (limits_smallest _).2.1 ⟨n, self_mem_Ici, rfl⟩⟩
  closed n := (limits_smallest _).1
  diam := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      by_cases ht : ε = ⊤
      · exact ⟨1, one_pos, by simp [ht]⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' ht, ENNReal.ofReal_toReal_le⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx δ hδ
    refine ⟨N, fun n hn => ediam_le fun p hp q hq => ?_⟩
    have hd : ∀ a ∈ tail x n, ∀ b ∈ tail x n, dist a b ≤ δ := by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (hN i (le_trans hn hi) j (le_trans hn hj)).le
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal (dist_limits hd p hp q hq)).trans hδε

/-- Step 3. If all shrinking chains have a common point, the space is complete. -/
theorem complete (h : ∀ A : ℕ → Set X, Shrinking A → ∃ p, ∀ n, p ∈ A n) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  have hA := shrinking_tails hx
  obtain ⟨p, hp⟩ := h _ hA
  refine ⟨p, tendsto_iff_edist_tendsto_0.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA.diam
    (fun _ => bot_le) fun n => ?_
  exact edist_le_ediam_of_mem ((limits_smallest _).2.1 ⟨n, self_mem_Ici, rfl⟩) (hp n)

/-- `ana.near.nested.proof`. A metric space is complete if and only if every shrinking chain of
nonempty closed sets has a common point, and then there is exactly one such point. -/
theorem nested :
    (CompleteSpace X ↔ ∀ A : ℕ → Set X, Shrinking A → ∃ p, ∀ n, p ∈ A n) ∧
    (CompleteSpace X → ∀ A : ℕ → Set X, Shrinking A → ∃! p, ∀ n, p ∈ A n) := by
  refine ⟨⟨fun _ _ hA => common_point hA, complete⟩, fun _ A hA => ?_⟩
  obtain ⟨p, hp⟩ := common_point hA
  exact ⟨p, hp, fun q hq => at_most_one hA hq hp⟩

end Chain

/-! ## `ana.near.closed.proof` -/

section Closed

variable {X : Type*} [MetricSpace X]

/-- Step 1. A complete subset is closed. The space `X` need not be complete. -/
theorem closed_of_complete {A : Set X} (hA : CompleteSpace A) : IsClosed A := by
  -- a point is in `A` if every ball around it meets `A`
  have key : ∀ p : X, (∀ ε > 0, (ball p ε ∩ A).Nonempty) → p ∈ A := by
    intro p hp
    choose a ha using fun n : ℕ => hp (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hlim : Tendsto a atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (ha n).1).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    -- the sequence is a Cauchy sequence for the same distance in `A`
    have hc : CauchySeq fun n => (⟨a n, (ha n).2⟩ : A) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
      exact ⟨N, hN⟩
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
    have hq' : Tendsto a atTop (𝓝 (q : X)) := (continuous_subtypeVal.tendsto q).comp hq
    rw [tendsto_nhds_unique hlim hq']
    exact q.2
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  by_contra hne
  push Not at hne
  refine hp (key p fun ε hε => ?_)
  obtain ⟨y, hy, hyA⟩ := Set.not_subset.1 (hne ε hε)
  exact ⟨y, hy, not_not.1 hyA⟩

/-- Step 2. A closed subset of a complete space is complete. -/
theorem complete_of_closed [CompleteSpace X] {A : Set X} (hA : IsClosed A) : CompleteSpace A := by
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  have hc : CauchySeq fun n => (a n : X) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha ε hε
    exact ⟨N, hN⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  have hpA : p ∈ A := hA.mem_of_tendsto hp (Eventually.of_forall fun n => (a n).2)
  exact ⟨⟨p, hpA⟩, tendsto_subtype_rng.2 hp⟩

/-- `ana.near.closed.proof`. A complete subset is closed, a closed subset of a complete space is
complete, and so the two words agree for the subsets of a complete space. -/
theorem closed (A : Set X) :
    (CompleteSpace A → IsClosed A) ∧ (CompleteSpace X → IsClosed A → CompleteSpace A) ∧
    (CompleteSpace X → (CompleteSpace A ↔ IsClosed A)) :=
  ⟨closed_of_complete, fun _ => complete_of_closed,
    fun _ => ⟨closed_of_complete, complete_of_closed⟩⟩

end Closed

/-! ## `ana.near.false-nested.witness` -/

/-- The set `{1, 2, 3, …}`, without the usual distance. -/
def Points : Type := ℕ+

/-- Different points have the distance `1`. -/
noncomputable instance : MetricSpace Points := by
  classical
  exact
  { dist := fun m n => if m = n then 0 else 1
    dist_self := fun m => ite_eq_left rfl
    dist_comm := fun m n => by simp only [eq_comm]
    dist_triangle := fun k m n => by
      by_cases h1 : k = m <;> by_cases h2 : m = n <;> by_cases h3 : k = n <;>
        simp_all
    eq_of_dist_eq_zero := fun {m n} h => by
      by_contra hne
      simp [hne] at h }

theorem dist_of_ne {m n : Points} (h : m ≠ n) : dist m n = 1 := ite_eq_right h

theorem dist_le (m n : Points) : dist m n ≤ 1 := by
  by_cases h : m = n
  · simp [h]
  · exact (dist_of_ne h).le

theorem eq_of_dist_lt {m n : Points} (h : dist m n < 1) : m = n := by
  by_contra hne
  exact h.ne (dist_of_ne hne)

/-- A Cauchy sequence is constant from some index on. -/
theorem eventually_const {x : ℕ → Points} (hx : CauchySeq x) : ∃ N, ∀ n ≥ N, x n = x N := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hx 1 one_pos
  exact ⟨N, fun n hn => eq_of_dist_lt (hN n hn)⟩

instance points_complete : CompleteSpace Points := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨N, hN⟩ := eventually_const hx
  exact ⟨x N, tendsto_atTop_of_eventually_const hN⟩

/-- Every subset is closed, since a convergent sequence is constant from some index on. -/
theorem points_closed (A : Set Points) : IsClosed A := by
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  obtain ⟨N, hN⟩ := eventually_const hp.cauchySeq
  rw [tendsto_nhds_unique hp (tendsto_atTop_of_eventually_const hN)]
  exact hx N

/-- Every subset is bounded: its diameter is at most `1`. -/
theorem points_diam (A : Set Points) : ediam A ≤ 1 := by
  refine ediam_le fun p _ q _ => ?_
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (dist_le p q)

/-- The number `n + 1` as a point. -/
def pt (n : ℕ) : Points := n.succPNat

theorem pt_injective : Function.Injective pt := Nat.succPNat_injective

/-- The set `{n + 1, n + 2, …}`. -/
def far (n : ℕ) : Set Points := pt '' Ici n

theorem far_empty : ¬ ∃ p, ∀ n, p ∈ far n := by
  rintro ⟨p, hp⟩
  obtain ⟨k, -, rfl⟩ := hp 0
  obtain ⟨j, hj, hjk⟩ := hp (k + 1)
  have := pt_injective hjk
  have : k + 1 ≤ j := hj
  omega

/-- The diameter of each of the sets is `1`. -/
theorem far_diam (n : ℕ) : ediam (far n) = 1 := by
  refine le_antisymm (points_diam _) ?_
  have h := edist_le_ediam_of_mem (s := far n) (x := pt n) (y := pt (n + 1))
    ⟨n, self_mem_Ici, rfl⟩ ⟨n + 1, n.le_succ, rfl⟩
  rwa [edist_dist, dist_of_ne (pt_injective.ne (by omega)), ENNReal.ofReal_one] at h

/-- The points `1, 2, 3, …`, chosen in the sets, do not form a Cauchy sequence. -/
theorem not_cauchy : (∀ n, pt n ∈ far n) ∧ ¬ CauchySeq pt := by
  refine ⟨fun n => ⟨n, self_mem_Ici, rfl⟩, fun h => ?_⟩
  obtain ⟨N, hN⟩ := eventually_const h
  have := pt_injective (hN (N + 1) N.le_succ)
  omega

/-- The refuted claim for the space `X`. -/
def Claim (X : Type*) [MetricSpace X] : Prop :=
  ∀ A : ℕ → Set X, (∀ n, A (n + 1) ⊆ A n) → (∀ n, (A n).Nonempty) → (∀ n, IsClosed (A n)) →
    (∀ n, ediam (A n) ≠ ⊤) → ∃ p, ∀ n, p ∈ A n

theorem points_not_claim : ¬ Claim Points := fun h =>
  far_empty <| h far (fun n => image_mono (Ici_subset_Ici.2 n.le_succ))
    (fun n => ⟨pt n, not_cauchy.1 n⟩) (fun _ => points_closed _)
    (fun n => by rw [far_diam]; exact ENNReal.one_ne_top)

/-- What is true: the claim holds in `ℝᵐ`, because bounded sequences have convergent
subsequences. -/
theorem euclidean (m : ℕ) : Claim (EuclideanSpace ℝ (Fin m)) := by
  intro A hsub hne hcl hdiam
  have hanti : Antitone A := antitone_nat_of_succ_le hsub
  choose x hx using hne
  obtain ⟨p, -, φ, hφ, hp⟩ := tendsto_subseq_of_bounded
    (isBounded_iff_ediam_ne_top.2 (hdiam 0)) fun n => hanti n.zero_le (hx n)
  refine ⟨p, fun N => (hcl N).mem_of_tendsto hp ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hanti (hk.trans (hφ.id_le k)) (hx _)

/-- `ana.near.false-nested.witness`. The claim does not hold for all complete metric spaces: the points
`1, 2, 3, …` at the distance `1` from each other are a counterexample. All the sets in it have the
diameter `1`, and the points chosen in them do not form a Cauchy sequence. The claim is true in
`ℝᵐ`. -/
theorem false_nested :
    (¬ ∀ (X : Type) [MetricSpace X] [CompleteSpace X], Claim X) ∧
    ((∀ n, ediam (far n) = 1) ∧ (∀ n, pt n ∈ far n) ∧ ¬ CauchySeq pt) ∧
    ∀ m : ℕ, Claim (EuclideanSpace ℝ (Fin m)) :=
  ⟨fun h => points_not_claim (h Points), ⟨far_diam, not_cauchy⟩, euclidean⟩

end Arche.Lessons.First.W5Near.Nested
