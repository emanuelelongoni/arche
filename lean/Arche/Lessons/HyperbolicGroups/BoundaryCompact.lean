import Arche.Lessons.HyperbolicGroups.BoundaryTopology
import Arche.Lessons.HyperbolicGroups.Shared
import Mathlib.Order.Filter.AtTopBot.Basic

/-! `grp.hyperbolic.boundary-compact`: sequences in a hyperbolic group and in its boundary have
subsequences that converge to a point of the boundary. -/

namespace Arche.Lessons.HyperbolicGroups.BoundaryCompact

open Arche.Lessons.HyperbolicGroups Boundary BoundaryTopology Filter Topology

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ}

/-- One of the finitely many points at the distance `n` occurs infinitely often. -/
lemma constant (W : WordLike G) {L : ℕ → ℕ} {p : ℕ → ℕ → G}
    (len : ∀ i, ∀ n ≤ L i, dist 1 (p i n) = n) (far : ∀ n, ∃ m, ∀ i ≥ m, n ≤ L i) (n : ℕ)
    (A : {A : Set ℕ // A.Infinite}) : ∃ c, {i ∈ A.1 | n ≤ L i ∧ p i n = c}.Infinite := by
  by_contra! all
  obtain ⟨m, hm⟩ := far n
  refine A.2 (((W.ball 1 n).biUnion fun c _ => all c).union (Set.finite_lt_nat m) |>.subset ?_)
  intro i hi
  by_cases im : i < m
  · exact Or.inr im
  · have k := hm i (not_lt.mp im)
    exact Or.inl (Set.mem_biUnion (x := p i n) (len i n k).le ⟨hi, k, rfl⟩)

/-- Step 1: geodesics with a common beginning. -/
lemma beginning (W : WordLike G) (g : ℕ → G)
    (far : ∀ r : ℝ, ∃ m, ∀ i ≥ m, r ≤ dist 1 (g i)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ h : ℕ → G, (∀ m n : ℕ, gp (h m) (h n) 1 = min m n) ∧
      ∀ n, ∀ i ≥ n, gp (g (f i)) (h n) 1 = n := by
  choose L p hL p0 pL iso using fun i => W.geo 1 (g i)
  have len (i n : ℕ) (hn : n ≤ L i) : dist 1 (p i n) = n := by
    rw [← p0 i, iso i 0 (Nat.zero_le _) n hn]; simp
  have far' (n : ℕ) : ∃ m, ∀ i ≥ m, n ≤ L i := (far n).imp fun _ k i hi => by
    exact_mod_cast (k i hi).trans_eq (hL i)
  -- the subsequences, one inside the other, as sets of indices
  choose c hc using constant W len far'
  let A : ℕ → {A : Set ℕ // A.Infinite} := fun n =>
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun n A => ⟨_, hc n A⟩) n
  have down (n : ℕ) : (A (n + 1)).1 ⊆ (A n).1 := fun i hi => hi.1
  have anti {m n : ℕ} (le : m ≤ n) : (A n).1 ⊆ (A m).1 :=
    antitone_nat_of_succ_le (f := fun n => (A n).1) down le
  -- the member with the number `i` of the subsequence with the number `i`
  obtain ⟨f, hf, mem⟩ := extraction_forall_of_frequently (P := fun n k => k ∈ (A (n + 1)).1)
    fun n => Nat.frequently_atTop_iff_infinite.mpr (A (n + 1)).2
  let h (n : ℕ) : G := c n (A n)
  have on (n i : ℕ) (hi : n ≤ i) : n ≤ L (f i) ∧ p (f i) n = h n :=
    (anti (Nat.succ_le_succ hi) (mem i)).2
  refine ⟨f, hf, h, fun m n => ?_, fun n i hi => ?_⟩
  · obtain ⟨m1, m2⟩ := on m (max m n) (le_max_left _ _)
    obtain ⟨n1, n2⟩ := on n (max m n) (le_max_right _ _)
    rw [← m2, ← n2]
    unfold gp
    rw [dist_comm _ 1, dist_comm _ 1, len _ _ m1, len _ _ n1, iso _ m m1 n n1]
    rcases le_total m n with le | le
    · have : (m : ℝ) ≤ n := by exact_mod_cast le
      rw [min_eq_left le, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · have : (n : ℝ) ≤ m := by exact_mod_cast le
      rw [min_eq_right le, abs_of_nonneg (by linarith)]; ring
  · obtain ⟨n1, n2⟩ := on n i hi
    have k : dist (p (f i) n) (g (f i)) = L (f i) - n := by
      have : (n : ℝ) ≤ L (f i) := by exact_mod_cast n1
      conv_lhs => rw [← pL (f i)]
      rw [iso _ n n1 _ le_rfl, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [← n2]
    unfold gp
    rw [dist_comm _ 1, dist_comm _ 1, len _ _ n1, dist_comm (g _), k, hL]
    ring

/-- Different elements leave every ball. -/
lemma leaves (W : WordLike G) {u : ℕ → G} (hu : Function.Injective u) (r : ℝ) :
    ∃ m, ∀ i ≥ m, r ≤ dist 1 (u i) := by
  obtain ⟨b, hb⟩ := ((W.ball 1 r).preimage (f := u) hu.injOn).bddAbove
  refine ⟨b + 1, fun i hi => ?_⟩
  by_contra! lt
  have : i ≤ b := hb lt.le
  omega

/-- Step 2, part (a). -/
lemma in_group (W : WordLike G) (hG : Hyp G δ) {u : ℕ → G} (hu : Function.Injective u) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ToInfinity 1 (u ∘ f) := by
  obtain ⟨f, hf, h, -, k⟩ := beginning W u (leaves W hu)
  refine ⟨f, hf, fun r => ⟨⌈r + δ⌉₊, fun i hi j hj => ?_⟩⟩
  have four := hG.2 (u (f i)) (u (f j)) (h ⌈r + δ⌉₊) 1
  rw [k _ i hi, gp_comm (h _), k _ j hj, min_self] at four
  exact le_trans (by linarith [Nat.le_ceil (r + δ)]) four

/-- Step 3, part (b). -/
lemma in_boundary (W : WordLike G) (hG : Hyp G δ) (u : ℕ → Bdry hG (1 : G)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ η, Tendsto (u ∘ f) atTop (𝓝 η) := by
  choose x hx using fun i => rep_exists (u i)
  have conv (i : ℕ) : ∃ k, ∀ a ≥ k, ∀ b ≥ k, (i : ℝ) ≤ gp (x i a) (x i b) 1 := by
    obtain ⟨t, -⟩ := hx i; exact t i
  choose k hk using conv
  have far (r : ℝ) : ∃ m, ∀ i ≥ m, r ≤ dist 1 (x i (k i)) := by
    refine ⟨⌈r⌉₊, fun i hi => ?_⟩
    have a := (hk i _ le_rfl _ le_rfl).trans (gp_le_left _ _ _)
    rw [dist_comm] at a
    exact ((Nat.le_ceil r).trans (by exact_mod_cast hi)).trans a
  obtain ⟨f, hf, h, hh, gh⟩ := beginning W (fun i => x i (k i)) far
  have hinf : ToInfinity 1 h := fun r => ⟨⌈r⌉₊, fun i hi j hj => by
    rw [hh]
    exact (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_min hi hj))⟩
  refine ⟨f, hf, point hG 1 h hinf, (tendsto_iff 1).mpr ?_⟩
  rw [EReal.tendsto_nhds_top_iff_real]
  intro r
  let n := ⌈r + 4 * δ⌉₊ + 1
  have hn : r < (n : ℝ) - 4 * δ := by
    have := Nat.le_ceil (r + 4 * δ)
    simp only [n]; push_cast; linarith
  refine eventually_atTop.mpr ⟨n, fun i hi => ?_⟩
  have key := le_gpInf (hx (f i)) ⟨hinf, rfl⟩ (v := 1) (r := n - 2 * δ) fun a =>
    ⟨max a (k (f i)), le_max_left _ _, max a n, le_max_left _ _, Chains.three hG
      ((Nat.cast_le.mpr (hi.trans (hf.id_le i))).trans
        (hk (f i) _ (le_max_right _ _) _ le_rfl))
      (gh n i hi).ge (by rw [hh, min_eq_left (le_max_right _ _)])⟩
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) key

/-- Step 4, part (c). -/
lemma empty_iff (W : WordLike G) (hG : Hyp G δ) : IsEmpty (Bdry hG (1 : G)) ↔ Finite G := by
  constructor
  · intro e
    by_contra inf
    rw [not_finite_iff_infinite] at inf
    obtain ⟨f, -, k⟩ := in_group W hG (Infinite.natEmbedding G).injective
    exact e.false (point hG 1 _ k)
  · intro fin
    obtain ⟨b, hb⟩ := (Set.finite_range fun q : G × G => gp q.1 q.2 1).bddAbove
    refine ⟨fun ξ => ?_⟩
    obtain ⟨x, hx, -⟩ := point_surj hG 1 ξ
    obtain ⟨n, hn⟩ := hx (b + 1)
    linarith [hn n le_rfl n le_rfl, hb ⟨(x n, x n), rfl⟩]
end

/-- `grp.hyperbolic.boundary-compact.proof` -/
theorem certificate {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (hG : Hyp (WordSpace S) δ) :
    (∀ u : ℕ → WordSpace S, Function.Injective u →
      ∃ f : ℕ → ℕ, StrictMono f ∧ ToInfinity 1 (u ∘ f)) ∧
    (∀ u : ℕ → Bdry hG (1 : WordSpace S),
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ η, Tendsto (u ∘ f) atTop (𝓝 η)) ∧
    (IsEmpty (Bdry hG (1 : WordSpace S)) ↔ Finite G) :=
  ⟨fun _ => in_group (wordLike S) hG, in_boundary (wordLike S) hG, empty_iff (wordLike S) hG⟩

end Arche.Lessons.HyperbolicGroups.BoundaryCompact
