import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Cut a space into small clopen pieces

`ZeroDim`, `Small` and `Pieces` fix the words of `top.characterisations.words`; the four steps of
`top.characterisations.partition.proof` follow in their order.
-/

open Set Filter Topology TopologicalSpace

namespace Arche.Lessons.Recognition.Partition

universe u

/-- Every open set is a union of clopen sets. -/
def ZeroDim (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ O : Set X, IsOpen O → ∃ S : Set (Set X), (∀ C ∈ S, IsClopen C) ∧ O = ⋃₀ S

/-- The diameter is at most `ε`. -/
def Small {X : Type*} [MetricSpace X] (ε : ℝ) (W : Set X) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ ε

/-- `W` is a family of pairwise disjoint nonempty clopen sets of diameter at most `ε` with
union `C`. -/
structure Pieces {X : Type*} [MetricSpace X] (C : Set X) (ε : ℝ) {ι : Type*} (W : ι → Set X) :
    Prop where
  clopen : ∀ i, IsClopen (W i)
  nonempty : ∀ i, (W i).Nonempty
  small : ∀ i, Small ε (W i)
  disjoint : Pairwise fun i j => Disjoint (W i) (W j)
  union : ⋃ i, W i = C

theorem zeroDim_iff {X : Type*} [TopologicalSpace X] :
    ZeroDim X ↔ ∀ O : Set X, IsOpen O → ∀ x ∈ O, ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ O := by
  constructor
  · intro h O hO x hx
    obtain ⟨S, hS, rfl⟩ := h O hO
    obtain ⟨C, hC, hxC⟩ := hx
    exact ⟨C, hS C hC, hxC, subset_sUnion_of_mem hC⟩
  · intro h O hO
    refine ⟨{C | IsClopen C ∧ C ⊆ O}, fun C hC => hC.1, Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨C, hC, hxC, hCO⟩ := h O hO x hx
      exact ⟨C, ⟨hC, hCO⟩, hxC⟩
    · exact sUnion_subset fun C hC => hC.2

/-! ### Step 1 -/

/-- Only countably many numbers are distances from `x`. -/
theorem exists_radius {X : Type*} [MetricSpace X] [Countable X] (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ ρ, 0 < ρ ∧ ρ < r ∧ ∀ y, dist y x ≠ ρ := by
  have hc : (range fun y => dist y x).Countable := countable_range _
  obtain ⟨ρ, hρ, h0, h1⟩ := (hc.dense_compl ℝ).exists_between hr
  exact ⟨ρ, h0, h1, fun y hy => hρ ⟨y, hy⟩⟩

theorem countable_zeroDim (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [Countable X] :
    ZeroDim X ∧ SeparableSpace X := by
  let := metrizableSpaceMetric X
  refine ⟨zeroDim_iff.mpr fun O hO x hx => ?_, ⟨univ, countable_univ, dense_univ⟩⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO x hx
  obtain ⟨ρ, h0, h1, hne⟩ := exists_radius x hr
  have heq : Metric.ball x ρ = Metric.closedBall x ρ := by
    ext y
    exact ⟨fun h => Metric.mem_closedBall.mpr (Metric.mem_ball.mp h).le,
      fun h => Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp h) (hne y))⟩
  exact ⟨Metric.ball x ρ, ⟨heq ▸ Metric.isClosed_closedBall, Metric.isOpen_ball⟩,
    Metric.mem_ball_self h0, (Metric.ball_subset_ball h1.le).trans hrO⟩

/-! ### Step 2 -/

theorem compact_separable (X : Type*) [MetricSpace X] [CompactSpace X] : SeparableSpace X := by
  have h : ∀ n : ℕ, ∃ t : Set X, t.Finite ∧ univ ⊆ ⋃ x ∈ t, Metric.ball x (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨t, -, ht, hc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
      (e := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨t, ht, hc⟩
  choose t ht hc using h
  refine ⟨⋃ n, t n, countable_iUnion fun n => (ht n).countable, Metric.dense_iff.mpr ?_⟩
  intro x r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc n (mem_univ x))
  refine ⟨y, ?_, mem_iUnion.mpr ⟨n, hy⟩⟩
  rw [Metric.mem_ball, dist_comm]
  exact (Metric.mem_ball.mp hxy).trans hn

/-- The intersection of all clopen sets that contain `x`. -/
def quasi {X : Type*} [TopologicalSpace X] (x : X) : Set X :=
  {y | ∀ C, IsClopen C → x ∈ C → y ∈ C}

theorem isClosed_quasi {X : Type*} [TopologicalSpace X] (x : X) : IsClosed (quasi x) := by
  have : quasi x = ⋂ C : {C : Set X // IsClopen C ∧ x ∈ C}, C.1 := by
    ext y; simp [quasi]
  rw [this]
  exact isClosed_iInter fun C => C.2.1.isClosed

/-- Finitely many complements of clopen sets that contain `x` cover the complement of an open set
that contains the intersection of all of them. -/
theorem clopen_inside {X : Type*} [TopologicalSpace X] [CompactSpace X] {x : X} {O : Set X}
    (hO : IsOpen O) (h : quasi x ⊆ O) : ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ O := by
  obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover
    (fun C : {C : Set X // IsClopen C ∧ x ∈ C} => C.1ᶜ) (fun C => C.2.1.compl.isOpen) (by
      intro y hy
      by_contra hn
      refine hy (h fun C hC hx => ?_)
      by_contra hyC
      exact hn (mem_iUnion.mpr ⟨⟨C, hC, hx⟩, hyC⟩))
  refine ⟨⋂ C ∈ t, C.1, isClopen_biInter_finset fun C _ => C.2.1,
    mem_iInter₂.mpr fun C _ => C.2.2, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp (ht hn)
  exact hyC (mem_iInter₂.mp hy C hC)

theorem quasi_part {X : Type*} [TopologicalSpace X] [CompactSpace X] [T4Space X] {x : X}
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hQ : quasi x = A ∪ B) (hx : x ∈ A) : B = ∅ := by
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hd
  obtain ⟨C, hC, hxC, hCUV⟩ := clopen_inside (hU.union hV)
    (hQ ▸ union_subset_union hAU hBV : quasi x ⊆ U ∪ V)
  have heq : C ∩ U = C \ V := by
    ext y
    constructor
    · exact fun h => ⟨h.1, fun hv => disjoint_left.mp hUV h.2 hv⟩
    · exact fun h => ⟨h.1, (hCUV h.1).resolve_right h.2⟩
  have hclopen : IsClopen (C ∩ U) :=
    ⟨heq ▸ hC.isClosed.sdiff hV, hC.isOpen.inter hU⟩
  have hsub : quasi x ⊆ U := fun y hy => (hy _ hclopen ⟨hxC, hAU hx⟩).2
  refine eq_empty_of_forall_notMem fun y hy => ?_
  exact disjoint_left.mp hUV (hsub (hQ ▸ Or.inr hy)) (hBV hy)

theorem quasi_preconnected {X : Type*} [TopologicalSpace X] [CompactSpace X] [T4Space X] (x : X) :
    IsPreconnected (quasi x) := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hAB hQA hQB
  by_contra hn
  have hd : Disjoint (quasi x ∩ A) (quasi x ∩ B) :=
    disjoint_left.mpr fun y h1 h2 => hn ⟨y, h1.1, h1.2, h2.2⟩
  have hu : quasi x = quasi x ∩ A ∪ quasi x ∩ B := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hAB]
  have cA := (isClosed_quasi x).inter hA
  have cB := (isClosed_quasi x).inter hB
  have hx : x ∈ quasi x := fun _ _ h => h
  rcases hAB hx with h | h
  · exact hQB.ne_empty (quasi_part cA cB hd hu ⟨hx, h⟩)
  · exact hQA.ne_empty (quasi_part cB cA hd.symm ((union_comm _ _).trans hu.symm).symm ⟨hx, h⟩)

theorem compact_zeroDim (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] : ZeroDim X ∧ SeparableSpace X := by
  let := metrizableSpaceMetric X
  refine ⟨zeroDim_iff.mpr fun O hO x hx => clopen_inside hO fun y hy => ?_, compact_separable X⟩
  have h : y = x := (quasi_preconnected x).subsingleton hy fun _ _ h => h
  exact h ▸ hx

/-! ### Step 3 -/

/-- If each point of `C` has a clopen set `W x ⊆ C`, then `C` is a disjoint union of a sequence
of clopen sets, perhaps empty, each inside some `W x`. -/
theorem disjoint_refinement {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {C : Set X} (hne : C.Nonempty) (W : X → Set X)
    (hW : ∀ x ∈ C, IsClopen (W x) ∧ x ∈ W x ∧ W x ⊆ C) :
    ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      ⋃ n, U n = C ∧ ∀ n, ∃ x ∈ C, U n ⊆ W x := by
  -- the members of the base that lie in some `W x`, and the chosen `W x`
  let S := {B : Set X // B ∈ countableBasis X ∧ ∃ x ∈ C, B ⊆ W x}
  have : Countable S :=
    ((countable_countableBasis X).mono
      (s₁ := {B | B ∈ countableBasis X ∧ ∃ x ∈ C, B ⊆ W x}) fun B hB => hB.1).to_subtype
  have hS : ∀ B : S, ∃ x ∈ C, B.1 ⊆ W x := fun B => B.2.2
  choose c hcC hc using hS
  have cover : ∀ x ∈ C, ∃ B : S, x ∈ B.1 := by
    intro x hx
    obtain ⟨B, hB, hxB, hBW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (hW x hx).2.1 (hW x hx).1.isOpen
    exact ⟨⟨B, hB, x, hx, hBW⟩, hxB⟩
  have : Nonempty S := let ⟨x, hx⟩ := hne; let ⟨B, _⟩ := cover x hx; ⟨B⟩
  obtain ⟨e, he⟩ := exists_surjective_nat S
  let V : ℕ → Set X := fun n => W (c (e n))
  have hV : ∀ n, IsClopen (V n) := fun n => (hW _ (hcC _)).1
  refine ⟨fun n => V n \ ⋃ k ∈ Finset.range n, V k, fun n => (hV n).diff
    (isClopen_biUnion_finset fun k _ => hV k), ?_, ?_, fun n => ⟨_, hcC (e n), sdiff_subset⟩⟩
  · have key : ∀ i j, i < j → Disjoint (V i \ ⋃ k ∈ Finset.range i, V k)
        (V j \ ⋃ k ∈ Finset.range j, V k) := fun i j hij =>
      disjoint_left.mpr fun y h1 h2 =>
        h2.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hij, h1.1⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  · refine Subset.antisymm (iUnion_subset fun n => sdiff_subset.trans (hW _ (hcC _)).2.2) ?_
    intro x hx
    classical
    obtain ⟨B, hB⟩ := cover x hx
    obtain ⟨m, rfl⟩ := he B
    have hex : ∃ n, x ∈ V n := ⟨m, hc _ hB⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun h => ?_⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp h
    exact Nat.find_min hex (Finset.mem_range.mp hk) hxk

/-- Leave out the empty sets of the sequence. -/
theorem drop_empty {X : Type*} [MetricSpace X] {C : Set X} {ε : ℝ} {U : ℕ → Set X}
    (hU : ∀ n, IsClopen (U n)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hu : ⋃ n, U n = C) (hs : ∀ n, Small ε (U n)) :
    Pieces C ε fun n : {n // (U n).Nonempty} => U n where
  clopen n := hU n
  nonempty n := n.2
  small n := hs n
  disjoint i j hij := hd fun h => hij (Subtype.ext h)
  union := by
    rw [← hu]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨⟨n, x, hn⟩, hn⟩⟩

theorem Pieces.reindex {X : Type*} [MetricSpace X] {C : Set X} {ε : ℝ} {ι κ : Type*}
    {W : ι → Set X} (h : Pieces C ε W) (e : κ ≃ ι) : Pieces C ε fun k => W (e k) where
  clopen _ := h.clopen _
  nonempty _ := h.nonempty _
  small _ := h.small _
  disjoint _ _ hij := h.disjoint fun h' => hij (e.injective h')
  union := (e.surjective.iUnion_comp W).trans h.union

/-- A small clopen neighbourhood inside `C` and inside a given neighbourhood. -/
theorem small_clopen {X : Type*} [MetricSpace X] (h0 : ZeroDim X) {C : Set X} (hC : IsClopen C)
    {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ C) {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ W, IsClopen W ∧ x ∈ W ∧ W ⊆ C ∧ W ⊆ O ∧ Small ε W := by
  obtain ⟨W, hW, hxW, hWO⟩ := zeroDim_iff.mp h0
    (C ∩ interior O ∩ Metric.ball x (ε / 2))
    ((hC.isOpen.inter isOpen_interior).inter Metric.isOpen_ball) x
    ⟨⟨hx, mem_interior_iff_mem_nhds.mpr hO⟩, Metric.mem_ball_self (half_pos hε)⟩
  refine ⟨W, hW, hxW, fun y hy => (hWO hy).1.1, fun y hy => interior_subset (hWO hy).1.2,
    fun y hy z hz => ?_⟩
  have h1 := Metric.mem_ball.mp (hWO hy).2
  have h2 := Metric.mem_ball.mp (hWO hz).2
  linarith [dist_triangle_right y z x]

theorem exists_pieces {X : Type*} [MetricSpace X] [SeparableSpace X] (h0 : ZeroDim X) {C : Set X}
    (hC : IsClopen C) (hne : C.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (∃ n, ∃ W : Fin n → Set X, Pieces C ε W) ∨ ∃ W : ℕ → Set X, Pieces C ε W := by
  have := UniformSpace.secondCountable_of_separable X
  have h : ∀ x, ∃ W, x ∈ C → IsClopen W ∧ x ∈ W ∧ W ⊆ C ∧ Small ε W := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨W, h1, h2, h3, -, h4⟩ := small_clopen h0 hC hε hx univ_mem
      exact ⟨W, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose W hW using h
  obtain ⟨U, hU, hd, hu, hs⟩ := disjoint_refinement hne W
    fun x hx => ⟨(hW x hx).1, (hW x hx).2.1, (hW x hx).2.2.1⟩
  have hp := drop_empty hU hd hu fun n y hy z hz =>
    let ⟨x, hx, hsub⟩ := hs n
    (hW x hx).2.2.2 y (hsub hy) z (hsub hz)
  rcases finite_or_infinite {n // (U n).Nonempty} with hf | hi
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {n // (U n).Nonempty}
    exact Or.inl ⟨n, _, hp.reindex e.symm⟩
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {n // (U n).Nonempty})
    exact Or.inr ⟨_, hp.reindex e⟩

/-- No set can be left out of a covering by disjoint nonempty sets. -/
theorem Pieces.finite {X : Type*} [MetricSpace X] {C : Set X} (hC : IsCompact C) {ε : ℝ}
    {ι : Type*} {W : ι → Set X} (h : Pieces C ε W) : Finite ι := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover W (fun i => (h.clopen i).isOpen) h.union.ge
  refine finite_univ_iff.mp (t.finite_toSet.subset fun i _ => ?_)
  obtain ⟨x, hx⟩ := h.nonempty i
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ht (h.union ▸ mem_iUnion.mpr ⟨i, hx⟩))
  by_cases hij : i = j
  · exact hij ▸ hj
  · exact (disjoint_left.mp (h.disjoint hij) hx hxj).elim

/-! ### Step 4 -/

/-- A sequence in `C` such that each point of `C` has a neighbourhood with finitely many terms. -/
theorem scattered_sequence {X : Type*} [MetricSpace X] {C : Set X} (hC : ¬ IsCompact C) :
    ∃ y : ℕ → X, (∀ n, y n ∈ C) ∧ ∀ x ∈ C, ∃ O ∈ 𝓝 x, {n | y n ∈ O}.Finite := by
  rw [isCompact_iff_isSeqCompact] at hC
  simp only [IsSeqCompact, not_forall] at hC
  obtain ⟨y, hy, hn⟩ := hC
  refine ⟨y, hy, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hn ⟨x, hx, MapClusterPt.tendsto_subseq ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro O hO
  exact Nat.frequently_atTop_iff_infinite.mpr (hcon O hO)

theorem exists_infinite {X : Type*} [MetricSpace X] [SeparableSpace X] (h0 : ZeroDim X) {C : Set X}
    (hC : IsClopen C) (hne : C.Nonempty) {ε : ℝ} (hε : 0 < ε) (hnc : ¬ IsCompact C) :
    ∃ W : ℕ → Set X, Pieces C ε W := by
  have := UniformSpace.secondCountable_of_separable X
  obtain ⟨y, hyC, hy⟩ := scattered_sequence hnc
  have h : ∀ x, ∃ W, x ∈ C → IsClopen W ∧ x ∈ W ∧ W ⊆ C ∧ Small ε W ∧ {n | y n ∈ W}.Finite := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨O, hO, hf⟩ := hy x hx
      obtain ⟨W, h1, h2, h3, h5, h4⟩ := small_clopen h0 hC hε hx hO
      exact ⟨W, fun _ => ⟨h1, h2, h3, h4, hf.subset fun n hn => h5 hn⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose W hW using h
  obtain ⟨U, hU, hd, hu, hs⟩ := disjoint_refinement hne W
    fun x hx => ⟨(hW x hx).1, (hW x hx).2.1, (hW x hx).2.2.1⟩
  have hp := drop_empty hU hd hu fun n y hy z hz =>
    let ⟨x, hx, hsub⟩ := hs n
    (hW x hx).2.2.2.1 y (hsub hy) z (hsub hz)
  have hi : Infinite {n // (U n).Nonempty} := by
    refine not_finite_iff_infinite.mp fun hf => ?_
    -- finitely many pieces contain only finitely many terms of the sequence
    have hfin : (⋃ i : {n // (U n).Nonempty}, {n | y n ∈ U i}).Finite :=
      finite_iUnion fun i => let ⟨x, hx, hsub⟩ := hs i
        (hW x hx).2.2.2.2.subset fun n hn => hsub hn
    refine infinite_univ (hfin.subset fun n _ => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hp.union.ge (hyC n))
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {n // (U n).Nonempty})
  exact ⟨_, hp.reindex e⟩

/-- top.characterisations.partition.proof -/
theorem partition :
    (∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [Countable X],
      ZeroDim X ∧ SeparableSpace X) ∧
    (∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
      [TotallyDisconnectedSpace X], ZeroDim X ∧ SeparableSpace X) ∧
    ∀ (X : Type u) [MetricSpace X] [SeparableSpace X], ZeroDim X →
      ∀ C : Set X, IsClopen C → C.Nonempty → ∀ ε : ℝ, 0 < ε →
        ((∃ n, ∃ W : Fin n → Set X, Pieces C ε W) ∨ ∃ W : ℕ → Set X, Pieces C ε W) ∧
        (IsCompact C → ¬ ∃ W : ℕ → Set X, Pieces C ε W) ∧
        (¬ IsCompact C → ∃ W : ℕ → Set X, Pieces C ε W) :=
  ⟨fun X => countable_zeroDim X, fun X => compact_zeroDim X, fun _ _ _ h0 _ hC hne _ hε =>
    ⟨exists_pieces h0 hC hne hε, fun hc ⟨_, hW⟩ => not_finite_iff_infinite.mpr inferInstance
      (hW.finite hc), exists_infinite h0 hC hne hε⟩⟩

end Arche.Lessons.Recognition.Partition
