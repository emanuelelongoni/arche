import Arche.Lessons.CoveringDimension.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Dimension zero

Certifies `top.dimension.zero.proof`. The condition `dim X ≤ 0` is `CovLE X 1`.
-/

namespace Arche.Lessons.CoveringDimension.Zero
open Set Metric TopologicalSpace Basic

/-- Condition (b): disjoint closed sets are separated by clopen sets. -/
def ClopenSeparated (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ C, IsClopen C ∧ A ⊆ C ∧ B ∩ C = ∅

/-- Condition (c): the clopen sets are a base. -/
def ClopenBase (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U

/-- The sets of a list of order at most `1` are disjoint. -/
theorem eq_of_mem {X ι : Type*} {V : ι → Set X} (h : OrdLE 1 V) {x : X} {i j : ι} (hi : x ∈ V i)
    (hj : x ∈ V j) : i = j :=
  encard_le_one_iff.1 (by simpa using h x) i j hi hj

section
variable {X : Type*} [TopologicalSpace X]

/-- A covering by two open sets has a shrinking by two disjoint open sets, if `dim ≤ 0`. -/
theorem two_sets (h : CovLE X 1) {U U' : Set X} (hU : IsOpen U) (hU' : IsOpen U')
    (hc : ∀ x, x ∈ U ∨ x ∈ U') : ∃ C D : Set X, IsOpen C ∧ IsOpen D ∧ Disjoint C D ∧
      C ∪ D = univ ∧ C ⊆ U ∧ D ⊆ U' := by
  obtain ⟨V, hV, ho⟩ := h 2 ![U, U'] (fun i => by fin_cases i; exacts [hU, hU']) fun x =>
    (hc x).elim (fun hx => ⟨0, hx⟩) fun hx => ⟨1, hx⟩
  refine ⟨V 0, V 1, hV.isOpen 0, hV.isOpen 1, ?_, ?_, hV.sub 0, hV.sub 1⟩
  · exact disjoint_left.2 fun x h0 h1 => absurd (eq_of_mem ho h0 h1) (by decide)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hV.cover x
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]

/-- Step 1. Use the covering by `X ∖ B` and `X ∖ A`. -/
theorem separated_of_covLE (h : CovLE X 1) : ClopenSeparated X := by
  intro A B hA hB hAB
  obtain ⟨C, D, hC, hD, hd, hu, hCB, hDA⟩ := two_sets h hB.isOpen_compl hA.isOpen_compl fun x => by
    by_cases hx : x ∈ B
    · exact Or.inr fun hx' => disjoint_left.1 hAB hx' hx
    · exact Or.inl hx
  have hc : Cᶜ = D := (IsCompl.of_eq (disjoint_iff_inter_eq_empty.1 hd) hu).compl_eq
  refine ⟨C, ⟨⟨hc ▸ hD⟩, hC⟩, fun x hx => ?_, ?_⟩
  · by_contra hn
    exact hDA (hc ▸ (show x ∈ Cᶜ from hn)) hx
  · exact eq_empty_of_forall_notMem fun x hx => hCB hx.2 hx.1

/-- Step 2. Apply the condition to `{x}` and `X ∖ U`. -/
theorem base_of_separated [T1Space X] (h : ClopenSeparated X) : ClopenBase X := by
  intro x U hU hx
  obtain ⟨C, hC, hxC, hUC⟩ := h {x} Uᶜ isClosed_singleton hU.isClosed_compl
    (disjoint_singleton_left.2 fun h => h hx)
  refine ⟨C, hC, hxC rfl, fun y hy => ?_⟩
  by_contra hn
  exact (hUC ▸ (⟨hn, hy⟩ : y ∈ Uᶜ ∩ C) : y ∈ (∅ : Set X))

/-- Step 3. Countably many small clopen sets `C j` cover the space, and the sets
`D j = C j ∖ (C 0 ∪ ⋯ ∪ C (j - 1))` are clopen and disjoint. -/
theorem covLE_of_base [SecondCountableTopology X] (h : ClopenBase X) : CovLE X 1 := by
  intro k U hU hc
  rcases isEmpty_or_nonempty X with hX | hX
  · exact CovLE.of_isEmpty 1 k U hU hc
  choose i hi using hc
  choose N hN hxN hNU using fun x => h x (U (i x)) (hU _) (hi x)
  obtain ⟨s, hs, hsc⟩ := TopologicalSpace.countable_cover_nhds fun x => (hN x).isOpen.mem_nhds (hxN x)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (hsc.symm ▸ mem_univ x : x ∈ ⋃ x ∈ s, N x)
    exact ⟨y, hy⟩
  obtain ⟨u, rfl⟩ := hs.exists_eq_range hne
  let C : ℕ → Set X := fun j => N (u j)
  let D : ℕ → Set X := fun j => C j \ ⋃ l ∈ Finset.range j, C l
  have hD : ∀ j, IsClopen (D j) := fun j =>
    (hN _).diff ((Finset.range j).finite_toSet.isClopen_biUnion fun l _ => hN _)
  refine exists_shrinking_of_refinement (W := D) (fun j => (hD j).isOpen) (fun x => ?_)
    (fun j => ⟨i (u j), sdiff_subset.trans (hNU _)⟩) fun x => ?_
  · have hex : ∃ j, x ∈ C j := by
      have : x ∈ ⋃ x ∈ range u, N x := hsc.symm ▸ mem_univ x
      simpa [C] using this
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [mem_iUnion, Finset.mem_range, not_exists]
    exact fun l hl => Nat.find_min hex hl
  · -- the sets `D j` are disjoint
    have key : ∀ a b, x ∈ D a → x ∈ D b → ¬ a < b := fun a b ha hb hab =>
      hb.2 (mem_iUnion₂.2 ⟨a, Finset.mem_range.2 hab, ha.1⟩)
    rw [Nat.cast_one, encard_le_one_iff]
    intro a b ha hb
    exact le_antisymm (not_lt.1 (key b a hb ha)) (not_lt.1 (key a b ha hb))

end

/-- Step 4, countable spaces: some small radius is not a distance from `x`. -/
theorem countable_base (X : Type*) [MetricSpace X] [Countable X] : ClopenBase X := by
  intro x U hU hx
  obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hU x hx
  obtain ⟨r, hr, h0, h1⟩ := ((countable_range (dist x)).dense_compl ℝ).exists_between hε
  have hs : ball x r = closedBall x r := by
    refine Subset.antisymm ball_subset_closedBall fun y hy => ?_
    exact mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hy) fun he => hr ⟨y, by rw [dist_comm, he]⟩)
  exact ⟨ball x r, ⟨hs ▸ isClosed_closedBall, isOpen_ball⟩, mem_ball_self h0,
    (ball_subset_ball h1.le).trans hb⟩

/-- The trace on `S ⊆ ℝ` of an interval whose end points are not in `S` is clopen. If such
points are dense, the clopen sets are a base of `S`. -/
theorem base_of_dense_compl {S : Set ℝ} (hS : Dense Sᶜ) : ClopenBase S := by
  intro x U hU hx
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hO x hx
  obtain ⟨a, ha, ha1, ha2⟩ := hS.exists_between (show (x : ℝ) - ε < x by linarith)
  obtain ⟨b, hb', hb1, hb2⟩ := hS.exists_between (show (x : ℝ) < x + ε by linarith)
  have hs : (Subtype.val ⁻¹' Ioo a b : Set S) = Subtype.val ⁻¹' Icc a b := by
    ext y
    refine ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h => ⟨lt_of_le_of_ne h.1 ?_, lt_of_le_of_ne h.2 ?_⟩⟩
    · rintro rfl; exact ha y.2
    · intro he; exact hb' (he ▸ y.2)
  refine ⟨_, ⟨hs ▸ isClosed_Icc.preimage continuous_subtypeVal,
    isOpen_Ioo.preimage continuous_subtypeVal⟩, ⟨ha2, hb1⟩, fun y hy => hb ?_⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- Step 4, irrational numbers: intervals with rational end points. -/
theorem irrational_base : ClopenBase {x : ℝ | Irrational x} :=
  base_of_dense_compl (by
    have : {x : ℝ | Irrational x}ᶜ = range ((↑) : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [this]; exact Rat.denseRange_cast)

/-- Step 4, sequences of zeros and ones: the sequences with given first `N` terms. -/
theorem cantor_base : ClopenBase (ℕ → Bool) := by
  intro x U hU hx
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.1 hU x hx
  obtain ⟨N, hN⟩ := I.exists_nat_subset_range
  refine ⟨⋂ i ∈ Finset.range N, {y | y i = x i}, ?_, by simp, fun y hy => hs fun i hi => ?_⟩
  · exact (Finset.range N).finite_toSet.isClopen_biInter fun i _ =>
      (isClopen_discrete {x i}).preimage (continuous_apply i)
  · have h1 : y i = x i := mem_iInter₂.1 hy i (hN hi)
    rw [h1]; exact (hu i hi).2

/-- Step 4, connected spaces: a clopen set does not separate two points. -/
theorem not_covLE_of_connected (X : Type*) [TopologicalSpace X] [T1Space X] [PreconnectedSpace X]
    [Nontrivial X] : ¬ CovLE X 1 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨C, hC, hx, hy⟩ := separated_of_covLE h {x} {y} isClosed_singleton isClosed_singleton
    (disjoint_singleton.2 hxy)
  rcases isClopen_iff.1 hC with rfl | rfl
  · exact hx rfl
  · simp at hy

/-- `top.dimension.zero.proof`. The condition `dim ≤ 0` is `CovLE _ 1`. For a separable metric
space it is equivalent to the separation of disjoint closed sets by clopen sets, and to the
condition that the clopen sets are a base. Then the examples: countable metric spaces, the
irrational numbers and the sequences of zeros and ones have dimension at most `0`, and a
connected metric space with more than one point has not. -/
theorem zero :
    (∀ (X : Type*) [MetricSpace X] [SeparableSpace X],
      [CovLE X 1, ClopenSeparated X, ClopenBase X].TFAE) ∧
    (∀ (X : Type*) [MetricSpace X] [Countable X], CovLE X 1) ∧
    CovLE {x : ℝ | Irrational x} 1 ∧
    CovLE (ℕ → Bool) 1 ∧
    (∀ (X : Type*) [MetricSpace X] [ConnectedSpace X] [Nontrivial X], ¬ CovLE X 1) := by
  refine ⟨fun X _ _ => ?_, fun X _ _ => ?_, covLE_of_base irrational_base,
    covLE_of_base cantor_base, fun X _ _ _ => not_covLE_of_connected X⟩
  · have := UniformSpace.secondCountable_of_separable X
    tfae_have 1 → 2 := separated_of_covLE
    tfae_have 2 → 3 := base_of_separated
    tfae_have 3 → 1 := covLE_of_base
    tfae_finish
  · have := UniformSpace.secondCountable_of_separable X
    exact covLE_of_base (countable_base X)

end Arche.Lessons.CoveringDimension.Zero
