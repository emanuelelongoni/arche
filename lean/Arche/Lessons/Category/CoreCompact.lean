import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.Rat

/-!
Certificates for cat.exponentials.core-compact and cat.exponentials.rationals (issue 506). That
core-compact spaces are the exponentiable ones is quoted in the text and is not stated here.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CoreCompact

universe u

/-- cat.exponentials.core-compact. The relation `U ≪ V`, for any two sets. -/
def WayBelow {X : Type u} [TopologicalSpace X] (U V : Set X) : Prop :=
  ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s) → V ⊆ ⋃₀ S → ∃ F ⊆ S, F.Finite ∧ U ⊆ ⋃₀ F

/-- cat.exponentials.core-compact. -/
def IsCoreCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V : Set X, IsOpen V → ∀ x ∈ V, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ WayBelow U V

/-- cat.exponentials.core-compact, the first example. A compact set in between. -/
theorem between {X : Type u} [TopologicalSpace X] {U Q V : Set X} (hQ : IsCompact Q) (h : U ⊆ Q)
    (k : Q ⊆ V) : WayBelow U V := by
  intro S opens cover
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun s : S => s.1) (fun s => opens s.1 s.2) fun x hx => by
    obtain ⟨s, hs, hxs⟩ := cover (k hx)
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩
  refine ⟨Subtype.val '' (t : Set S), ?_, t.finite_toSet.image _, fun x hx => ?_⟩
  · rintro _ ⟨s, _, rfl⟩
    exact s.2
  · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (ht (h hx))
    obtain ⟨hst, hxs⟩ := Set.mem_iUnion.mp hs
    exact ⟨s.1, ⟨s, hst, rfl⟩, hxs⟩

/-- cat.exponentials.core-compact, the remark and the examples. -/
theorem definition :
    (∀ {X : Type u} [TopologicalSpace X] (U V : Set X), IsOpen V → WayBelow U V → U ⊆ V) ∧
    (∀ {X : Type u} [TopologicalSpace X] (U Q V : Set X), IsCompact Q → U ⊆ Q → Q ⊆ V → WayBelow U V) ∧
    (∀ (X : Type u) [TopologicalSpace X], (∀ V : Set X, IsOpen V → ∀ x ∈ V, ∃ Q ⊆ V, IsCompact Q ∧
      ∃ U ⊆ Q, IsOpen U ∧ x ∈ U) → IsCoreCompact X) ∧
    (∀ (X : Type u) [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X], IsCoreCompact X) ∧
    IsCoreCompact ℝ ∧ ∀ (X : Type u) [TopologicalSpace X] [DiscreteTopology X], IsCoreCompact X := by
  have inside (X : Type u) [TopologicalSpace X] (h : ∀ V : Set X, IsOpen V → ∀ x ∈ V, ∃ Q ⊆ V,
      IsCompact Q ∧ ∃ U ⊆ Q, IsOpen U ∧ x ∈ U) : IsCoreCompact X := fun V hV x hx => by
    obtain ⟨Q, hQV, hQ, U, hUQ, hU, hxU⟩ := h V hV x hx
    exact ⟨U, hU, hxU, between hQ hUQ hQV⟩
  refine ⟨fun U V hV h => ?_, fun _ _ _ => between, inside, fun X _ _ _ => inside X fun V hV x hx => ?_, ?_,
    fun X _ _ => inside X fun V _ x hx => ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton,
      {x}, subset_rfl, isOpen_discrete _, rfl⟩⟩
  · obtain ⟨F, hF, _, cover⟩ := h {V} (fun s hs => hs ▸ hV) fun x hx => ⟨V, rfl, hx⟩
    intro x hx
    obtain ⟨s, hs, hxs⟩ := cover hx
    exact (hF hs : s = V) ▸ hxs
  · obtain ⟨Q, hQ, hxQ, hQV⟩ := exists_compact_subset hV hx
    exact ⟨Q, hQV, hQ, interior Q, interior_subset, isOpen_interior, hxQ⟩
  · intro V hV x hx
    obtain ⟨Q, hQ, hxQ, hQV⟩ := exists_compact_subset hV hx
    exact ⟨interior Q, isOpen_interior, hxQ, between hQ interior_subset hQV⟩

/-- cat.exponentials.rationals.proof, step 2. The rational numbers with distance from `r` more than
`1 / n`. -/
def away (r : ℝ) (n : ℕ) : Set ℚ := {x | 1 / (n : ℝ) < |(x : ℝ) - r|}

/-- cat.exponentials.rationals.proof, step 2. Here the hole is used. -/
theorem cover {r : ℝ} (hole : Irrational r) :
    (∀ n, IsOpen (away r n)) ∧ (∀ x : ℚ, ∃ n, 1 ≤ n ∧ x ∈ away r n) ∧
    ∀ m n, 1 ≤ m → m ≤ n → away r m ⊆ away r n := by
  refine ⟨fun n => ?_, fun x => ?_, fun m n hm h x hx => ?_⟩
  · exact isOpen_lt continuous_const ((Rat.continuous_coe_real.sub continuous_const).abs)
  · have positive : 0 < |(x : ℝ) - r| := abs_pos.mpr fun h => hole ⟨x, sub_eq_zero.mp h⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt positive
    exact ⟨n + 1, by omega, by simpa [away] using hn⟩
  · have smaller : 1 / (n : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast h)
    exact lt_of_le_of_lt smaller hx

/-- cat.exponentials.rationals.proof, steps 1–3. -/
theorem notBelow {U : Set ℚ} (hU : IsOpen U) (nonempty : U.Nonempty) : ¬ WayBelow U Set.univ := by
  intro below
  -- Step 1.
  obtain ⟨q, hq⟩ := nonempty
  obtain ⟨O, hO, rfl⟩ := Rat.isEmbedding_coe_real.isOpen_iff.mp hU
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp hO (q : ℝ) hq
  obtain ⟨r, hole, hqr, hrb⟩ := exists_irrational_btwn (show (q : ℝ) < q + ε by linarith)
  have inside (x : ℚ) (h₁ : (q : ℝ) < x) (h₂ : (x : ℝ) < q + ε) : (x : ℝ) ∈ O :=
    ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  -- Step 2.
  obtain ⟨opens, all, grow⟩ := cover hole
  obtain ⟨F, hF, finite, covers⟩ := below {s | ∃ n, 1 ≤ n ∧ s = away r n}
    (by rintro _ ⟨n, _, rfl⟩; exact opens n)
    fun x _ => by obtain ⟨n, hn, hx⟩ := all x; exact ⟨_, ⟨n, hn, rfl⟩, hx⟩
  -- Step 3. Finitely many are contained in one.
  obtain ⟨N, hN, one⟩ : ∃ N, 1 ≤ N ∧ ∀ s ∈ F, s ⊆ away r N := by
    clear covers
    induction F, finite using Set.Finite.induction_on with
    | empty => exact ⟨1, le_rfl, fun s hs => hs.elim⟩
    | @insert s F _ _ ih =>
      obtain ⟨N, hN, h⟩ := ih fun s hs => hF (Set.mem_insert_of_mem _ hs)
      obtain ⟨n, hn, rfl⟩ := hF (Set.mem_insert _ _)
      refine ⟨max n N, hn.trans (le_max_left _ _), fun t ht => ?_⟩
      rcases ht with rfl | ht
      · exact grow _ _ hn (le_max_left _ _)
      · exact (h t ht).trans (grow _ _ hN (le_max_right _ _))
  have step : 0 < 1 / (N : ℝ) := one_div_pos.mpr (by exact_mod_cast hN)
  obtain ⟨x, hrx, hx⟩ := exists_rat_btwn (show r < min ((q : ℝ) + ε) (r + 1 / N) from
    lt_min hrb (by linarith))
  obtain ⟨hxb, hxN⟩ := lt_min_iff.mp hx
  obtain ⟨s, hs, hxs⟩ := covers (inside x (hqr.trans hrx) hxb)
  have far : 1 / (N : ℝ) < |(x : ℝ) - r| := one s hs hxs
  rw [abs_of_pos (sub_pos.mpr hrx)] at far
  linarith

/-- cat.exponentials.rationals.proof, steps 1–4. The first part says that `ℚ` has the topology of a
subspace of the real line. -/
theorem rationals : Topology.IsEmbedding ((↑) : ℚ → ℝ) ∧
    (∀ U : Set ℚ, IsOpen U → WayBelow U Set.univ → U = ∅) ∧ ¬ IsCoreCompact ℚ := by
  have none (U : Set ℚ) (hU : IsOpen U) (below : WayBelow U Set.univ) : U = ∅ := by
    by_contra h
    exact notBelow hU (Set.ne_empty_iff_nonempty.mp h) below
  refine ⟨Rat.isEmbedding_coe_real, none, fun core => ?_⟩
  obtain ⟨U, hU, h0, below⟩ := core Set.univ isOpen_univ 0 trivial
  rw [none U hU below] at h0
  exact h0

end Arche.Lessons.Category.CoreCompact
