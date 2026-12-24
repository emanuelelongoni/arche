import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.PiNat
import Arche.Lessons.Recognition.Partition

/-!
# One space that contains all others

The three steps of `top.characterisations.universal.proof`.
-/

open Set Filter Topology TopologicalSpace

namespace Arche.Lessons.Recognition.Universal

universe u

/-- The Hilbert cube. -/
abbrev Q : Type := ℕ → Icc (0 : ℝ) 1

/-! ### Step 1 -/

section Distances

variable {X : Type*} [MetricSpace X]

/-- The point with the coordinates `min (1, d(x, xᵢ))`. -/
noncomputable def f (p : ℕ → X) (x : X) : Q := fun i =>
  ⟨min 1 (dist x (p i)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩

theorem continuous_f (p : ℕ → X) : Continuous (f p) :=
  continuous_pi fun _ => (continuous_const.min (continuous_id.dist continuous_const)).subtype_mk _

/-- If `f(yₙ) → f(y)`, then `yₙ → y`. -/
theorem tendsto_of_f {p : ℕ → X} (hp : DenseRange p) {y : ℕ → X} {z : X}
    (h : Tendsto (fun n => f p (y n)) atTop (𝓝 (f p z))) : Tendsto y atTop (𝓝 z) := by
  have small : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, dist (y n) z < 2 * ε := by
    intro ε hε h1
    obtain ⟨i, hi⟩ := hp.exists_dist_lt z hε
    have hc : Tendsto (fun n => min 1 (dist (y n) (p i))) atTop (𝓝 (min 1 (dist z (p i)))) :=
      (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp h i)
    filter_upwards [hc.eventually_lt_const ((min_le_right _ _).trans_lt hi)] with n hn
    have hn' : dist (y n) (p i) < ε := (min_lt_iff.mp hn).resolve_left (not_lt.mpr h1.le)
    linarith [dist_triangle_right (y n) z (p i)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hm : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
  filter_upwards [small _ hm ((min_le_right _ _).trans_lt one_half_lt_one)] with n hn
  linarith [min_le_left (ε / 2) (1 / 2)]

theorem injective_f {p : ℕ → X} (hp : DenseRange p) : Function.Injective (f p) := by
  intro y z hyz
  -- a constant sequence
  have h : Tendsto (fun _ : ℕ => f p y) atTop (𝓝 (f p z)) := hyz ▸ tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (tendsto_of_f hp h)

end Distances

theorem embeds (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] :
    ∃ S : Set Q, Nonempty (X ≃ₜ S) := by
  let := metrizableSpaceMetric X
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, ⟨Homeomorph.empty⟩⟩
  have hp := denseRange_denseSeq X
  let e : X ≃ range (f (denseSeq X)) := Equiv.ofInjective _ (injective_f hp)
  refine ⟨range (f (denseSeq X)), ⟨⟨e, (continuous_f _).subtype_mk _, ?_⟩⟩⟩
  -- the inverse map is continuous
  refine continuous_iff_seqContinuous.mpr fun u z hu => tendsto_of_f hp ?_
  have h : ∀ w, f (denseSeq X) (e.symm w) = w := fun w =>
    congrArg Subtype.val (e.apply_symm_apply w)
  have h' := (continuous_subtypeVal.tendsto z).comp hu
  exact (h'.congr fun n => (h (u n)).symm).trans (h z ▸ le_rfl)

/-! ### Step 2 -/

/-- The first coordinates are restricted to open intervals with rational ends; an interval such as
`(-1, 2)` is no restriction. -/
def box (L : List (ℚ × ℚ)) : Set Q :=
  {x | ∀ i, ∀ h : i < L.length, ((L[i].1 : ℚ) : ℝ) < x i ∧ (x i : ℝ) < (L[i].2 : ℚ)}

theorem isOpen_box (L : List (ℚ × ℚ)) : IsOpen (box L) := by
  have : box L = ⋂ i : Fin L.length,
      {x : Q | ((L[i].1 : ℚ) : ℝ) < x i ∧ (x i : ℝ) < (L[i].2 : ℚ)} := by
    ext x
    simp only [box, mem_ofPred, mem_iInter]
    exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_subtypeVal.comp (continuous_apply i.1))

theorem box_inside {O : Set Q} (hO : IsOpen O) {x : Q} (hx : x ∈ O) :
    ∃ L, x ∈ box L ∧ box L ⊆ O := by
  classical
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hO x hx
  have hq : ∀ i, ∃ q : ℚ × ℚ, ((q.1 : ℝ) < x i ∧ (x i : ℝ) < q.2) ∧
      (i ∈ I → ∀ t : Icc (0 : ℝ) 1, (q.1 : ℝ) < t → (t : ℝ) < q.2 → t ∈ u i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hu i hi).1 (x i) (hu i hi).2
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self (x i : ℝ) hε)
      obtain ⟨r, h3, h4⟩ := exists_rat_btwn (lt_add_of_pos_right (x i : ℝ) hε)
      refine ⟨(q, r), ⟨h2, h3⟩, fun _ t ht1 ht2 => hball (Metric.mem_ball.mpr ?_)⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> simp only at ht1 ht2 <;> linarith
    · refine ⟨(-1, 2), ⟨?_, ?_⟩, fun h => absurd h hi⟩ <;> push_cast
      · linarith [(x i).2.1]
      · linarith [(x i).2.2]
  choose q hxq hqu using hq
  obtain ⟨n, hn⟩ := I.bddAbove
  refine ⟨(List.range (n + 1)).map q, fun i hi => ?_, fun y hy => hsub fun i hi => ?_⟩
  · simpa using hxq i
  · have hlt : i < n + 1 := Nat.lt_succ_of_le (hn hi)
    have := hy i (by simpa using hlt)
    simp only [List.getElem_map, List.getElem_range] at this
    exact hqu i hi (y i) this.1 this.2

theorem isBasis_boxes : IsTopologicalBasis (range box) :=
  isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨L, rfl⟩; exact isOpen_box L)
    fun _ _ hx hO => let ⟨L, h1, h2⟩ := box_inside hO hx; ⟨_, ⟨L, rfl⟩, h1, h2⟩

/-- The intersections of the boxes with `S` are a countable base of `S`. -/
theorem subspace (S : Set Q) : SeparableSpace S ∧ MetrizableSpace S := by
  have hb : IsTopologicalBasis (preimage (Subtype.val : S → Q) '' range box) :=
    IsInducing.subtypeVal.isTopologicalBasis isBasis_boxes
  have := hb.secondCountableTopology ((countable_range box).image _)
  exact ⟨inferInstance, inferInstance⟩

theorem separable_metrizable_iff (X : Type*) [TopologicalSpace X] :
    (SeparableSpace X ∧ MetrizableSpace X) ↔ ∃ S : Set Q, Nonempty (X ≃ₜ S) := by
  constructor
  · rintro ⟨_, _⟩
    exact embeds X
  · rintro ⟨S, ⟨e⟩⟩
    obtain ⟨_, _⟩ := subspace S
    exact ⟨e.symm.surjective.denseRange.separableSpace e.symm.continuous,
      e.isEmbedding.metrizableSpace⟩

/-! ### Step 3 -/

theorem compact_metrizable_iff (X : Type*) [TopologicalSpace X] :
    (CompactSpace X ∧ MetrizableSpace X) ↔ ∃ S : Set Q, IsClosed S ∧ Nonempty (X ≃ₜ S) := by
  constructor
  · rintro ⟨_, _⟩
    have : SeparableSpace X := by
      let := metrizableSpaceMetric X
      exact Partition.compact_separable X
    obtain ⟨S, ⟨e⟩⟩ := embeds X
    have : CompactSpace S := e.compactSpace
    exact ⟨S, (isCompact_iff_compactSpace.mpr this).isClosed, ⟨e⟩⟩
  · rintro ⟨S, hS, ⟨e⟩⟩
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
    obtain ⟨_, _⟩ := subspace S
    exact ⟨e.symm.compactSpace, e.isEmbedding.metrizableSpace⟩

/-- top.characterisations.universal.proof -/
theorem universal :
    (CompactSpace Q ∧ MetrizableSpace Q) ∧
    (∀ (X : Type u) [TopologicalSpace X],
      (SeparableSpace X ∧ MetrizableSpace X) ↔ ∃ S : Set Q, Nonempty (X ≃ₜ S)) ∧
    ∀ (X : Type u) [TopologicalSpace X],
      (CompactSpace X ∧ MetrizableSpace X) ↔ ∃ S : Set Q, IsClosed S ∧ Nonempty (X ≃ₜ S) :=
  ⟨⟨inferInstance, inferInstance⟩, fun X => separable_metrizable_iff X,
    fun X => compact_metrizable_iff X⟩

end Arche.Lessons.Recognition.Universal
