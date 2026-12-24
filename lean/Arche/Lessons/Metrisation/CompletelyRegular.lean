import Arche.Lessons.Separation
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Completely regular spaces: normal spaces, subspaces, products, and the cube of all functions.
The definition is our own, and Mathlib's class of completely regular spaces is not used. -/
namespace Arche.Lessons.Metrisation.CompletelyRegular
open Set Topology
universe u v w

/-- Points are closed, and a continuous function to `[0,1]` separates a point from a closed set:
it is `1` at the point and `0` on the set. -/
structure CR (X : Type u) [TopologicalSpace X] : Prop where
  point : ∀ x : X, IsClosed ({x} : Set X)
  func : ∀ A : Set X, IsClosed A → ∀ x ∉ A,
    ∃ f : C(X, unitInterval), f x = 1 ∧ ∀ y ∈ A, f y = 0

/-- Step 1, normal spaces. Urysohn's lemma for `A` and `{x}`. -/
theorem ofNormal {X : Type u} [TopologicalSpace X] [NormalSpace X]
    (pt : ∀ x : X, IsClosed ({x} : Set X)) : CR X := by
  refine ⟨pt, fun A hA x hx => ?_⟩
  obtain ⟨f, f0, f1, fI⟩ := exists_continuous_zero_one_of_isClosed hA (pt x)
    (disjoint_singleton_right.mpr hx)
  exact ⟨⟨fun y => ⟨f y, fI y⟩, f.continuous.subtype_mk _⟩, Subtype.ext (f1 rfl),
    fun y hy => Subtype.ext (f0 hy)⟩

/-- Step 1, compact Hausdorff spaces are normal: finitely many neighbourhoods `U x` cover `A`,
and the intersection of the corresponding `V x` contains `B`. -/
theorem compactNormal (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    NormalSpace X := by
  refine ⟨fun A B hA hB d => ?_⟩
  have sep (x : A) := Arche.Separation.pointCompact (x := x.1) hB.isCompact
    (disjoint_left.mp d x.2)
  choose U V hU hV xU BV dis using sep
  obtain ⟨t, ht⟩ := hA.isCompact.elim_finite_subcover U hU
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, xU _⟩
  refine ⟨⋃ x ∈ t, U x, ⋂ x ∈ t, V x, isOpen_biUnion fun x _ => hU x,
    isOpen_biInter_finset fun x _ => hV x, ht, subset_iInter₂ fun x _ => BV x, ?_⟩
  refine disjoint_left.mpr fun y h1 h2 => ?_
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp h1
  exact disjoint_left.mp (dis x) hy (mem_iInter₂.mp h2 x hx)

theorem ofCompact (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] : CR X :=
  have := compactNormal X
  ofNormal fun _ => isClosed_singleton

/-- Step 1, metric spaces: the quotient of distances for nonempty `A`, and the constant `1`. -/
theorem ofMetric (X : Type u) [MetricSpace X] : CR X := by
  refine ⟨fun _ => isClosed_singleton, fun A hA x hx => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ne
  · exact ⟨ContinuousMap.const _ 1, rfl, fun _ h => h.elim⟩
  have pos (y : X) : 0 < Metric.infDist y A + dist y x := by
    rcases eq_or_ne y x with rfl | h
    · rw [dist_self, add_zero]
      exact (hA.notMem_iff_infDist_pos ne).mp hx
    · exact add_pos_of_nonneg_of_pos Metric.infDist_nonneg (dist_pos.mpr h)
  refine ⟨⟨fun y => ⟨Metric.infDist y A / (Metric.infDist y A + dist y x),
    div_nonneg Metric.infDist_nonneg (pos y).le,
    (div_le_one (pos y)).mpr (le_add_of_nonneg_right dist_nonneg)⟩, ?_⟩, ?_, fun y hy => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact (Metric.continuous_infDist_pt A).div
      ((Metric.continuous_infDist_pt A).add (continuous_id.dist continuous_const))
      fun y => (pos y).ne'
  · apply Subtype.ext
    have := pos x
    rw [dist_self, add_zero] at this
    simp [this.ne']
  · apply Subtype.ext
    simp [Metric.infDist_zero_of_mem hy]

/-- Step 2, subspaces, for every embedding `j`. A closed set of `Y` is the trace of a closed set
of `X`, and a function for the larger set is restricted. -/
theorem ofEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (h : CR X) {j : Y → X} (hj : IsEmbedding j) : CR Y := by
  constructor
  · intro y
    have : ({y} : Set Y) = j ⁻¹' {j y} := by
      ext z; simp [hj.injective.eq_iff]
    rw [this]
    exact (h.point _).preimage hj.continuous
  · intro A hA y hy
    obtain ⟨A', hA', rfl⟩ := hj.isInducing.isClosed_iff.mp hA
    obtain ⟨f, f1, f0⟩ := h.func A' hA' (j y) hy
    exact ⟨f.comp ⟨j, hj.continuous⟩, f1, fun z hz => f0 _ hz⟩

/-- Step 2, products. The minimum of finitely many functions of one coordinate; the minimum of
no functions is the constant `1`. -/
theorem ofProduct {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, CR (X i)) : CR (∀ i, X i) := by
  classical
  constructor
  · intro x
    have : ({x} : Set (∀ i, X i)) = ⋂ i, (fun y => y i) ⁻¹' {x i} := by
      ext y; simp [funext_iff]
    rw [this]
    exact isClosed_iInter fun i => ((h i).point _).preimage (continuous_apply i)
  · intro A hA x hx
    obtain ⟨s, U, hU, sub⟩ := isOpen_pi_iff.mp hA.isOpen_compl x hx
    have each (i : I) : ∃ f : C(X i, unitInterval), i ∈ s → f (x i) = 1 ∧ ∀ z ∉ U i, f z = 0 := by
      by_cases hi : i ∈ s
      · obtain ⟨f, f1, f0⟩ := (h i).func (U i)ᶜ (hU i hi).1.isClosed_compl (x i)
          (fun k => k (hU i hi).2)
        exact ⟨f, fun _ => ⟨f1, f0⟩⟩
      · exact ⟨ContinuousMap.const _ 1, fun k => (hi k).elim⟩
    choose f hf using each
    refine ⟨⟨fun y => s.inf fun i => f i (y i), ?_⟩, ?_, fun y hy => ?_⟩
    · exact Continuous.finset_inf_apply fun i _ => (f i).continuous.comp (continuous_apply i)
    · refine top_le_iff.mp (Finset.le_inf fun i hi => ?_)
      exact ((hf i hi).1).ge
    · have : ∃ i ∈ s, y i ∉ U i := by
        by_contra! k
        exact sub (show y ∈ (s : Set I).pi U from k) hy
      obtain ⟨i, hi, out⟩ := this
      refine le_antisymm ?_ unitInterval.nonneg'
      exact (Finset.inf_le hi).trans ((hf i hi).2 _ out).le

/-- The map `e` into the cube whose coordinates are all continuous functions to `[0,1]`. -/
def e (X : Type u) [TopologicalSpace X] (x : X) : C(X, unitInterval) → unitInterval := fun f => f x

theorem e_continuous (X : Type u) [TopologicalSpace X] : Continuous (e X) :=
  continuous_pi fun f => f.continuous

/-- Step 3. The map `e` is an embedding. -/
theorem e_embedding {X : Type u} [TopologicalSpace X] (h : CR X) : IsEmbedding (e X) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, fun x x' eq => ?_⟩
  · refine le_antisymm ((e_continuous X).tendsto x).le_comap fun N hN => ?_
    obtain ⟨U, UN, hU, xU⟩ := mem_nhds_iff.mp hN
    obtain ⟨f, f1, f0⟩ := h.func Uᶜ hU.isClosed_compl x (fun k => k xU)
    let W : Set (C(X, unitInterval) → unitInterval) := {t | 0 < t f}
    have hW : IsOpen W := isOpen_lt continuous_const (continuous_apply f)
    have xW : e X x ∈ W := by
      change (0 : unitInterval) < f x
      rw [f1]; exact zero_lt_one
    refine ⟨W, hW.mem_nhds xW, fun y hy => UN ?_⟩
    by_contra out
    have : (0 : unitInterval) < f y := hy
    rw [f0 y out] at this
    exact lt_irrefl _ this
  · by_contra ne
    obtain ⟨f, f1, f0⟩ := h.func {x'} (h.point x') x ne
    have : f x = f x' := congrFun eq f
    rw [f1, f0 x' rfl] at this
    exact one_ne_zero this

/-- Step 4. The three conditions of (c). -/
theorem equivalence (X : Type u) [TopologicalSpace X] :
    [CR X,
      ∃ (I : Type u) (j : X → I → unitInterval), IsEmbedding j,
      ∃ (K : Type u) (_ : TopologicalSpace K) (j : X → K),
        CompactSpace K ∧ T2Space K ∧ IsEmbedding j].TFAE := by
  tfae_have 1 → 2 := fun h => ⟨_, e X, e_embedding h⟩
  tfae_have 2 → 3 := fun ⟨I, j, hj⟩ => ⟨I → unitInterval, _, j, inferInstance, inferInstance, hj⟩
  tfae_have 3 → 1 := by
    rintro ⟨K, _, j, _, _, hj⟩
    exact ofEmbedding (ofCompact K) hj
  tfae_finish

/-- `top.metrisation.completely-regular.proof`. Part (a) for the three kinds of spaces, part (b),
and part (c) with the map `e`. An embedding in a compact Hausdorff space of any universe is
enough. -/
theorem completelyRegular :
    ((∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
        (∀ x : X, IsClosed ({x} : Set X)) → CR X) ∧
      (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X], CR X) ∧
      ∀ (X : Type u) [MetricSpace X], CR X) ∧
    ((∀ (X : Type u) [TopologicalSpace X], CR X → ∀ Y : Set X, CR Y) ∧
      ∀ (I : Type v) (X : I → Type u) [∀ i, TopologicalSpace (X i)],
        (∀ i, CR (X i)) → CR (∀ i, X i)) ∧
    ∀ (X : Type u) [TopologicalSpace X],
      [CR X,
        ∃ (I : Type u) (j : X → I → unitInterval), IsEmbedding j,
        ∃ (K : Type u) (_ : TopologicalSpace K) (j : X → K),
          CompactSpace K ∧ T2Space K ∧ IsEmbedding j].TFAE ∧
      (CR X → IsEmbedding (e X)) ∧
      ∀ (K : Type w) [TopologicalSpace K] [CompactSpace K] [T2Space K] (j : X → K),
        IsEmbedding j → CR X :=
  ⟨⟨fun _ => ofNormal, ofCompact, ofMetric⟩,
    ⟨fun _ _ h _ => ofEmbedding h IsEmbedding.subtypeVal, fun _ _ _ => ofProduct⟩,
    fun X _ => ⟨equivalence X, e_embedding, fun K _ _ _ _ hj => ofEmbedding (ofCompact K) hj⟩⟩

end Arche.Lessons.Metrisation.CompletelyRegular
