import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-! Between one new point and all ultrafilters (`top.finite.least-most`).
`D` is an infinite discrete space and `i : D → Y` embeds it as a dense subspace of a compact
Hausdorff space `Y`. The space of ultrafilters is Mathlib's `Ultrafilter D`, whose topology has the
sets `{U | A ∈ U}` as a basis, and `x : D` is the ultrafilter `pure x`. The space with one new point
is Mathlib's `OnePoint D`; `isOpen_onePoint` describes its open sets as the proof does. -/

namespace Arche.Lessons.Next.N4Finite.Between

open Set Topology Filter Function OnePoint

universe u v
variable {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
variable {Y : Type v} [TopologicalSpace Y] {i : D → Y}

omit [TopologicalSpace D] [DiscreteTopology D] in
/-- Step 1, surjectivity. A continuous map from the space of ultrafilters that fixes the points of
`D` has a compact, hence closed image that contains the dense set `D`. -/
theorem step1_surjective [T2Space Y] (hd : DenseRange i) {g : Ultrafilter D → Y}
    (hg : Continuous g) (fix : ∀ x, g (pure x) = i x) : Surjective g := by
  have closed : IsClosed (range g) := (isCompact_range hg).isClosed
  have sub : range i ⊆ range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨pure x, fix x⟩
  intro y
  exact closed.closure_subset_iff.mpr sub (hd y)

omit [TopologicalSpace D] [DiscreteTopology D] in
/-- Step 1. The inclusion extends to a continuous map from the space of ultrafilters, by
`top.metrisation.ultrafilters` (c), and this map is surjective. -/
theorem step1 [CompactSpace Y] [T2Space Y] (hd : DenseRange i) :
    ∃ g : C(Ultrafilter D, Y), (∀ x, g (pure x) = i x) ∧ Surjective g := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  exact ⟨⟨Ultrafilter.extend i, continuous_ultrafilter_extend i⟩, ultrafilter_extend_pure i,
    step1_surjective hd (continuous_ultrafilter_extend i) (ultrafilter_extend_pure i)⟩

/-- Step 2. Each point of `D` is open in `Y`. -/
theorem step2 [T2Space Y] (hi : IsEmbedding i) (hd : DenseRange i) (x : D) :
    IsOpen ({i x} : Set Y) := by
  -- an open set `W` with `W ∩ D = {x}`
  obtain ⟨W, oW, hW⟩ := hi.isOpen_iff.mp (isOpen_discrete ({x} : Set D))
  have xW : i x ∈ W := by
    have : x ∈ i ⁻¹' W := hW ▸ mem_singleton x
    exact this
  -- `W \ {x}` is open and contains no point of `D`, so it is empty
  have o : IsOpen (W \ {i x}) := oW.sdiff isClosed_singleton
  have empty : W \ {i x} = ∅ := by
    by_contra ne
    obtain ⟨_, ⟨hz, ne'⟩, ⟨z, rfl⟩⟩ := hd.inter_open_nonempty _ o (ne_empty_iff_nonempty.mp ne)
    have : z ∈ ({x} : Set D) := hW ▸ hz
    exact ne' (congrArg i this)
  have : W = {i x} := (sdiff_eq_empty.mp empty).antisymm (singleton_subset_iff.mpr xW)
  exact this ▸ oW

theorem step2_image [T2Space Y] (hi : IsEmbedding i) (hd : DenseRange i) (S : Set D) :
    IsOpen (i '' S) := by
  rw [← biUnion_of_singleton S, image_iUnion₂]
  exact isOpen_biUnion fun x _ => by simpa using step2 hi hd x

/-- The open sets of `D ∪ {∞}`: the subsets of `D`, and the complements of the finite subsets
of `D`, because the compact subsets of a discrete space are the finite ones. -/
theorem isOpen_onePoint (O : Set (OnePoint D)) :
    IsOpen O ↔ (∃ S : Set D, O = (↑) '' S) ∨ ∃ F : Set D, F.Finite ∧ O = ((↑) '' F)ᶜ := by
  constructor
  · intro hO
    by_cases h : ∞ ∈ O
    · refine .inr ⟨((↑) ⁻¹' O)ᶜ, isCompact_iff_finite.mp ((isOpen_iff_of_mem h).mp hO).2, ?_⟩
      ext y
      induction y using OnePoint.rec <;> simp [h]
    · refine .inl ⟨(↑) ⁻¹' O, ?_⟩
      ext y
      induction y using OnePoint.rec <;> simp [h]
  · rintro (⟨S, rfl⟩ | ⟨F, hF, rfl⟩)
    · exact isOpen_image_coe.mpr (isOpen_discrete S)
    · exact isOpen_compl_image_coe.mpr ⟨isClosed_discrete F, hF.isCompact⟩

open Classical in
/-- The map `q` of Step 3: it fixes the points of `D` and sends all other points to `∞`. -/
noncomputable def q (i : D → Y) (y : Y) : OnePoint D :=
  if h : ∃ x, i x = y then (h.choose : OnePoint D) else ∞

omit [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace Y] in
theorem q_fix (inj : Injective i) (x : D) : q i (i x) = x := by
  have h : ∃ x', i x' = i x := ⟨x, rfl⟩
  rw [q, dite_eq_left h, inj h.choose_spec]

omit [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace Y] in
theorem q_new {y : Y} (hy : y ∉ range i) : q i y = ∞ := dite_eq_right hy

omit [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace Y] in
/-- The preimage of a subset of `D` is the same set. -/
theorem q_preimage (inj : Injective i) (S : Set D) : q i ⁻¹' ((↑) '' S) = i '' S := by
  ext y
  by_cases hy : y ∈ range i
  · obtain ⟨x, rfl⟩ := hy
    simp [q_fix inj, inj.eq_iff]
  · have : y ∉ i '' S := fun h => hy (image_subset_range _ _ h)
    simp [q_new hy, this]

/-- Step 3, continuity of `q`. -/
theorem step3_continuous [T2Space Y] (hi : IsEmbedding i) (hd : DenseRange i) :
    Continuous (q i) := by
  refine continuous_def.mpr fun O hO => ?_
  rcases (isOpen_onePoint O).mp hO with ⟨S, rfl⟩ | ⟨F, hF, rfl⟩
  · rw [q_preimage hi.injective]
    exact step2_image hi hd S
  · rw [preimage_compl, q_preimage hi.injective]
    exact (hF.image i).isClosed.isOpen_compl

/-- Step 3. `Y` has a point outside `D`, for otherwise `D` would be compact, infinite and
discrete. -/
theorem step3_new [Infinite D] [CompactSpace Y] (hi : IsEmbedding i) :
    (range i)ᶜ.Nonempty := by
  by_contra none
  have all : range i = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp none)
  have : IsCompact (univ : Set D) := by
    rw [hi.isCompact_iff, image_univ, all]
    exact isCompact_univ
  exact infinite_univ (isCompact_iff_finite.mp this)

/-- Step 3. The map `q` is surjective: `∞` is the value at a point outside `D`. -/
theorem step3_surjective [Infinite D] [CompactSpace Y] (hi : IsEmbedding i) :
    Surjective (q i) := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨y, hy⟩ := step3_new hi
    exact ⟨y, q_new hy⟩
  | coe x => exact ⟨i x, q_fix hi.injective x⟩

omit [TopologicalSpace D] [DiscreteTopology D] in
/-- Step 4. Two continuous maps to a Hausdorff space that agree on a dense set are equal. -/
theorem step4 {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] [T2Space Z] {j : D → A}
    (hj : DenseRange j) {f g : C(A, Z)} (h : ∀ x, f (j x) = g (j x)) : f = g := by
  have closed : IsClosed {a | f a = g a} := isClosed_eq f.continuous g.continuous
  ext a
  exact closed.closure_subset_iff.mpr (by rintro _ ⟨x, rfl⟩; exact h x) (hj a)

/-- `top.finite.least-most.proof`. Exactly one continuous map from the space of ultrafilters to `Y`
and exactly one from `Y` to `D ∪ {∞}` fix the points of `D`, and both are surjective. The space `Y`
has a new point, and its new points inject into the ultrafilters that are not points of `D`. -/
theorem least_most [Infinite D] [CompactSpace Y] [T2Space Y] (hi : IsEmbedding i)
    (hd : DenseRange i) :
    (∃! g : C(Ultrafilter D, Y), ∀ x, g (pure x) = i x) ∧
    (∃! p : C(Y, OnePoint D), ∀ x, p (i x) = x) ∧
    (∀ g : C(Ultrafilter D, Y), (∀ x, g (pure x) = i x) → Surjective g) ∧
    (∀ p : C(Y, OnePoint D), (∀ x, p (i x) = x) → Surjective p) ∧
    (range i)ᶜ.Nonempty ∧
    Nonempty (↥(range i)ᶜ ↪ ↥(range (pure : D → Ultrafilter D))ᶜ) := by
  obtain ⟨g, gfix, gsurj⟩ := step1 hd
  let p : C(Y, OnePoint D) := ⟨q i, step3_continuous hi hd⟩
  have pfix : ∀ x, p (i x) = x := q_fix hi.injective
  have gonly (g' : C(Ultrafilter D, Y)) (h : ∀ x, g' (pure x) = i x) : g' = g :=
    step4 denseRange_pure fun x => (h x).trans (gfix x).symm
  have ponly (p' : C(Y, OnePoint D)) (h : ∀ x, p' (i x) = x) : p' = p :=
    step4 hd fun x => (h x).trans (pfix x).symm
  refine ⟨⟨g, gfix, gonly⟩, ⟨p, pfix, ponly⟩, fun g' h => gonly g' h ▸ gsurj,
    fun p' h => ponly p' h ▸ step3_surjective hi, step3_new hi, ?_⟩
  -- each new point of `Y` is the image of an ultrafilter outside `D`
  choose U hU using fun y : ↥(range i)ᶜ => gsurj y
  refine ⟨⟨fun y => ⟨U y, ?_⟩, fun y z h => ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact y.2 ⟨x, by rw [← gfix x, hx, hU]⟩
  · have : U y = U z := congrArg Subtype.val h
    exact Subtype.ext (by rw [← hU y, this, hU])

end Arche.Lessons.Next.N4Finite.Between
