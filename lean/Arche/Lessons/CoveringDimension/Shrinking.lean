import Arche.Lessons.CoveringDimension.Basic
import Arche.Lessons.CoveringDimension.Shared

/-!
# Making coverings smaller and larger

Certifies `top.dimension.shrinking.proof`: sets are described by inequalities between distances.
-/

noncomputable section
namespace Arche.Lessons.CoveringDimension.Shrinking
open Set Basic Shared

variable {X ι : Type*} [MetricSpace X]

/-- Step 1. With `f i x = d(x, X ∖ U i)` let `V i = {2 f i > max f}`. -/
theorem smaller [Finite ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ V : ι → Set X, IsShrinking U V ∧ ∀ i, closure (V i) ⊆ U i := by
  let f : ι → X → ℝ := fun i => dst (U i)ᶜ
  have fc : ∀ i, Continuous (f i) := fun i => dst_continuous _
  have fpos : ∀ i x, 0 < f i x ↔ x ∈ U i := fun i x => by
    rw [dst_pos, (hU i).isClosed_compl.closure_eq, notMem_compl_iff]
  -- `2 f i x > M x` for the maximum `M` of the `f j`
  let V : ι → Set X := fun i => {x | ∀ j, f j x < 2 * f i x}
  have clos : ∀ i, closure (V i) ⊆ U i := fun i => by
    have h1 : closure (V i) ⊆ {x | ∀ j, f j x ≤ 2 * f i x} := by
      refine closure_minimal (fun x hx j => (hx j).le) ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (fc j) (continuous_const.mul (fc i))
    intro x hx
    obtain ⟨j, hj⟩ := hc x
    have h2 := h1 hx j
    have h3 := (fpos j x).2 hj
    exact (fpos i x).1 (by linarith)
  refine ⟨V, ⟨fun i => ?_, fun x => ?_, fun i => subset_closure.trans (clos i)⟩, clos⟩
  · simp only [V, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (fc j) (continuous_const.mul (fc i))
  · obtain ⟨j, hj⟩ := hc x
    have : Nonempty ι := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => f i x
    have := (fpos j x).2 hj
    exact ⟨i, fun l => by have := hi l; have := hi j; linarith⟩

/-- Step 2. `s x` is the number at place `m + 1` among the distances from the `F i`. -/
theorem larger [Fintype ι] {m : ℕ} {F U : ι → Set X} (hF : ∀ i, IsClosed (F i))
    (hU : ∀ i, IsOpen (U i)) (hFU : ∀ i, F i ⊆ U i) (ho : OrdLE m F) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, F i ⊆ W i) ∧ (∀ i, W i ⊆ U i) ∧ OrdLE m W := by
  rcases le_or_gt (Fintype.card ι) m with hk | hk
  · exact ⟨U, hU, hFU, fun _ => subset_rfl, ordLE_of_card hk U⟩
  let P : Finset (Finset ι) := Finset.powersetCard (m + 1) Finset.univ
  have hP : P.Nonempty := Finset.powersetCard_nonempty.2 (by simpa using hk)
  have hJ : ∀ J : P, J.1.Nonempty := fun J => by
    rw [← Finset.card_pos, (Finset.mem_powersetCard.1 J.2).2]; omega
  have hPa : P.attach.Nonempty := by simpa using hP
  let s : X → ℝ := fun x => P.attach.inf' hPa fun J => J.1.sup' (hJ J) fun i => dst (F i) x
  have sc : Continuous s := Continuous.finset_inf'_apply _ fun J _ =>
    Continuous.finset_sup'_apply _ fun i _ => dst_continuous _
  -- at most `m` of the numbers are `0`
  have spos : ∀ x, 0 < s x := fun x => by
    rw [Finset.lt_inf'_iff]
    intro J _
    obtain ⟨i, hi, hx⟩ := ordLE_iff_finset.1 ho J.1 (Finset.mem_powersetCard.1 J.2).2 x
    rw [Finset.lt_sup'_iff]
    exact ⟨i, hi, dst_pos.2 (by rwa [(hF i).closure_eq])⟩
  refine ⟨fun i => {x | dst (F i) x < s x} ∩ U i,
    fun i => (isOpen_lt (dst_continuous _) sc).inter (hU i), fun i x hx => ⟨?_, hFU i hx⟩,
    fun i => inter_subset_right, ordLE_iff_finset.2 fun J hJm x => ?_⟩
  · change dst (F i) x < s x
    rw [dst_eq_zero.2 (subset_closure hx)]
    exact spos x
  · by_contra! hx
    have hJP : J ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJm⟩
    have h1 : s x ≤ J.sup' (hJ ⟨J, hJP⟩) fun i => dst (F i) x :=
      Finset.inf'_le (f := fun J : P => J.1.sup' (hJ J) fun i => dst (F i) x) (Finset.mem_attach P ⟨J, hJP⟩)
    have h2 : (J.sup' (hJ ⟨J, hJP⟩) fun i => dst (F i) x) < s x :=
      (Finset.sup'_lt_iff _).2 fun i hi => (hx i hi).1
    exact h1.not_gt h2

/-- Step 3. `W i` is a union of balls around the points of `V i`, with half the distance from
`Y ∖ V i` as radius. No finiteness of the list is needed. -/
theorem extend {m : ℕ} {Y : Set X} {V : ι → Set Y} (hV : ∀ i, IsOpen (V i)) (ho : OrdLE m V) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, Subtype.val ⁻¹' W i = V i) ∧ OrdLE m W := by
  let r : ι → Y → ℝ := fun i => dst (V i)ᶜ
  have rpos : ∀ i, ∀ y ∈ V i, 0 < r i y := fun i y hy => by
    rw [dst_pos, (hV i).isClosed_compl.closure_eq, notMem_compl_iff]; exact hy
  -- the fact used twice
  have fact : ∀ i (y z : Y), dist y z < r i y → z ∈ V i := fun i y z h => by
    by_contra hz
    exact (dst_le_dist (C := (V i)ᶜ) hz).not_gt h
  let W : ι → Set X := fun i => ⋃ y ∈ V i, Metric.ball (y : X) (r i y / 2)
  have hW : ∀ i x, x ∈ W i ↔ ∃ y ∈ V i, 2 * dist x y < r i y := fun i x => by
    simp only [W, mem_iUnion, Metric.mem_ball, exists_prop]
    exact exists_congr fun y => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  refine ⟨W, fun i => isOpen_biUnion fun y _ => Metric.isOpen_ball, fun i => ?_,
    ordLE_iff_finset.2 fun J hJ x => ?_⟩
  · ext z
    rw [mem_preimage, hW]
    constructor
    · rintro ⟨y, _, h⟩
      refine fact i y z ?_
      rw [dist_comm, Subtype.dist_eq]
      have := dist_nonneg (x := (z : X)) (y := y)
      linarith
    · intro hz
      exact ⟨z, hz, by simpa using rpos i z hz⟩
  · by_contra! hx
    obtain ⟨i₀, hi₀⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y₀, _⟩ := (hW i₀ x).1 (hx i₀ hi₀)
    have : Nonempty Y := ⟨y₀⟩
    choose! y hy hd using fun i hi => (hW i x).1 (hx i hi)
    obtain ⟨j, hj, hmin⟩ := J.exists_min_image (fun i => r i (y i)) ⟨i₀, hi₀⟩
    obtain ⟨i, hi, hn⟩ := ordLE_iff_finset.1 ho J hJ (y j)
    refine hn (fact i (y i) (y j) ?_)
    have h1 := dist_triangle_left (y i : X) (y j) x
    have h2 := hd i hi
    have h3 := hd j hj
    have h4 := hmin i hi
    rw [Subtype.dist_eq]
    linarith

/-- `top.dimension.shrinking.proof`: (a) a shrinking whose closures lie in the given open sets,
(b) open sets around closed sets without new overlaps, (c) extension of open subsets of a
subspace without new overlaps. The lists have a finite index type; `Fin k` is the case of the
text. -/
theorem shrinking (X : Type*) [MetricSpace X] (ι : Type*) [Fintype ι] (m : ℕ) :
    (∀ U : ι → Set X, (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∃ V : ι → Set X, IsShrinking U V ∧ ∀ i, closure (V i) ⊆ U i) ∧
    (∀ F U : ι → Set X, (∀ i, IsClosed (F i)) → (∀ i, IsOpen (U i)) → (∀ i, F i ⊆ U i) →
      OrdLE m F → ∃ W : ι → Set X,
        (∀ i, IsOpen (W i)) ∧ (∀ i, F i ⊆ W i) ∧ (∀ i, W i ⊆ U i) ∧ OrdLE m W) ∧
    (∀ (Y : Set X) (V : ι → Set Y), (∀ i, IsOpen (V i)) → OrdLE m V →
      ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, Subtype.val ⁻¹' W i = V i) ∧ OrdLE m W) :=
  ⟨fun _ hU hc => smaller hU hc, fun _ _ hF hU hFU ho => larger hF hU hFU ho,
    fun _ _ hV ho => extend hV ho⟩

end Arche.Lessons.CoveringDimension.Shrinking
