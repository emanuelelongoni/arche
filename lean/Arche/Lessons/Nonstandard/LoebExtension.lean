import Arche.Lessons.Nonstandard.Internal
import Arche.Lessons.Nonstandard.LoebCount
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.OuterMeasure

/-!
Steps 1 and 2 of Loeb's theorem: the algebra of the internal subsets of `Ω = {1, …, H}` and the
extension of `P` to a measure. Countable additivity on the algebra of the internal subsets
comes from saturation. The extension is made with the outer measure of the countable covers by
internal sets, whose restriction to the measurable sets of Carathéodory is a measure.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
open Arche.Lessons.Nonstandard.Shared Arche.Lessons.Nonstandard.LoebCount
namespace Arche.Lessons.Nonstandard.LoebExtension
noncomputable section

variable {U : Ultrafilter ℕ} {H : Hyper U}

/-- The internal subsets of `Ω`, as sets of points of `Ω`. -/
def internals (H : Hyper U) : Set (Set (Omega H)) := {A | Shared.Internal ((↑) '' A : Set (Hyper U))}

/-- `P(A) = st(|A| / H)`. -/
def P (H : Hyper U) (A : Set (Omega H)) : ℝ := share H ((↑) '' A)

/-- The `σ`-algebra that the internal sets generate. -/
instance : MeasurableSpace (Omega H) := MeasurableSpace.generateFrom (internals H)

lemma sub_omega (A : Set (Omega H)) : ((↑) '' A : Set (Hyper U)) ⊆ Omega H := by
  rintro _ ⟨k, -, rfl⟩; exact k.2

/-! ### Step 1 -/

/-- Step 1: the internal subsets of `Ω` form an algebra. -/
theorem algebra (hH : H ∈ starNat) : IsSetAlgebra (internals H) where
  empty_mem := by
    change Shared.Internal _
    rw [image_empty]
    exact ⟨fun _ => ∅, fun a => iff_of_false (notMem_empty _) fun h => h.exists.choose_spec⟩
  compl_mem A hA := by
    change Shared.Internal _
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_val]
    exact (internal_omega hH).diff hA
  union_mem A B hA hB := by
    change Shared.Internal _
    rw [image_union]; exact Internal.union hA hB

section Finite
variable (hH : H ∈ starNat) (hi : ¬ IsFin H)
include hH hi

lemma P_nonneg {A : Set (Omega H)} (hA : A ∈ internals H) : 0 ≤ P H A :=
  share_nonneg hH hi hA (sub_omega A)

/-- Step 1: `P` is finitely additive. -/
theorem P_union {A B : Set (Omega H)} (hA : A ∈ internals H) (hB : B ∈ internals H)
    (h : Disjoint A B) : P H (A ∪ B) = P H A + P H B := by
  rw [P, image_union]
  exact share_union hH hi hA hB (sub_omega A) (sub_omega B)
    ((disjoint_image_iff Subtype.val_injective).mpr h)

/-- Step 1: `P(Ω) = 1`. -/
theorem P_univ : P H univ = 1 := by
  rw [P, image_univ, Subtype.range_val]; exact share_omega hH hi

lemma P_mono {A B : Set (Omega H)} (hA : A ∈ internals H) (hB : B ∈ internals H) (h : A ⊆ B) :
    P H A ≤ P H B := by
  have hd := (algebra hH).sdiff_mem hB hA
  rw [← union_sdiff_cancel h, P_union hH hi hA hd disjoint_sdiff_right]
  exact le_add_of_nonneg_right (P_nonneg hH hi hd)
end Finite

/-! ### Step 2 -/

/-- Step 2: if an internal set is the disjoint union of internal sets `A⁰, A¹, …`, then `Aᵏ` is
empty from some `k` on. -/
theorem eventually_empty (hU : Free U) (hH : H ∈ starNat) {A : Set (Omega H)}
    (hA : A ∈ internals H) {B : ℕ → Set (Omega H)} (hB : ∀ k, B k ∈ internals H)
    (disj : Pairwise (Function.onFun Disjoint B)) (e : A = ⋃ k, B k) : ∃ m, ∀ k ≥ m, B k = ∅ := by
  -- the internal sets `A \ (A⁰ ∪ ⋯ ∪ Aᵐ⁻¹)` decrease and their intersection is empty
  let S : ℕ → Set (Omega H) := fun m => A \ ⋃ k ∈ Finset.range m, B k
  have hS : ∀ m, S m ∈ internals H := fun m =>
    (algebra hH).sdiff_mem hA ((algebra hH).biUnion_mem _ fun k _ => hB k)
  have anti : Antitone S := fun m n h => sdiff_subset_sdiff_right
    (biUnion_subset_biUnion_left fun k hk => Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le h))
  have empty : ⋂ m, ((↑) '' S m : Set (Hyper U)) = ∅ := by
    rw [← InjOn.image_iInter_eq Subtype.val_injective.injOn, image_eq_empty, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_iInter] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (e ▸ (hx 0).1)
    exact (hx (k + 1)).2 (mem_biUnion (Finset.mem_coe.mpr (Finset.self_mem_range_succ k)) hk)
  -- by saturation one of them is empty
  obtain ⟨m, hm⟩ : ∃ m, S m = ∅ := by
    by_contra! hc
    have := Internal.saturation hU (fun m => (Subtype.val '' S m : Set (Hyper U))) hS
      (fun m n h => image_mono (anti h)) fun m => (hc m).image _
    rw [empty] at this
    exact not_nonempty_empty this
  refine ⟨m, fun k hk => eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  have h1 : x ∈ ⋃ k ∈ Finset.range m, B k :=
    sdiff_eq_empty.mp hm (e ▸ mem_iUnion.mpr ⟨k, hx⟩)
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h1
  exact disjoint_left.mp (disj ((Finset.mem_range.mp hj).trans_le hk).ne) hxj hx

/-- `P` with values in `[0, ∞]`, and `∞` for the sets that are not internal. -/
def price (H : Hyper U) (A : Set (Omega H)) : ℝ≥0∞ :=
  open Classical in if A ∈ internals H then ENNReal.ofReal (P H A) else ∞

lemma price_eq {A : Set (Omega H)} (hA : A ∈ internals H) : price H A = ENNReal.ofReal (P H A) :=
  ite_eq_left hA

section Measure
variable (hU : Free U) (hH : H ∈ starNat) (hi : ¬ IsFin H)
include hH in
lemma price_empty : price H ∅ = 0 := by
  rw [price_eq (algebra hH).empty_mem, P, image_empty, share_empty, ENNReal.ofReal_zero]

include hH hi in
lemma price_union {A B : Set (Omega H)} (hA : A ∈ internals H) (hB : B ∈ internals H)
    (h : Disjoint A B) : price H (A ∪ B) = price H A + price H B := by
  rw [price_eq hA, price_eq hB, price_eq ((algebra hH).union_mem hA hB), P_union hH hi hA hB h,
    ENNReal.ofReal_add (P_nonneg hH hi hA) (P_nonneg hH hi hB)]

include hU hH hi in
/-- Step 2: `P` is countably additive on the internal sets, because the sum is finite. -/
theorem price_iUnion {A : Set (Omega H)} (hA : A ∈ internals H) {B : ℕ → Set (Omega H)}
    (hB : ∀ k, B k ∈ internals H) (disj : Pairwise (Function.onFun Disjoint B))
    (e : A = ⋃ k, B k) : price H A = ∑' k, price H (B k) := by
  obtain ⟨m, hm⟩ := eventually_empty hU hH hA hB disj e
  have fin : ∀ n, price H (⋃ k ∈ Finset.range n, B k) = ∑ k ∈ Finset.range n, price H (B k) := by
    intro n
    induction n with
    | zero => simpa using price_empty hH
    | succ n ih =>
      have d : Disjoint (B n) (⋃ k ∈ Finset.range n, B k) := disjoint_iUnion₂_right.mpr fun k hk =>
        disj (Finset.mem_range.mp hk).ne'
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self,
        price_union hH hi (hB n) ((algebra hH).biUnion_mem _ fun k _ => hB k) d, ih]
  have e2 : A = ⋃ k ∈ Finset.range m, B k := by
    rw [e]
    refine Subset.antisymm (iUnion_subset fun k x hx => ?_) (iUnion₂_subset fun k _ => subset_iUnion B k)
    by_cases hk : k < m
    · exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hx
    · rw [hm k (not_lt.mp hk)] at hx; exact hx.elim
  rw [e2, fin, tsum_eq_sum fun k hk => ?_]
  rw [hm k (not_lt.mp fun h => hk (Finset.mem_range.mpr h)), price_empty hH]

/-- The outer measure of the countable covers by internal sets. -/
def outer (hH : H ∈ starNat) : OuterMeasure (Omega H) :=
  OuterMeasure.ofFunction (price H) (price_empty hH)

lemma outer_eq (A : Set (Omega H)) : outer hH A =
    ⨅ (t : ℕ → Set (Omega H)) (_ : ∀ i, t i ∈ internals H) (_ : A ⊆ ⋃ i, t i), ∑' i, price H (t i) :=
  OuterMeasure.ofFunction_eq_iInf_mem _ _ (P := (· ∈ internals H)) (fun _ h => ite_eq_right h) A

include hU hi in
/-- Step 2: the outer measure of an internal set `A` is `P(A)`. A cover by internal sets cuts `A`
into disjoint internal sets. -/
lemma outer_internal {A : Set (Omega H)} (hA : A ∈ internals H) : outer hH A = price H A := by
  refine le_antisymm (OuterMeasure.ofFunction_le A) ?_
  rw [outer_eq]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun cov => ?_
  have hD : ∀ i, disjointed (fun i => A ∩ t i) i ∈ internals H := fun i =>
    (algebra hH).isSetRing.disjointed_mem (fun i => (algebra hH).inter_mem hA (ht i)) i
  have e : A = ⋃ i, disjointed (fun i => A ∩ t i) i := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left cov]
  rw [price_iUnion hU hH hi hA hD (disjoint_disjointed _) e]
  refine tsum_le_tsum fun i => ?_
  rw [price_eq (hD i), price_eq (ht i)]
  exact ENNReal.ofReal_le_ofReal (P_mono hH hi (hD i) (ht i)
    ((disjointed_subset _ i).trans inter_subset_right))

include hi in
/-- Step 2: internal sets are measurable in the sense of Carathéodory. -/
lemma internal_cuts {A : Set (Omega H)} (hA : A ∈ internals H) : (outer hH).IsCaratheodory A := by
  refine (OuterMeasure.isCaratheodory_iff_le' _).mpr fun T => ?_
  conv_rhs => rw [outer_eq]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun cov => ?_
  have h1 : ∀ i, price H (t i) = price H (t i ∩ A) + price H (t i \ A) := fun i => by
    rw [← price_union hH hi ((algebra hH).inter_mem (ht i) hA) ((algebra hH).sdiff_mem (ht i) hA)
      disjoint_inf_sdiff, inter_union_sdiff]
  simp_rw [h1]
  rw [tsum_add]
  refine add_le_add ?_ ?_
  · refine (measure_mono (inter_subset_inter_left A cov)).trans ?_
    rw [iUnion_inter]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => OuterMeasure.ofFunction_le _)
  · refine (measure_mono (sdiff_subset_sdiff_left cov)).trans ?_
    rw [iUnion_sdiff]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => OuterMeasure.ofFunction_le _)

include hU hH hi in
/-- Step 2, part (a): `P` extends to a measure on the `σ`-algebra that the internal sets generate. -/
theorem exists_measure : ∃ μ : Measure (Omega H), ∀ A ∈ internals H, μ A = ENNReal.ofReal (P H A) := by
  have le : (inferInstance : MeasurableSpace (Omega H)) ≤ (outer hH).caratheodory :=
    MeasurableSpace.generateFrom_le fun A hA => internal_cuts hH hi hA
  refine ⟨(outer hH).toMeasure le, fun A hA => ?_⟩
  rw [toMeasure_apply _ _ (MeasurableSpace.measurableSet_generateFrom hA),
    outer_internal hU hH hi hA, price_eq hA]
end Measure

end
end Arche.Lessons.Nonstandard.LoebExtension
