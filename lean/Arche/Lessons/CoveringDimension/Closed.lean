import Arche.Lessons.CoveringDimension.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Closed subsets and compact spaces

Certifies `top.dimension.closed.proof`. Here `m = n + 1`, so `CovLE X m` is `dim X ≤ n`.
-/

namespace Arche.Lessons.CoveringDimension.Closed
open Set Metric Basic

/-- Leaving out some of the sets does not raise the order. -/
theorem ordLE_comp {X ι κ : Type*} {m : ℕ} {W : ι → Set X} (h : OrdLE m W) {e : κ → ι}
    (he : Function.Injective e) : OrdLE m fun j => W (e j) := fun x => by
  rw [← he.encard_image]
  refine (encard_le_encard ?_).trans (h x)
  rintro _ ⟨j, hj, rfl⟩
  exact hj

/-- Step 1. The sets of a covering of `A` are extended to `X`, and `X ∖ A` is added. -/
theorem closed_subset {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) {m : ℕ}
    (h : CovLE X m) : CovLE A m := by
  rw [covLE_coe_iff]
  intro k U hU hc
  obtain ⟨V, hV, ho⟩ := h.exists_shrinking (ι := Option (Fin k)) (U := fun i => i.elim Aᶜ U)
    (fun i => by cases i; exacts [hA.isOpen_compl, hU _]) fun x => by
      by_cases hx : x ∈ A
      · obtain ⟨i, hi⟩ := hc x hx
        exact ⟨some i, hi⟩
      · exact ⟨none, hx⟩
  refine ⟨fun i => V (some i), fun i => hV.isOpen _, fun x hx => ?_,
    fun i => inter_subset_left.trans (hV.sub (some i)),
    fun x _ => ordLE_comp ho (Option.some_injective _) x⟩
  obtain ⟨_ | i, hi⟩ := hV.cover x
  · exact absurd hx (hV.sub none hi)
  · exact ⟨i, hi⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Step 2. Sets smaller than a Lebesgue number of the covering lie in its sets. -/
theorem of_small {m : ℕ}
    (h : ∀ ε > 0, ∃ (l : ℕ) (W : Fin l → Set X), (∀ j, IsOpen (W j)) ∧ (∀ x, ∃ j, x ∈ W j) ∧
      OrdLE m W ∧ ∀ j, diam (W j) < ε) : CovLE X m := by
  intro k U hU hc
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    (fun x _ => mem_iUnion.2 (hc x))
  obtain ⟨l, W, hW, hWc, ho, hd⟩ := h δ hδ
  -- leave out the empty sets
  refine exists_shrinking_of_refinement (κ := {j // (W j).Nonempty}) (W := fun j => W j)
    (fun j => hW j) (fun x => ?_) (fun ⟨j, x, hx⟩ => ?_) (ordLE_comp ho Subtype.val_injective)
  · obtain ⟨j, hj⟩ := hWc x
    exact ⟨⟨j, x, hj⟩, hj⟩
  · obtain ⟨i, hi⟩ := hb x (mem_univ x)
    refine ⟨i, fun y hy => hi ?_⟩
    exact (dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) hy hx).trans_lt
      (hd j)

/-- Step 3. A shrinking of a covering by balls of radius `ε / 3`. -/
theorem exists_small {m : ℕ} (h : CovLE X m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (W : Fin l → Set X), (∀ j, IsOpen (W j)) ∧ (∀ x, ∃ j, x ∈ W j) ∧
      OrdLE m W ∧ ∀ j, diam (W j) < ε := by
  obtain ⟨t, _, ht, hc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
    (show 0 < ε / 3 by positivity)
  obtain ⟨l, ⟨e⟩⟩ := (finite_coe_iff.2 ht).exists_equiv_fin
  obtain ⟨V, hV, ho⟩ := h l (fun j => ball (e.symm j : X) (ε / 3)) (fun j => isOpen_ball)
    fun x => by
      obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (hc (mem_univ x))
      exact ⟨e ⟨c, hc⟩, by simpa using hx⟩
  refine ⟨l, V, hV.isOpen, hV.cover, ho, fun j => ?_⟩
  have h1 := diam_mono (hV.sub j) isBounded_ball
  have h2 := diam_ball (x := (e.symm j : X)) (show 0 ≤ ε / 3 by positivity)
  linarith

/-- `top.dimension.closed.proof`, with `m = n + 1` for the integer `n ≥ -1`: `CovLE _ m` is
`dim ≤ n`. (a) A closed subset has no larger dimension. (b), (c) For compact `X`,
`dim X ≤ n` if and only if for every `ε > 0` there is a finite open covering of order at most
`n + 1` by sets of diameter less than `ε`. -/
theorem closed (X : Type*) [MetricSpace X] (m : ℕ) :
    (∀ A : Set X, IsClosed A → CovLE X m → CovLE A m) ∧
    (CompactSpace X →
      ((∀ ε > 0, ∃ (l : ℕ) (W : Fin l → Set X), (∀ j, IsOpen (W j)) ∧ (∀ x, ∃ j, x ∈ W j) ∧
        OrdLE m W ∧ ∀ j, diam (W j) < ε) → CovLE X m) ∧
      (CovLE X m → ∀ ε > 0, ∃ (l : ℕ) (W : Fin l → Set X), (∀ j, IsOpen (W j)) ∧
        (∀ x, ∃ j, x ∈ W j) ∧ OrdLE m W ∧ ∀ j, diam (W j) < ε)) :=
  ⟨fun _ hA h => closed_subset hA h, fun _ => ⟨of_small, fun h _ hε => exists_small h hε⟩⟩

end Arche.Lessons.CoveringDimension.Closed
