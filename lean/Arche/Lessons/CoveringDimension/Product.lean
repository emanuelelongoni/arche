import Arche.Lessons.CoveringDimension.Inductive
import Arche.Lessons.CoveringDimension.Lebesgue

/-!
# The dimension of a product

The proof of `top.dimension.product.proof`: the boundary of a product of two open sets is the
union of two products in which one factor has become smaller.
-/

namespace Arche.Lessons.CoveringDimension.Product
open Set TopologicalSpace Basic

universe u v

/-- The boundary of a set, as in the definition of the small inductive dimension. -/
def bd {X : Type*} [TopologicalSpace X] (V : Set X) : Set X := closure V ∩ closure Vᶜ

lemma isClosed_bd {X : Type*} [TopologicalSpace X] (V : Set X) : IsClosed (bd V) :=
  isClosed_closure.inter isClosed_closure

lemma bd_of_isOpen {X : Type*} [TopologicalSpace X] {V : Set X} (h : IsOpen V) :
    bd V = closure V \ V := by
  rw [bd, h.isClosed_compl.closure_eq, sdiff_eq]

/-- Step 1. -/
lemma bd_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) :
    bd (U ×ˢ V) = bd U ×ˢ closure V ∪ closure U ×ˢ bd V := by
  rw [bd_of_isOpen (hU.prod hV), bd_of_isOpen hU, bd_of_isOpen hV, closure_prod_eq]
  ext ⟨x, y⟩
  simp only [mem_sdiff, mem_prod, mem_union, not_and_or]
  tauto

/-- A countable base of open sets with boundaries of smaller dimension. -/
lemma good_base {X : Type u} [MetricSpace X] [SeparableSpace X] {m : ℕ} (h : CovLE X (m + 1)) :
    ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B ∧ ∀ V ∈ B, CovLE (bd V) m := by
  have := UniformSpace.secondCountable_of_separable X
  have ind := ((Inductive.inductive_dimension X).2 (m + 1)).mp h
  have hB : IsTopologicalBasis {V : Set X | IsOpen V ∧ CovLE (bd V) m} :=
    isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1) fun x U hx hU => by
      obtain ⟨V, hV, hxV, hVU, hi⟩ := ind x U hU hx
      exact ⟨V, ⟨hV, Inductive.covLE_of_ind _ _ hi⟩, hxV, hVU⟩
  obtain ⟨B, hBs, hBc, hBb⟩ := hB.exists_countable
  exact ⟨B, hBc, hBb, fun V hV => (hBs hV).2⟩

/-- Step 2, by induction on `m + n`. -/
theorem product_le (s : ℕ) : ∀ (m n : ℕ), m + n = s → ∀ (X : Type u) (Y : Type v) [MetricSpace X]
    [MetricSpace Y] [SeparableSpace X] [SeparableSpace Y], CovLE X (m + 1) → CovLE Y (n + 1) →
    CovLE (X × Y) (m + n + 1) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro m n hs X Y _ _ _ _ hX hY
  have := UniformSpace.secondCountable_of_separable X
  have := UniformSpace.secondCountable_of_separable Y
  obtain ⟨B, hBc, hB, hBd⟩ := good_base hX
  obtain ⟨C, hCc, hC, hCd⟩ := good_base hY
  have := hBc.to_subtype
  have := hCc.to_subtype
  -- the two kinds of pieces have dimension at most `m + n - 1`
  have left (U : B) (V : C) : CovLE (bd U.1 ×ˢ closure V.1 : Set (X × Y)) (m + n) := by
    have h1 := hBd U U.2
    have h2 := Subspace.subset (closure V.1) hY
    cases m with
    | zero =>
      have := covLE_zero_iff.mp h1
      have e : (bd U.1 ×ˢ closure V.1 : Set (X × Y)) = ∅ := by
        rw [isEmpty_coe_sort.mp this, empty_prod]
      rw [e]
      exact .of_isEmpty _
    | succ m =>
      have := ih (m + n) (by omega) m n rfl _ _ h1 h2
      rw [show m + 1 + n = m + n + 1 by omega]
      exact this.homeomorph (Homeomorph.Set.prod _ _).symm
  have right (U : B) (V : C) : CovLE (closure U.1 ×ˢ bd V.1 : Set (X × Y)) (m + n) := by
    have h1 := hCd V V.2
    have h2 := Subspace.subset (closure U.1) hX
    cases n with
    | zero =>
      have := covLE_zero_iff.mp h1
      have e : (closure U.1 ×ˢ bd V.1 : Set (X × Y)) = ∅ := by
        rw [isEmpty_coe_sort.mp this, prod_empty]
      rw [e]
      exact .of_isEmpty _
    | succ n =>
      have := ih (m + n) (by omega) m n rfl _ _ h2 h1
      exact this.homeomorph (Homeomorph.Set.prod _ _).symm
  let R : Set (X × Y) := ⋃ p : B × C, bd (p.1.1 ×ˢ p.2.1)
  have hR : CovLE R (m + n) := by
    let A : (B × C) × Bool → Set (X × Y) := fun p =>
      cond p.2 (bd p.1.1.1 ×ˢ closure p.1.2.1) (closure p.1.1.1 ×ˢ bd p.1.2.1)
    have eq (p : B × C) : bd (p.1.1 ×ˢ p.2.1) = A (p, true) ∪ A (p, false) :=
      bd_prod (hB.isOpen p.1.2) (hC.isOpen p.2.2)
    refine SumTheorem.countable_sum_subset (A := A) (fun ⟨p, b⟩ => ?_) (fun ⟨p, b⟩ => ?_)
      (iUnion_subset fun p => ?_) fun ⟨p, b⟩ => ?_
    · refine IsClosed.preimage continuous_subtypeVal ?_
      cases b
      · exact isClosed_closure.prod (isClosed_bd _)
      · exact (isClosed_bd _).prod isClosed_closure
    · refine subset_trans ?_ (subset_iUnion (fun p : B × C => bd (p.1.1 ×ˢ p.2.1)) p)
      rw [eq]
      cases b
      · exact subset_union_right
      · exact subset_union_left
    · rw [eq]
      exact union_subset (subset_iUnion A _) (subset_iUnion A _)
    · cases b
      · exact right _ _
      · exact left _ _
  -- in the complement of `R` the products are open and closed
  have hZ : CovLE (Rᶜ : Set (X × Y)) 1 := by
    refine Zero.covLE_of_base fun z O hO hz => ?_
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨W, ⟨U, hU, V, hV, rfl⟩, hzW, hWO⟩ := (hB.prod hC).exists_subset_of_mem_open hz hO'
    have oW : IsOpen (U ×ˢ V) := (hB.isOpen hU).prod (hC.isOpen hV)
    refine ⟨Subtype.val ⁻¹' (U ×ˢ V), ⟨?_, oW.preimage continuous_subtypeVal⟩, hzW,
      preimage_mono hWO⟩
    have e : (Subtype.val ⁻¹' (U ×ˢ V) : Set (Rᶜ : Set (X × Y))) =
        Subtype.val ⁻¹' closure (U ×ˢ V) := by
      refine (preimage_mono subset_closure).antisymm fun y hy => ?_
      by_contra hn
      refine y.2 (mem_iUnion.mpr ⟨(⟨U, hU⟩, ⟨V, hV⟩), ?_⟩)
      rw [bd_of_isOpen oW]
      exact ⟨hy, hn⟩
    rw [e]
    exact isClosed_closure.preimage continuous_subtypeVal
  exact Subspace.union (union_compl_self R) hR hZ

/-- Step 3. -/
theorem cubes (m n : ℕ) : CovLE (Lebesgue.Cube m × Lebesgue.Cube n) (m + n + 1) ∧
    ¬ CovLE (Lebesgue.Cube m × Lebesgue.Cube n) (m + n) := by
  let e : Lebesgue.Cube m × Lebesgue.Cube n ≃ₜ Lebesgue.Cube (m + n) :=
    Fin.appendHomeomorph m n
  rw [covLE_congr e, covLE_congr e]
  exact Lebesgue.lebesgue (m + n)

/-- top.dimension.product.proof. The product has the metric `max (d(x, x')) (d(y, y'))`. -/
theorem product :
    (∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] [SeparableSpace X]
      [SeparableSpace Y] (m n : ℕ), CovLE X (m + 1) → CovLE Y (n + 1) →
      CovLE (X × Y) (m + n + 1)) ∧
    (∀ m n : ℕ, CovLE (Lebesgue.Cube m × Lebesgue.Cube n) (m + n + 1) ∧
      ¬ CovLE (Lebesgue.Cube m × Lebesgue.Cube n) (m + n)) ∧
    ∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y], IsEmpty X →
      CovLE (X × Y) 0 :=
  ⟨fun X Y _ _ _ _ m n hX hY => product_le _ m n rfl X Y hX hY, cubes,
    fun _ _ _ _ _ => covLE_zero_iff.mpr inferInstance⟩

end Arche.Lessons.CoveringDimension.Product
