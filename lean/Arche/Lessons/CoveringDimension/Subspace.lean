import Arche.Lessons.CoveringDimension.Closed
import Arche.Lessons.CoveringDimension.SumTheorem
import Arche.Lessons.CoveringDimension.Zero
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Every subspace, and unions of two parts

Certifies `top.dimension.subspace.proof`. The integer `n ≥ -1` is encoded by `n + 1`:
`CovLE X (n + 1)` is `dim X ≤ n`.
-/

namespace Arche.Lessons.CoveringDimension.Subspace
open Set Metric Basic SumTheorem

variable {X : Type*} [MetricSpace X]

/-- Step 1. An open set is the union of the closed sets of all points `x` such that the ball of
radius `1 / (j + 1)` around `x` lies in it. -/
theorem open_subset {m : ℕ} {U : Set X} (hU : IsOpen U) (h : CovLE X m) : CovLE U m := by
  let A : ℕ → Set X := fun j => {x | ball x (1 / ((j : ℝ) + 1)) ⊆ U}
  have pos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hAU : ∀ j, A j ⊆ U := fun j x hx => hx (mem_ball_self (pos j))
  have hA : ∀ j, IsClosed (A j) := fun j => by
    rw [← isOpen_compl_iff, isOpen_iff]
    intro x hx
    obtain ⟨z, hz, hzU⟩ := not_subset.1 hx
    rw [mem_ball] at hz
    refine ⟨1 / ((j : ℝ) + 1) - dist z x, by linarith, fun y hy hyA => hzU (hyA ?_)⟩
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle_right z y x]
  refine countable_sum_subset (A := A) (fun j => (hA j).preimage continuous_subtypeVal) hAU
    (fun x hx => ?_) fun j => Closed.closed_subset (hA j) h
  obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hU x hx
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.2 ⟨j, (ball_subset_ball hj.le).trans hb⟩

/-- Step 2. A covering of `Y` comes from a covering of a larger open set. -/
theorem subset {m : ℕ} (Y : Set X) (h : CovLE X m) : CovLE Y m := by
  rw [covLE_coe_iff]
  intro k U hU hc
  have hY : Y ⊆ ⋃ i, U i := fun x hx => mem_iUnion.2 (hc x hx)
  obtain ⟨O, hO, hOc, hOU, ho⟩ := covLE_coe_iff.1 (open_subset (isOpen_iUnion hU) h) k U hU
    fun x hx => mem_iUnion.1 hx
  exact ⟨O, hO, fun x hx => hOc x (hY hx),
    fun i => (inter_subset_inter_right _ hY).trans (hOU i), fun x hx => ho x (hY hx)⟩

/-- Step 2 for two subsets of `X`. -/
theorem subset_of_subset {m : ℕ} {S Y : Set X} (hYS : Y ⊆ S) (h : CovLE S m) : CovLE Y m :=
  (covLE_preimage_iff hYS).1 (subset _ h)

/-- Step 3. Put good coverings of both parts next to each other. -/
theorem union {a b : ℕ} {Y Z : Set X} (hYZ : Y ∪ Z = univ) (hY : CovLE Y a) (hZ : CovLE Z b) :
    CovLE X (a + b) := by
  intro k U hU hc
  -- a shrinking of the trace on a part, extended to `X` without new overlaps
  have ext : ∀ (Y : Set X) (a : ℕ), CovLE Y a → ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧
      OrdLE a V ∧ ∀ x ∈ Y, ∃ i, x ∈ V i ∧ x ∈ U i := fun Y a hY => by
    obtain ⟨V, hV, ho⟩ := hY k (fun i => Subtype.val ⁻¹' U i)
      (fun i => (hU i).preimage continuous_subtypeVal) fun x => hc x
    obtain ⟨V', hV', hVV, ho'⟩ := Shrinking.extend hV.isOpen ho
    refine ⟨V', hV', ho', fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := hV.cover ⟨x, hx⟩
    exact ⟨i, by rw [← hVV i] at hi; exact hi, hV.sub i hi⟩
  obtain ⟨V, hV, oV, cV⟩ := ext Y a hY
  obtain ⟨W, hW, oW, cW⟩ := ext Z b hZ
  refine ⟨fun i => (V i ∪ W i) ∩ U i, ⟨fun i => ((hV i).union (hW i)).inter (hU i), fun x => ?_,
    fun i => inter_subset_right⟩, fun x => ?_⟩
  · rcases (hYZ ▸ mem_univ x : x ∈ Y ∪ Z) with hx | hx
    · obtain ⟨i, h1, h2⟩ := cV x hx
      exact ⟨i, Or.inl h1, h2⟩
    · obtain ⟨i, h1, h2⟩ := cW x hx
      exact ⟨i, Or.inr h1, h2⟩
  · calc {i | x ∈ (V i ∪ W i) ∩ U i}.encard
        ≤ ({i | x ∈ V i} ∪ {i | x ∈ W i}).encard := encard_le_encard fun i hi => hi.1
      _ ≤ {i | x ∈ V i}.encard + {i | x ∈ W i}.encard := encard_union_le _ _
      _ ≤ (a + b : ℕ) := by push_cast; exact add_le_add (oV x) (oW x)

/-- Step 3 for two subsets of `X`. -/
theorem union_subset {a b : ℕ} {Y Z : Set X} (hY : CovLE Y a) (hZ : CovLE Z b) :
    CovLE (Y ∪ Z : Set X) (a + b) :=
  union (Y := Subtype.val ⁻¹' Y) (Z := Subtype.val ⁻¹' Z)
    (eq_univ_of_forall fun x => x.2)
    ((covLE_preimage_iff subset_union_left).2 hY) ((covLE_preimage_iff subset_union_right).2 hZ)

/-- Step 4. Unions of `n + 1` parts of dimension at most `0`, by induction. -/
theorem several (n : ℕ) (Z : Fin (n + 1) → Set X) (hZ : ∀ i, CovLE (Z i) 1) :
    CovLE (⋃ i, Z i : Set X) (n + 1) := by
  induction n with
  | zero =>
    have : ⋃ i, Z i = Z 0 := by
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Fin.fin_one_eq_zero i] at hi, fun h => ⟨0, h⟩⟩
    rw [this]; exact hZ 0
  | succ n ih =>
    have : ⋃ i, Z i = (⋃ i : Fin (n + 1), Z i.castSucc) ∪ Z (Fin.last (n + 1)) := by
      ext x; simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | h)
        exacts [⟨_, hi⟩, ⟨_, h⟩]
    rw [this]
    exact union_subset (ih _ fun i => hZ _) (hZ _)

/-- Every set of rational numbers has dimension at most `0`. -/
theorem rational : CovLE (range ((↑) : ℚ → ℝ)) 1 := by
  have := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  exact Zero.covLE_of_base (Zero.countable_base _)

/-- `top.dimension.subspace.proof`. (a) `dim Y ≤ dim X` for every subset `Y`. (b) If
`X = Y ∪ Z`, `dim Y ≤ m` and `dim Z ≤ n`, then `dim X ≤ m + n + 1`; with `a = m + 1` and
`b = n + 1` for the integers `m, n ≥ -1` this is the step from `CovLE Y a` and `CovLE Z b` to
`CovLE X (a + b)`, since `(m + n + 1) + 1 = a + b`. (c) A union of `n + 1` subsets of dimension
at most `0` has dimension at most `n`. The last part is the example: the rational and the
irrational numbers have dimension `0`, their union is the line, and `dim ℝ = 1`. -/
theorem subspace :
    (∀ (X : Type*) [MetricSpace X],
      (∀ (Y : Set X) (m : ℕ), CovLE X m → CovLE Y m) ∧
      (∀ (Y Z : Set X) (a b : ℕ), Y ∪ Z = univ → CovLE Y a → CovLE Z b → CovLE X (a + b)) ∧
      (∀ (n : ℕ) (Z : Fin (n + 1) → Set X), ⋃ i, Z i = univ → (∀ i, CovLE (Z i) 1) →
        CovLE X (n + 1))) ∧
    (range ((↑) : ℚ → ℝ) ∪ {x : ℝ | Irrational x} = univ ∧
      (CovLE (range ((↑) : ℚ → ℝ)) 1 ∧ ¬ CovLE (range ((↑) : ℚ → ℝ)) 0) ∧
      (CovLE {x : ℝ | Irrational x} 1 ∧ ¬ CovLE {x : ℝ | Irrational x} 0) ∧
      (CovLE ℝ 2 ∧ ¬ CovLE ℝ 1)) := by
  have hu : range ((↑) : ℚ → ℝ) ∪ {x : ℝ | Irrational x} = univ :=
    eq_univ_of_forall fun x => em _
  have irr : CovLE {x : ℝ | Irrational x} 1 := Zero.covLE_of_base Zero.irrational_base
  refine ⟨fun X _ => ⟨fun Y m h => subset Y h, fun Y Z a b h hY hZ => union h hY hZ,
    fun n Z h hZ => ?_⟩, hu, ⟨rational, fun h => ?_⟩, ⟨irr, fun h => ?_⟩,
    union hu rational irr, Zero.not_covLE_of_connected ℝ⟩
  · have := several n Z hZ
    rwa [h, covLE_univ_iff] at this
  · exact (covLE_zero_iff.1 h).elim ⟨((0 : ℚ) : ℝ), 0, rfl⟩
  · exact (covLE_zero_iff.1 h).elim ⟨√2, irrational_sqrt_two⟩

end Arche.Lessons.CoveringDimension.Subspace
