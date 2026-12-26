import Mathlib

/-!
Finite disjoint unions of rectangles in a product of two spaces, and the approximation of all
measurable sets by them. Used for `ana.orbit-means.two-copies.proof` (step 3) and for
`x.ana.orbit-means.any-partner.solution` (step 2).
-/

open MeasureTheory Set
open scoped ENNReal symmDiff
namespace Arche.Lessons.Next.N14Ergodic.Rectangles

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Finite unions of pairwise disjoint rectangles `A ×ˢ B` with measurable sides. -/
inductive Grid : Set (X × Y) → Prop
  | empty : Grid ∅
  | add {R : Set (X × Y)} {A : Set X} {B : Set Y} : Grid R → MeasurableSet A → MeasurableSet B →
      Disjoint R (A ×ˢ B) → Grid (R ∪ A ×ˢ B)

lemma Grid.measurableSet {R : Set (X × Y)} (h : Grid R) : MeasurableSet R := by
  induction h with
  | empty => exact .empty
  | add _ ha hb _ ih => exact ih.union (ha.prod hb)

lemma Grid.rect {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Grid (A ×ˢ B) := by
  simpa using Grid.empty.add ha hb (by simp)

lemma Grid.disjUnion {R S : Set (X × Y)} (hr : Grid R) (hs : Grid S) (d : Disjoint R S) :
    Grid (R ∪ S) := by
  induction hs with
  | empty => simpa using hr
  | add _ ha hb e ih =>
    rw [← union_assoc]
    rw [disjoint_union_right] at d
    exact (ih d.1).add ha hb (disjoint_union_left.mpr ⟨d.2, e⟩)

lemma Grid.interRect {R : Set (X × Y)} (hr : Grid R) {A : Set X} {B : Set Y}
    (ha : MeasurableSet A) (hb : MeasurableSet B) : Grid (R ∩ A ×ˢ B) := by
  induction hr with
  | empty => simpa using Grid.empty
  | add _ hc hd e ih =>
    rw [union_inter_distrib_right, prod_inter_prod]
    refine ih.add (hc.inter ha) (hd.inter hb) (e.mono inter_subset_left ?_)
    exact prod_mono inter_subset_left inter_subset_left

lemma Grid.inter {R S : Set (X × Y)} (hr : Grid R) (hs : Grid S) : Grid (R ∩ S) := by
  induction hs with
  | empty => simpa using Grid.empty
  | add _ ha hb e ih =>
    rw [inter_union_distrib_left]
    exact ih.disjUnion (hr.interRect ha hb) (e.mono inter_subset_right inter_subset_right)

lemma Grid.compl {R : Set (X × Y)} (hr : Grid R) : Grid Rᶜ := by
  induction hr with
  | empty => simpa using Grid.rect (X := X) (Y := Y) .univ .univ
  | @add R A B _ ha hb e ih =>
    have c : (A ×ˢ B)ᶜ = Aᶜ ×ˢ univ ∪ A ×ˢ Bᶜ := by
      ext p
      simp only [mem_compl_iff, mem_prod, mem_union, mem_univ, and_true]
      tauto
    rw [compl_union, c]
    refine ih.inter ((Grid.rect ha.compl .univ).add ha hb.compl ?_)
    exact Set.disjoint_left.mpr fun p h k => h.1 k.1

lemma Grid.union {R S : Set (X × Y)} (hr : Grid R) (hs : Grid S) : Grid (R ∪ S) := by
  have := (hr.compl.inter hs.compl).compl
  rwa [compl_inter, compl_compl, compl_compl] at this

/-- Every measurable set of pairs is, up to a set of measure less than `ε`, a finite disjoint union
of rectangles. The sets with this property contain the rectangles and are closed under
complements and countable unions. -/
theorem approximate (μ : Measure (X × Y)) [IsFiniteMeasure μ] {E : Set (X × Y)}
    (hE : MeasurableSet E) : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R, Grid R ∧ μ (E ∆ R) < ε := by
  have gen : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom
      (image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}) :=
    generateFrom_prod.symm
  induction E, hE using MeasurableSpace.induction_on_inter gen isPiSystem_prod with
  | empty => exact fun ε h => ⟨∅, .empty, by simpa using h⟩
  | basic t ht =>
    obtain ⟨A, ha, B, hb, rfl⟩ := ht
    exact fun ε h => ⟨A ×ˢ B, .rect ha hb, by simpa using h⟩
  | compl t _ ih =>
    intro ε h
    obtain ⟨R, g, s⟩ := ih ε h
    exact ⟨Rᶜ, g.compl, by rwa [compl_symmDiff_compl]⟩
  | iUnion f _ hf ih =>
    intro ε h
    have half : 0 < ε / 2 := ENNReal.half_pos h.ne'
    -- Finitely many of the sets cover the union up to `ε/2`.
    let S (n : ℕ) : Set (X × Y) := ⋃ i ∈ Finset.range n, f i
    have mS (n : ℕ) : MeasurableSet (S n) := Finset.measurableSet_biUnion _ fun i _ => hf i
    have small : ∃ n, μ ((⋃ i, f i) \ S n) < ε / 2 := by
      have anti : Antitone fun n => (⋃ i, f i) \ S n := fun m n hmn =>
        sdiff_subset_sdiff_right (biUnion_subset_biUnion_left (Finset.range_mono hmn))
      have t := tendsto_measure_iInter_atTop (μ := μ)
        (fun n => ((MeasurableSet.iUnion hf).diff (mS n)).nullMeasurableSet) anti
        ⟨0, measure_ne_top _ _⟩
      have z : (⋂ n, (⋃ i, f i) \ S n) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
        exact (mem_iInter.mp hx (i + 1)).2 (mem_biUnion (Finset.self_mem_range_succ i) hi)
      rw [z, measure_empty] at t
      exact (t.eventually (gt_mem_nhds half)).exists
    obtain ⟨n, hn⟩ := small
    -- A finite union of sets that can be approximated can be approximated.
    have fin (m : ℕ) : ∀ δ : ℝ≥0∞, 0 < δ → ∃ R, Grid R ∧ μ (S m ∆ R) < δ := by
      induction m with
      | zero => exact fun δ h => ⟨∅, .empty, by simpa [S] using h⟩
      | succ m im =>
        intro δ h
        have hδ : 0 < δ / 2 := ENNReal.half_pos h.ne'
        obtain ⟨R, g, s⟩ := im _ hδ
        obtain ⟨R', g', s'⟩ := ih m _ hδ
        have e : S (m + 1) = S m ∪ f m := by
          simp only [S, Finset.range_add_one, Finset.set_biUnion_insert]
          exact union_comm _ _
        refine ⟨R ∪ R', g.union g', ?_⟩
        rw [e]
        have sub : (S m ∪ f m) ∆ (R ∪ R') ⊆ S m ∆ R ∪ f m ∆ R' := by
          intro x
          simp only [mem_symmDiff, mem_union]
          tauto
        refine ((measure_mono sub).trans
          (measure_union_le _ _)).trans_lt ?_
        exact (ENNReal.add_lt_add s s').trans_eq (ENNReal.add_halves δ)
    obtain ⟨R, g, s⟩ := fin n _ half
    refine ⟨R, g, ((measure_mono (symmDiff_triangle _ (S n) _)).trans
      (measure_union_le _ _)).trans_lt ?_⟩
    have sub : S n ⊆ ⋃ i, f i := iUnion₂_subset fun i _ => subset_iUnion f i
    have d : (⋃ i, f i) ∆ S n = (⋃ i, f i) \ S n := by
      rw [Set.symmDiff_def, sdiff_eq_empty.mpr sub, union_empty]
    rw [d]
    exact (ENNReal.add_lt_add hn s).trans_eq (ENNReal.add_halves ε)

end Arche.Lessons.Next.N14Ergodic.Rectangles
