import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Shared
import Arche.Lessons.Contractions.ArzelaAscoli

/-! Step 2. A single diagonal subsequence, with finite additivity before and after the limit. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Masses

open Set MeasureTheory Filter Topology Shared Arche.Lessons.Contractions
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The nonempty pieces have unique parents even if their limiting mass is zero. -/
lemma uniqueParent (P : Grid X) (n : ℕ) {A A' B : Set X} (b : B ∈ P.cells (n+1))
    (a : A ∈ P.cells n) (a' : A' ∈ P.cells n) (h : B ⊆ A) (h' : B ⊆ A') :
    A = A' := by
  obtain ⟨x,hx⟩ := P.live _ _ b
  exact (P.split n).unique _ a _ a' x (h hx) (h' hx)

lemma childCover (P : Grid X) (n : ℕ) (A : Set X) (a : A ∈ P.cells n) :
    Split (children P n A) A id := by
  refine ⟨fun B b => (P.split _).meas B (Finset.mem_filter.mp b).1,
    fun _ b => (Finset.mem_filter.mp b).2,?_,fun B b C c =>
      (P.split _).unique B (Finset.mem_filter.mp b).1 C (Finset.mem_filter.mp c).1⟩
  intro x hx
  obtain ⟨B,b,h⟩ := (P.split (n+1)).cover x (mem_univ _)
  obtain ⟨A',a',sub⟩ := P.refines n B b
  have e := (P.split n).unique A' a' A a x (sub h) hx
  exact ⟨B,Finset.mem_filter.mpr ⟨b,e ▸ sub⟩,h⟩

omit [MetricSpace X] in
lemma finiteSum {s : Finset (Set X)} {D : Set X}
    (h : Split s D id) (μ : Measure X) [IsFiniteMeasure μ] :
    ∑ A ∈ s, μ.real A = μ.real D := by
  have e : (⋃ A ∈ s, A) = D := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨by rintro ⟨A,a,hx⟩; exact h.inside _ a hx,h.cover x⟩
  rw [← e]
  exact (measureReal_biUnion_finset (μ := μ) (s := s) (f := id)
    (fun A a B b d => disjoint_left.mpr fun x hx hy => d (h.unique A a B b x hx hy))
      h.meas).symm

/-- Count cells as sets, giving a repeated piece the very same limiting weight.
The imported diagonal lemma successively extracts on [0,1] and takes row i at i. -/
theorem extract [Nonempty X] (P : Grid X) (μ : ℕ → Measure X)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ (k : ℕ → ℕ) (p : Set X → ℝ), StrictMono k ∧ Weights P p ∧
      ∀ n, ∀ A ∈ P.cells n, Tendsto (fun i => (μ (k i)).real A) atTop (𝓝 (p A)) := by
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  have ct := Set.countable_iUnion (fun n => (P.cells n).countable_toSet)
  obtain ⟨D,d,_⟩ := (P.split 0).cover (Classical.arbitrary X) (mem_univ _)
  obtain ⟨s,hs⟩ := ct.exists_eq_range ⟨D,mem_iUnion.mpr ⟨0,d⟩⟩
  obtain ⟨k,hk,h⟩ := ArzelaAscoli.diagonal (fun i A => (μ i).real A) s
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  let p := fun A => limsup (fun i => (μ (k i)).real A) atTop
  have cv (n) (A) (a : A ∈ P.cells n) :
      Tendsto (fun i => (μ (k i)).real A) atTop (𝓝 (p A)) := by
    have mem : A ∈ range s := hs ▸ mem_iUnion.mpr ⟨n,a⟩
    obtain ⟨m,rfl⟩ := mem
    obtain ⟨v,hv⟩ := h m
    unfold p
    rw [hv.limsup_eq]
    exact hv
  have sums (n) (T : Finset (Set X)) (sub : T ⊆ P.cells n) (A : Set X) (cover : Split T A id) :
      Tendsto (fun i => (μ (k i)).real A) atTop (𝓝 (∑ B ∈ T, p B)) := by
    refine (tendsto_finsetSum (f := fun B i => (μ (k i)).real B) T
      (fun B b => cv n B (sub b))).congr (fun i => finiteSum cover _)
  refine ⟨k,p,hk,⟨fun n A a => ge_of_tendsto' (cv n A a) (fun _ => measureReal_nonneg),
    fun n => ?_,fun n A a => ?_⟩,cv⟩
  · have u := sums n _ (Finset.Subset.refl _) _ (P.split n)
    simp only [probReal_univ] at u
    exact tendsto_nhds_unique u tendsto_const_nhds
  · exact tendsto_nhds_unique
      (sums (n+1) _ (Finset.filter_subset _ _) A (childCover P n A a)) (cv n A a)

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Masses
