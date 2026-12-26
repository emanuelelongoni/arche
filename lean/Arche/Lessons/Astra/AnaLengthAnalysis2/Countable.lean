import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.AnaLengthAnalysis2.Countable
open Set MeasureTheory
open scoped ENNReal

/-- List the components at rational points. Deleting repetitions leaves
the first occurrence of each component unchanged and the others empty. -/
theorem cheap {s : Set ℝ} {b : ℝ≥0∞} (h : volume s < b) :
    ∃ U : ℕ → Set ℝ, (∀ n, Convex ℝ (U n)) ∧ (∀ n, IsOpen (U n)) ∧
      s ⊆ ⋃ n, U n ∧ (∑' n, volume (U n)) < b := by
  obtain ⟨O,hs,ho,hb⟩ := s.exists_isOpen_lt_of_lt b h
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let V := fun n => connectedComponentIn O (q n : ℝ)
  have cover : ⋃ n, V n = O := by
    refine Subset.antisymm (iUnion_subset fun _ => connectedComponentIn_subset _ _) ?_
    intro x hx
    have H := mem_connectedComponentIn hx
    obtain ⟨a,c,ac,sub⟩ := ho.connectedComponentIn.exists_Ioo_subset ⟨x,H⟩
    obtain ⟨r,ar,rc⟩ := exists_rat_btwn ac
    obtain ⟨n,rfl⟩ := hq r
    rw [connectedComponentIn_eq (sub ⟨ar,rc⟩)] at H
    exact mem_iUnion.mpr ⟨n,H⟩
  have shape (n : ℕ) : Convex ℝ (disjointed V n) ∧ IsOpen (disjointed V n) := by
    rcases (disjointed V n).eq_empty_or_nonempty with h0 | ⟨x,hx⟩
    · rw [h0]
      exact ⟨convex_empty, isOpen_empty⟩
    have eq : disjointed V n = V n := by
      apply disjointed_eq_self
      intro j hj
      apply Set.disjoint_left.mpr
      intro y hy hn
      have E : V n = V j := (connectedComponentIn_eq hn).trans (connectedComponentIn_eq hy).symm
      have H : x ∈ V j := E ▸ (disjointed_subset V n hx)
      exact hx.2 ((Finset.le_sup (f := V) (Finset.mem_Iio.mpr hj) : V j ≤ _) H)
    rw [eq]
    exact ⟨isPreconnected_connectedComponentIn.convex,ho.connectedComponentIn⟩
  refine ⟨disjointed V,fun n => (shape n).1,fun n => (shape n).2,?_,?_⟩
  · rwa [iUnion_disjointed,cover]
  · rwa [← measure_iUnion (disjoint_disjointed V) (fun n => (shape n).2.measurableSet),
      iUnion_disjointed,cover]

/-- Countable covers by intervals with any choices of endpoints. -/
def cost (s : Set ℝ) : ℝ≥0∞ :=
  ⨅ U : ℕ → Set ℝ, ⨅ (_ : ∀ n, Convex ℝ (U n)), ⨅ (_ : s ⊆ ⋃ n, U n), ∑' n, volume (U n)

theorem cost_eq (s : Set ℝ) : cost s = volume s := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨U,hU,_,hs,lt⟩ := cheap h
    exact lt.not_ge (iInf_le_of_le U (iInf_le_of_le hU (iInf_le _ hs)))
  · exact le_iInf fun U => le_iInf fun _ => le_iInf fun hs =>
      (measure_mono hs).trans (measure_iUnion_le U)

theorem cost_add {s t : Set ℝ} (hd : Disjoint s t) (ht : NullMeasurableSet t volume) :
    cost (s ∪ t) = cost s + cost t := by
  simp only [cost_eq]
  exact measure_union₀ ht hd.aedisjoint

theorem cost_iUnion {s : ℕ → Set ℝ} (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hm : ∀ i, NullMeasurableSet (s i) volume) :
    cost (⋃ i, s i) = ∑' i, cost (s i) := by
  simp only [cost_eq]
  exact measure_iUnion₀ (fun _ _ h => (hd h).aedisjoint) hm

end Arche.Lessons.Astra.AnaLengthAnalysis2.Countable
