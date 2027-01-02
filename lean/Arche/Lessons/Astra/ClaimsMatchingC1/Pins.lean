import Arche.Lessons.Astra.ClaimsMatchingC1.Shared

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsMatchingC1.Pins

variable {X : Type*} [MeasurableSpace X] {n : ℕ} (μ : Measure X) [IsFiniteMeasure μ]

structure Division (A : Fin n → Set X) : Prop where
  measurable : ∀ i, MeasurableSet (A i)
  separate : Pairwise (Function.onFun Disjoint A)
  cover : (⋃ i, A i) = Set.univ
  unitArea : ∀ i, μ (A i) = 1

lemma total (C : Set X) (hc : MeasurableSet C) (hu : μ C = 1)
    {B : Fin n → Set X} (b : Division μ B) : ∑ j, μ.real (C ∩ B j) = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (fun j => C ∩ B j)) :=
    fun _ _ h => (b.separate h).mono Set.inter_subset_right Set.inter_subset_right
  rw [← measureReal_iUnion_fintype hd (fun j => hc.inter (b.measurable j)),
    ← Set.inter_iUnion, b.cover, Set.inter_univ, measureReal_def, hu, ENNReal.toReal_one]

theorem pins {A B : Fin n → Set X} (a : Division μ A) (b : Division μ B) :
    ∃ (e : Equiv.Perm (Fin n)) (p : Fin n → X), Function.Injective p ∧
      (∀ i, 0 < μ (A i ∩ B (e i))) ∧
      (∀ i j, p i ∈ A j ↔ i = j) ∧ (∀ i j, p i ∈ B j ↔ e i = j) := by
  obtain ⟨e, he⟩ := Shared.supported (fun i j => μ.real (A i ∩ B j)) 1 one_pos
    (fun _ _ => measureReal_nonneg) (fun i => total μ _ (a.measurable i) (a.unitArea i) b)
    (fun j => by simpa only [Set.inter_comm] using total μ _ (b.measurable j) (b.unitArea j) a)
  have h i := (ENNReal.toReal_pos_iff.mp (he i)).1
  choose p hp using fun i => MeasureTheory.nonempty_of_measure_ne_zero (h i).ne'
  have ha (i j) : p i ∈ A j ↔ i = j := by
    refine ⟨fun hj => by_contra fun ne => Set.disjoint_left.mp (a.separate ne) (hp i).1 hj, ?_⟩
    rintro rfl
    exact (hp i).1
  refine ⟨e,p,fun i j hij => (ha i j).mp (hij.symm ▸ (hp j).1),h,ha,fun i j => ?_⟩
  refine ⟨fun hj => by_contra fun ne => Set.disjoint_left.mp (b.separate ne) (hp i).2 hj, ?_⟩
  rintro rfl
  exact (hp i).2

end Arche.Lessons.Astra.ClaimsMatchingC1.Pins
