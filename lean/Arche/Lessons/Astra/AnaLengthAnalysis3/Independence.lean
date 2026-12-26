import Arche.Lessons.MeasureTheory.Generator

open Set MeasureTheory MeasurableSpace
open scoped ENNReal

namespace Arche.Lessons.Astra.AnaLengthAnalysis3.Independence
variable {X : Type*} [m : MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
  {E F : Set (Set X)}

private theorem fixed (mE : ∀ A ∈ E, MeasurableSet A) (u : univ ∈ E)
    (i : ∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E) (D : Set X)
    (h : ∀ A ∈ E, P (A ∩ D) = P A * P D)
    (A) (hA : MeasurableSet[generateFrom E] A) : P (A ∩ D) = P A * P D := by
  have sub : generateFrom E ≤ m := generateFrom_le mE
  have : IsFiniteMeasure (P D • P) := by
    constructor
    simp [measure_lt_top]
  have equal := Arche.Lessons.MeasureTheory.Generator.uniqueness (m := generateFrom E)
    rfl u i ((P.restrict D).trim sub) ((P D • P).trim sub) (by
      intro B hB
      have mb := measurableSet_generateFrom hB
      rw [trim_measurableSet_eq sub mb, trim_measurableSet_eq sub mb,
        Measure.restrict_apply (mE _ hB), smul_apply, smul_eq_mul, mul_comm, h _ hB])
  have e := congrArg (fun μ : @Measure X (generateFrom E) => μ A) equal
  simpa only [trim_measurableSet_eq sub hA, Measure.restrict_apply (sub _ hA),
    smul_apply, smul_eq_mul, mul_comm (P D)] using e

theorem independent (mE : ∀ A ∈ E, MeasurableSet A) (mF : ∀ B ∈ F, MeasurableSet B)
    (uE : univ ∈ E) (uF : univ ∈ F)
    (iE : ∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E) (iF : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (h : ∀ A ∈ E, ∀ B ∈ F, P (A ∩ B) = P A * P B) :
    ∀ A, MeasurableSet[generateFrom E] A → ∀ B, MeasurableSet[generateFrom F] B →
      P (A ∩ B) = P A * P B := by
  intro A hA B hB
  rw [inter_comm, mul_comm]
  refine fixed P mF uF iF A ?_ B hB
  intro D hD
  rw [inter_comm, mul_comm]
  exact fixed P mE uE iE D (fun C hC => h C hC D hD) _ hA

end Arche.Lessons.Astra.AnaLengthAnalysis3.Independence
