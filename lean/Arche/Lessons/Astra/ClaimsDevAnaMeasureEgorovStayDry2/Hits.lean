import Arche.Lessons.MeasureTheory.BorelCantelli
open MeasureTheory Set Filter
open scoped ENNReal
open Arche.Lessons.MeasureTheory.BorelCantelli
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Hits

theorem infiniteSum :
    let P := (volume : Measure ℝ).restrict (Icc 0 1)
    (∀ n, events n ⊆ Icc (0:ℝ) 1) ∧
    (∀ n, P.real (events n) = 1 / (↑(n+1 : ℕ) : ℝ)) ∧
    (¬ Summable fun n => P.real (events n)) ∧ often events = {0} ∧
    ¬ ∃ B ⊆ often events, 0 < volume B := by
  intro P
  obtain ⟨_,s,d,e,_⟩ := nestedIntervals
  refine ⟨fun n => ?_,s,d,e,?_⟩
  · apply Icc_subset_Icc le_rfl
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  · rintro ⟨B,h,pos⟩
    exact pos.ne' (measure_mono_null h (by rw [e]; simp))

def sure (l : ℕ → ℝ) : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n) ∧ A n ⊆ Icc 0 1 ∧
    volume (A n) = ENNReal.ofReal (l (n+1))) → volume (often A) = 0

lemma yes {l : ℕ → ℝ} (h : Summable l) : sure l := by
  intro A ha
  apply finiteSum
  simp_rw [fun n => (ha n).2.2]
  exact ENNReal.tsum_ofReal_ne_top ((summable_nat_add_iff 1).mpr h)

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Hits
