import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Ring
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Median
open ProbabilityTheory MeasureTheory Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {m : ℝ}

def between {n : ℕ} [NeZero n] (X : Fin n → Ω → ℝ) (m : ℝ) : Set Ω :=
  {ω | Finset.univ.inf' Finset.univ_nonempty (fun i => X i ω) ≤ m ∧
    m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)}

lemma coverage {n : ℕ} [NeZero n] (X : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (X i)) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    (left : 1 / 2 ≤ μ.real (Iic m)) (right : 1 / 2 ≤ μ.real (Ici m)) :
    P.real (between X m) = 1 - 2 * (1 / 2 : ℝ) ^ n := by
  have comp : μ.real (Ioi m) = 1 - μ.real (Iic m) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hi : μ.real (Ioi m) = μ.real (Ici m) := measureReal_congr Ioi_ae_eq_Ici
  have halfR : μ.real (Ioi m) = 1 / 2 := by linarith
  have halfL : μ.real (Iio m) = 1 / 2 := by
    rw [measureReal_congr Iio_ae_eq_Iic]
    linarith
  let allIn (B : Set ℝ) := ⋂ i, X i ⁻¹' B
  have event (B : Set ℝ) (h : MeasurableSet B) : MeasurableSet (allIn B) :=
    MeasurableSet.iInter fun i => h.preimage (meas i)
  have side (B : Set ℝ) (h : MeasurableSet B) (hb : μ.real B = 1 / 2) :
      P.real (allIn B) = (1 / 2 : ℝ) ^ n := by
    have e := ind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => B) (fun _ _ => h)
    simp only [Finset.mem_univ, iInter_true] at e
    have eq (i : Fin n) : P (X i ⁻¹' B) = μ B :=
      ((law i).measurePreserving (meas i)).measure_preimage h.nullMeasurableSet
    unfold allIn
    rw [measureReal_def, e, ENNReal.toReal_prod]
    simp only [eq, ← measureReal_def, hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have dis : Disjoint (allIn (Ioi m)) (allIn (Iio m)) := by
    refine disjoint_left.mpr fun ω h k => ?_
    exact lt_asymm (show m < X 0 ω from mem_iInter.mp h 0) (mem_iInter.mp k 0)
  have miss : between X m = (allIn (Ioi m) ∪ allIn (Iio m))ᶜ := by
    ext ω
    simp [between, Finset.inf'_le_iff, Finset.le_sup'_iff, allIn]
  rw [miss, probReal_compl_eq_one_sub ((event _ measurableSet_Ioi).union (event _ measurableSet_Iio)),
    measureReal_union dis (event _ measurableSet_Iio), side _ measurableSet_Ioi halfR,
    side _ measurableSet_Iio halfL, two_mul]

theorem median_between (left : 1 / 2 ≤ μ.real (Iic m)) (right : 1 / 2 ≤ μ.real (Ici m)) :
    (∀ n : ℕ, ∀ [NeZero n], ∀ X : Fin n → Ω → ℝ, (∀ i, Measurable (X i)) →
      (∀ i, HasLaw (X i) μ P) → iIndepFun X P →
      P.real (between X m) = 1 - 2 * (1 / 2 : ℝ) ^ n) ∧
    (∀ X : Fin 2 → Ω → ℝ, (∀ i, Measurable (X i)) → (∀ i, HasLaw (X i) μ P) →
      iIndepFun X P → P.real (between X m) = 1 / 2) ∧
    (∀ X : Fin 4 → Ω → ℝ, (∀ i, Measurable (X i)) → (∀ i, HasLaw (X i) μ P) →
      iIndepFun X P → P.real (between X m) = 7 / 8) ∧
    (∀ X : Fin 5 → Ω → ℝ, (∀ i, Measurable (X i)) → (∀ i, HasLaw (X i) μ P) →
      iIndepFun X P → P.real (between X m) = 15 / 16) := by
  refine ⟨fun _ _ X h l i => coverage X h l i left right, ?_, ?_, ?_⟩ <;>
    intro X h l i <;> rw [coverage X h l i left right] <;> norm_num

end
end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Median
