import Mathlib
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Proof
noncomputable section

def fractions : Measure ℝ := (count : Measure ℚ).map (Rat.cast : ℚ → ℝ)

theorem infiniteValues :
    (∀ a b : ℝ, a < b → fractions (Ico a b) = ∞ ∧
      (2 • fractions) (Ico a b) = ∞) ∧
    (∀ q : ℚ, fractions {(q : ℝ)} = 1 ∧ (2 • fractions) {(q : ℝ)} = 2) ∧
    fractions ≠ 2 • fractions ∧
    ∀ μ ν : Measure ℝ, (∀ a b, a < b → μ (Ico a b) ≠ ∞) →
      (∀ a b, a < b → μ (Ico a b) = ν (Ico a b)) → μ = ν := by
  have singleton (q : ℚ) : fractions {(q : ℝ)} = 1 ∧ (2 • fractions) {(q : ℝ)} = 2 := by
    have hs : fractions {(q : ℝ)} = 1 := by
      rw [fractions, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have he : (Rat.cast : ℚ → ℝ) ⁻¹' {(q : ℝ)} = {q} := by ext; simp
      rw [he, count_singleton]
    exact ⟨hs, by simp [two_smul, hs, one_add_one_eq_two]⟩
  refine ⟨?_, singleton, ?_, fun μ ν hf he => μ.ext_of_Ico' ν hf he⟩
  · intro a b hab
    obtain ⟨p,hp,hpb⟩ := exists_rat_btwn hab
    obtain ⟨q,hpq,hq⟩ := exists_rat_btwn hpb
    have h : fractions (Ico a b) = ∞ := by
      rw [fractions, Measure.map_apply (measurable_of_countable _) measurableSet_Ico]
      apply count_apply_infinite
      refine (Ioo_infinite (show p < q by exact_mod_cast hpq)).mono ?_
      intro x hx
      exact ⟨hp.le.trans (by exact_mod_cast hx.1.le), lt_trans (by exact_mod_cast hx.2) hq⟩
    exact ⟨h, by simp [two_smul, h]⟩
  · intro h
    obtain ⟨a,b⟩ := singleton 0
    rw [h,b] at a
    norm_num at a

abbrev X := Fin 4
def A : Set X := {0,1}
def B : Set X := {1,2}
def even : Measure X := ENNReal.ofReal (1/4) • (dirac 0 + dirac 1 + dirac 2 + dirac 3)
def alternate : Measure X := ENNReal.ofReal (1/2) • (dirac 1 + dirac 3)

private lemma generates : MeasurableSpace.generateFrom {A,B} = (inferInstance : MeasurableSpace X) := by
  have hall (s : Set X) : MeasurableSet s := (to_countable s).measurableSet
  let m := MeasurableSpace.generateFrom {A,B}
  have ha : MeasurableSet[m] A := MeasurableSpace.measurableSet_generateFrom (by simp)
  have hb : MeasurableSet[m] B := MeasurableSpace.measurableSet_generateFrom (by simp)
  have h (i : X) : MeasurableSet[m] {i} := by
    fin_cases i
    · change MeasurableSet[m] {(0 : X)}
      rw [show ({(0:X)} : Set X) = A \ B by ext j; simp [A, B]; fin_cases j <;> decide]
      exact ha.diff hb
    · change MeasurableSet[m] {(1 : X)}
      rw [show ({(1:X)} : Set X) = A ∩ B by ext j; simp [A, B]; fin_cases j <;> decide]
      exact ha.inter hb
    · change MeasurableSet[m] {(2 : X)}
      rw [show ({(2:X)} : Set X) = B \ A by ext j; simp [A, B]; fin_cases j <;> decide]
      exact hb.diff ha
    · change MeasurableSet[m] {(3 : X)}
      rw [show ({(3:X)} : Set X) = (A ∪ B)ᶜ by ext j; simp [A, B]; fin_cases j <;> decide]
      exact (ha.union hb).compl
  refine MeasurableSpace.ext fun s => ⟨fun _ => hall s, fun _ => ?_⟩
  let : MeasurableSpace X := m
  let : MeasurableSingletonClass X := ⟨h⟩
  exact (Set.to_countable s).measurableSet

def agree {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y) (s : Set Y) : Prop :=
  MeasurableSet s ∧ μ s = ν s

theorem tooShortAProof :
    (∀ {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ univ = ν univ → ∀ s, agree μ ν s → agree μ ν sᶜ) ∧
    (∀ {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y) (s : ℕ → Set Y), Monotone s →
      (∀ n, agree μ ν (s n)) → agree μ ν (⋃ n, s n)) ∧
    MeasurableSpace.generateFrom {A,B} = (inferInstance : MeasurableSpace X) ∧
    even univ = 1 ∧ alternate univ = 1 ∧
    agree even alternate A ∧ agree even alternate B ∧
    even (A ∪ B) = ENNReal.ofReal (3/4) ∧ alternate (A ∪ B) = ENNReal.ofReal (1/2) ∧
    ¬ agree even alternate (A ∪ B) := by
  have e : even (A ∪ B) = ENNReal.ofReal (3/4) := by
    norm_num [even, A, B, dirac_apply, Set.indicator]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have a : alternate (A ∪ B) = ENNReal.ofReal (1/2) := by
    norm_num [alternate, A, B, dirac_apply, Set.indicator]
  refine ⟨?_, ?_, generates, ?_, ?_, ⟨(to_countable _).measurableSet, ?_⟩,
    ⟨(to_countable _).measurableSet, ?_⟩, e, a, ?_⟩
  · intro Y _ μ ν _ _ hu s hs
    exact ⟨hs.1.compl, by rw [measure_compl hs.1 (measure_ne_top _ _),
      measure_compl hs.1 (measure_ne_top _ _), hu, hs.2]⟩
  · intro Y _ μ ν s hm h
    refine ⟨MeasurableSet.iUnion fun n => (h n).1, ?_⟩
    rw [hm.measure_iUnion, hm.measure_iUnion]
    exact iSup_congr fun n => (h n).2
  · norm_num [even]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  · norm_num [alternate]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  · norm_num [even, alternate, A, dirac_apply, Set.indicator]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  · norm_num [even, alternate, B, dirac_apply, Set.indicator]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  · intro h
    have he := h.2
    rw [e, a] at he
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 3/4) |>.mpr
      (by norm_num : (1:ℝ)/2 < 3/4)).ne' he

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Proof
