import Mathlib

open MeasureTheory ProbabilityTheory MeasurableSpace Set
namespace Arche.Lessons.LimitTheorems.ZeroOne

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def cylinders (m : ℕ → MeasurableSpace Ω) (S : Set ℕ) :=
  piiUnionInter (fun i => {B | MeasurableSet[m i] B}) S

private lemma extendRight {m : ℕ → MeasurableSpace Ω} (hm : ∀ i, m i ≤ M)
    {B : Set Ω} (hb : MeasurableSet B) {S : Set ℕ}
    (h : IndepSets {B} (cylinders m S) μ) {A : Set Ω}
    (ha : MeasurableSet[⨆ i ∈ S, m i] A) : IndepSets {B} {A} μ := by
  have hp : IsPiSystem (cylinders m S) :=
    isPiSystem_piiUnionInter _ (fun i => @isPiSystem_measurableSet Ω (m i)) S
  have hle : (⨆ i ∈ S, m i) ≤ M := iSup₂_le fun i _ => hm i
  have hgen : (⨆ i ∈ S, m i) = generateFrom (cylinders m S) :=
    (generateFrom_piiUnionInter_measurableSet m S).symm
  have hi := h.indep (generateFrom_le (by simpa using hb) : generateFrom {B} ≤ M)
    hle (by intro x hx y hy _; simp only [mem_singleton_iff] at *; rw [hx, hy, inter_self]) hp rfl hgen
  exact indepSets_singleton_iff.mpr
    (hi.indepSet_of_measurableSet (measurableSet_generateFrom (by simp : B ∈ ({B} : Set (Set Ω)))) ha).measure_inter_eq_mul

/-- prob.limits.zero-one.proof. Use the coordinate σ-fields of the independent variables. -/
theorem tailEvent {m : ℕ → MeasurableSpace Ω} (hm : ∀ i, m i ≤ M)
    (hi : iIndep m μ) {A : Set Ω} (ha : ∀ n : ℕ, MeasurableSet[⨆ i ∈ Ici n, m i] A) :
    μ A = 0 ∨ μ A = 1 := by
  have hall : MeasurableSet[⨆ i ∈ (univ : Set ℕ), m i] A :=
    (show (⨆ i ∈ Ici 0, m i) ≤ (⨆ i ∈ (univ : Set ℕ), m i) from
      iSup₂_le fun i _ => le_iSup₂ (f := fun i (_ : i ∈ (univ : Set ℕ)) => m i) i (mem_univ i)) _ (ha 0)
  have hM : (⨆ i ∈ (univ : Set ℕ), m i) ≤ M := iSup₂_le fun i _ => hm i
  have first : IndepSets (cylinders m univ) {A} μ := by
    apply indepSets_iff_singleton_indepSets.mpr
    intro B hB
    have hb := hM B (measurableSet_iSup_of_mem_piiUnionInter m univ B hB)
    obtain ⟨t, _, f, hf, he⟩ := hB
    let n := t.sup id + 1
    have ht : (↑t : Set ℕ) ⊆ Iio n := fun i h =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (show i ∈ t from h))
    have dis : Disjoint (Iio n) (Ici n) := disjoint_left.mpr fun _ h k => Nat.not_lt_of_ge k h
    have hc := indepSets_piiUnionInter_of_disjoint hi.iIndepSets' dis
    exact extendRight hm hb (indepSets_iff_singleton_indepSets.mp hc B ⟨t, ht, f, hf, he⟩) (ha n)
  have self := extendRight hm (hM A hall) first.symm hall
  have eq := indepSets_singleton_iff.mp self
  rw [inter_self] at eq
  have e := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_mul] at e
  have z : (μ A).toReal * ((μ A).toReal - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp z with hz | ho
  · left
    simpa [ENNReal.ofReal_toReal (measure_ne_top μ A)] using congrArg ENNReal.ofReal hz
  · right
    simpa [ENNReal.ofReal_toReal (measure_ne_top μ A)] using congrArg ENNReal.ofReal (sub_eq_zero.mp ho)

end Arche.Lessons.LimitTheorems.ZeroOne
