import Mathlib

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.FalsePower

def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

lemma half : fair {false} = 2⁻¹ := by simp [fair]

/-- ana.ergodic.false-power.witness. The two-point exchange. -/
theorem exchange :
    IsProbabilityMeasure fair ∧ MeasurePreserving Bool.not fair fair ∧
    (∀ A : Set Bool, Bool.not ⁻¹' A = A → fair A = 0 ∨ fair A = 1) ∧
    Bool.not^[2] = id ∧ ∃ A : Set Bool, MeasurableSet A ∧
      Bool.not^[2] ⁻¹' A = A ∧ fair A = 2⁻¹ ∧ fair A ≠ 0 ∧ fair A ≠ 1 := by
  have hp : IsProbabilityMeasure fair := by
    constructor
    simp [fair]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  have hm : Measurable Bool.not := measurable_of_finite _
  have ht : MeasurePreserving Bool.not fair fair := by
    refine ⟨hm, ?_⟩
    rw [fair, Measure.map_smul, Measure.map_add _ _ hm,
      Measure.map_dirac, Measure.map_dirac, add_comm]
    rfl
    exact hm.aemeasurable
  have hi (A : Set Bool) (h : Bool.not ⁻¹' A = A) : A = ∅ ∨ A = univ := by
    have e : true ∈ A ↔ false ∈ A := Set.ext_iff.mp h false
    by_cases b : false ∈ A
    · right
      ext x
      cases x <;> simp [b, e]
    · left
      ext x
      cases x <;> simp [b, e]
  have sq : Bool.not^[2] = id := by funext x; cases x <;> rfl
  refine ⟨hp, ht, ?_, sq, {false}, measurableSet_singleton _, by rw [sq]; rfl,
    half, by rw [half]; simp, ?_⟩
  · intro A h
    rcases hi A h with rfl | rfl
    · exact Or.inl (measure_empty)
    · exact Or.inr hp.measure_univ
  · rw [half]
    exact ne_of_lt (ENNReal.inv_lt_one.mpr (by norm_num))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

def Mix (T : X → X) (μ : Measure X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n => μ.real (T^[n] ⁻¹' A ∩ B)) atTop (𝓝 (μ.real A * μ.real B))

lemma zeroOne (h : Mix T μ) (A : Set X) (ha : MeasurableSet A) (hi : T ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 := by
  have t := h A A ha ha
  have e (n : ℕ) : T^[n] ⁻¹' A = A := by rw [preimage_iterate_eq, iterate_fixed hi]
  simp only [e, inter_self] at t
  have eq : μ.real A = μ.real A * μ.real A := tendsto_nhds_unique tendsto_const_nhds t
  have d : μ.real A * (μ.real A - 1) = 0 := by linarith
  rcases mul_eq_zero.mp d with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp h1))

/-- ana.ergodic.false-power.witness. Mixing passes to every positive power. -/
theorem powers (ht : MeasurePreserving T μ μ) (h : Mix T μ) (k : ℕ) (hk : 0 < k) :
    MeasurePreserving T^[k] μ μ ∧ Mix T^[k] μ ∧
    ∀ A : Set X, MeasurableSet A → T^[k] ⁻¹' A = A → μ A = 0 ∨ μ A = 1 := by
  have cofinal : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have mix : Mix T^[k] μ := by
    intro A B ha hb
    simpa only [comp_def, iterate_mul] using (h A B ha hb).comp cofinal
  exact ⟨ht.iterate k, mix, zeroOne mix⟩
end Arche.Lessons.Ergodic.FalsePower
