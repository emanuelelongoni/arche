import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Poll

open Set MeasureTheory ProbabilityTheory

theorem nothing_happened :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (good : Fin 60 → Set Ω), (∀ i, MeasurableSet (good i)) → iIndepSet good P →
      ∀ θ : ℝ, (∀ i, P.real (good i)ᶜ = θ) →
      P.real (⋂ i, good i) = (1-θ)^60) ∧
    (1 - 1/100 : ℝ)^60 > 0.05 ∧ (1 - 1/30 : ℝ)^60 > 0.05 ∧
    (1 - 1/20 : ℝ)^60 ≤ 0.05 ∧ (1 - 1/10 : ℝ)^60 ≤ 0.05 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro Ω _ P _ good hm hi θ h
  have hg (i) : P.real (good i) = 1 - θ := by
    rw [← h i, probReal_compl_eq_one_sub (hm i), sub_sub_cancel]
  have hh := (iIndepSet_iff_meas_biInter hm).mp hi Finset.univ
  simp only [Finset.mem_univ, iInter_true] at hh
  rw [measureReal_def, hh, ENNReal.toReal_prod]
  simp [← measureReal_def, hg]

/-- Ask a single voter. On yes, report [41,45] one time in twenty.
Otherwise give the full range. The estimate is the interval midpoint. -/
def mass (p : ℚ) (event : Bool → Prop) [DecidablePred event] : ℚ :=
  (if event true then p/2000 else 0) + (if event false then 1-p/2000 else 0)

def covers (short : Bool) (p : ℚ) : Prop :=
  if short then 41 ≤ p ∧ p ≤ 45 else 0 ≤ p ∧ p ≤ 100

instance (short : Bool) (p : ℚ) : Decidable (covers short p) := by
  unfold covers
  exact inferInstance

def estimate (short : Bool) : ℚ := if short then 43 else 50

def level95 {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω)
    (C : Ω → Set ℝ) : Prop :=
  ∀ p ∈ Icc (0 : ℝ) 100, MeasurableSet {x | p ∈ C x} ∧
    0.95 ≤ (P p).real {x | p ∈ C x}

theorem newspaper :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω) (C : Ω → Set ℝ),
      level95 P C → ∀ p ∈ Icc (0 : ℝ) 100, 0.95 ≤ (P p).real {x | p ∈ C x}) ∧
    (∀ p : ℚ, p ∈ Icc (0 : ℚ) 100 →
      0 ≤ p/2000 ∧ p/2000 ≤ 1 ∧
      0.95 ≤ mass p (fun b => covers b p)) ∧
    {p | covers true p} = Icc 41 45 ∧ mass 40 (fun b => b = true) > 0 ∧
    ¬ covers true 40 ∧ mass 40 (fun _ => 41 ≤ (40 : ℚ) ∧ (40 : ℚ) ≤ 45) ≠ 0.95 ∧
    (∀ answer : ℚ, answer = 0 ∨ answer = 100 → answer ∉ Icc (41 : ℚ) 45) ∧
    mass 40 (fun b => 41 ≤ estimate b ∧ estimate b ≤ 45) ≠ 0.95 := by
  refine ⟨fun _ _ _ _ h p hp => (h p hp).2, ?_, rfl, by norm_num [mass], by norm_num [covers], by norm_num [mass],
    ?_, by norm_num [mass, estimate]⟩
  · intro p hp
    obtain ⟨l,u⟩ := hp
    simp [mass, covers, l, u]
    split_ifs <;> constructor <;> first | linarith | constructor <;> linarith
  · rintro a (rfl | rfl) <;> norm_num

end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Poll
