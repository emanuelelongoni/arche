import Mathlib

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Arche.Lessons.Astra.ProbEvidence3.Twenty

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- At any law P for which the hypothesis is true. -/
def Valid (P : Measure Ω) (p : Ω → ℝ) : Prop :=
  Measurable p ∧ (∀ w, p w ∈ Icc (0:ℝ) 1) ∧
  ∀ u ∈ Icc (0:ℝ) 1, P.real {w | p w ≤ u} ≤ u

def corrected {k : ℕ} (p : Fin k → Ω → ℝ) (w : Ω) : ℝ :=
  min 1 ((k:ℝ) * ⨅ i, p i w)

private lemma independent (p : Fin 20 → Ω → ℝ) (hm : ∀ i, Measurable (p i))
    (hi : iIndepFun p P)
    (hu : ∀ i, HasLaw (p i) (volume.restrict (Icc (0:ℝ) 1)) P) :
    P.real {w | ∀ i, 0.05 < p i w} = 0.95 ^ 20 ∧
    P.real {w | ∃ i, p i w ≤ 0.05} = 1 - 0.95 ^ 20 := by
  have one (i : Fin 20) : P.real (p i ⁻¹' Ioi 0.05) = 0.95 := by
    change P.real {w | 0.05 < p i w} = _
    rw [(hu i).measureReal_eq (p := fun x => 0.05 < x) measurableSet_Ioi,
      measureReal_restrict_apply (show MeasurableSet {x : ℝ | 0.05 < x} from measurableSet_Ioi)]
    have he : {x : ℝ | 0.05 < x} ∩ Icc 0 1 = Ioc 0.05 1 := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
    rw [he, Real.volume_real_Ioc]
    norm_num
  have e : {w | ∀ i, 0.05 < p i w} = ⋂ i ∈ (Finset.univ : Finset (Fin 20)), p i ⁻¹' Ioi 0.05 :=
    by ext; simp
  have all : P.real {w | ∀ i, 0.05 < p i w} = 0.95 ^ 20 := by
    rw [e, measureReal_def, hi.measure_inter_preimage_eq_mul _
      (sets := fun _ => Ioi 0.05) (fun _ _ => measurableSet_Ioi), ENNReal.toReal_prod]
    simp_rw [← measureReal_def, one]
    simp
  have m : MeasurableSet {w | ∀ i, 0.05 < p i w} := by
    rw [e]
    exact MeasurableSet.biInter (Set.to_countable _)
      (fun i _ => (hm i) measurableSet_Ioi)
  have eq : {w | ∃ i, p i w ≤ 0.05} = {w | ∀ i, 0.05 < p i w}ᶜ := by ext; simp
  exact ⟨all, by rw [eq, probReal_compl_eq_one_sub m, all]⟩

omit [IsProbabilityMeasure P] in
private lemma union_bound {k : ℕ} (hk : 0 < k) (p : Fin k → Ω → ℝ)
    (hp : ∀ i, Valid P (p i)) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    P.real {w | ∃ i, p i w ≤ u / k} ≤ u := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : u / k ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 hk'.le, (div_le_iff₀ hk').mpr (by
      rw [one_mul]; exact hu.2.trans (by exact_mod_cast hk))⟩
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, u/k := Finset.sum_le_sum fun i _ => (hp i).2.2 _ h
    _ = u := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul, mul_div_cancel₀ _ hk'.ne']

private lemma valid_correction {k : ℕ} (hk : 0 < k) (p : Fin k → Ω → ℝ)
    (hp : ∀ i, Valid P (p i)) : Valid P (corrected p) := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨measurable_const.min (measurable_const.mul (Measurable.iInf fun i => (hp i).1)),
    fun w => ⟨le_min zero_le_one (mul_nonneg hk'.le (le_ciInf fun i => (hp i).2.1 w |>.1)),
      min_le_left _ _⟩, ?_⟩
  intro u hu
  rcases hu.2.eq_or_lt with rfl | h
  · exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have e : {w | corrected p w ≤ u} = {w | ∃ i, p i w ≤ u / k} := by
    ext w
    simp only [mem_ofPred_eq, corrected, min_le_iff, not_le.mpr h, false_or,
      mul_comm (k:ℝ), ← le_div_iff₀ hk', Finite.ciInf_le_iff]
  rw [e]
  exact union_bound hk p hp u hu

/-- All four parts, including the displayed decimal bounds, and the case
of identical p-values where their uncorrected minimum is valid. -/
theorem twenty (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ p : Fin 20 → Ω → ℝ, (∀ i, Measurable (p i)) → iIndepFun p P →
      (∀ i, HasLaw (p i) (volume.restrict (Icc (0:ℝ) 1)) P) →
      P.real {w | ∀ i, 0.05 < p i w} = 0.95 ^ 20 ∧
      P.real {w | ∃ i, p i w ≤ 0.05} = 1 - 0.95 ^ 20) ∧
    ((0.95:ℝ)^20 ∈ Ioo 0.358 0.359 ∧ (1:ℝ) - 0.95^20 ∈ Ioo 0.64 0.65) ∧
    (∀ (k : ℕ), 0 < k → ∀ p : Fin k → Ω → ℝ, (∀ i, Valid P (p i)) →
      (∀ α ∈ Icc (0:ℝ) 1, P.real {w | ∃ i, p i w ≤ α / k} ≤ α) ∧
      Valid P (corrected p) ∧
      (∀ w, (⨅ i, p i w) = 0.01 → corrected p w = min 1 ((k:ℝ) * 0.01)) ∧
      ((∀ i j, p i = p j) → Valid P (fun w => ⨅ i, p i w))) ∧
    (∀ (p : Fin 20 → Ω → ℝ) (w : Ω), (⨅ i, p i w) = 0.01 → corrected p w = 0.2) := by
  refine ⟨independent, by norm_num [mem_Ioo], ?_, ?_⟩
  · intro k hk p hp
    refine ⟨union_bound hk p hp, valid_correction hk p hp, fun w hw => by rw [corrected, hw], ?_⟩
    intro he
    let j : Fin k := ⟨0,hk⟩
    have : Nonempty (Fin k) := ⟨j⟩
    have hf : (fun w => ⨅ i, p i w) = p j := by
      ext w
      exact le_antisymm (Finite.ciInf_le _ j) (le_ciInf fun i => by rw [he i j])
    rw [hf]
    exact hp j
  · intro p w hw
    rw [corrected, hw]
    norm_num

end Arche.Lessons.Astra.ProbEvidence3.Twenty
