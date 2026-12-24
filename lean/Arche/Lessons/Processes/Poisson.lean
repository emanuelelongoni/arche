import Arche.Lessons.Processes.Shared
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
The Poisson process of `prob.processes.poisson`: `N_t = |{n ≥ 1 : Sₙ ≤ t}|` for independent
exponential waiting times. Here are the definitions, the law of the sequence of all waiting times,
and the property (a) of `prob.processes.increments`. The time is a number in `ℝ≥0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.Poisson
open Shared
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ≥0}

/-- `T₁, T₂, …` are independent exponential variables with the rate `r`. -/
structure Waiting (P : Measure Ω) (r : ℝ≥0) (T : ℕ → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (T i)
  law : ∀ i, P.map (T i) = expMeasure r
  indep : iIndepFun T P

/-- `N` is a Poisson process with the rate `r`: almost surely it counts the arrivals after
independent exponential waiting times. -/
def IsPoisson (P : Measure Ω) (r : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) : Prop :=
  ∃ T, Waiting P r T ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N t ω = count (fun i => T i ω) t

/-- The property (a): for `0 = t₀ < t₁ < ⋯ < t_m` the increments are independent and have Poisson
distributions with the means `r (t_j - t_{j-1})`. -/
def Increments (P : Measure Ω) (r : ℝ≥0) (M : ℝ≥0 → Ω → ℕ) : Prop :=
  ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
    iIndepFun (fun (j : Fin m) ω => M (t j.succ) ω - M (t j.castSucc) ω) P ∧
    ∀ j : Fin m, P.map (fun ω => M (t j.succ) ω - M (t j.castSucc) ω) =
      poissonMeasure (r * (t j.succ - t j.castSucc))

/-! ### Exponential variables -/

/-- `P(T > t) = e^{-rt}` for the exponential distribution. -/
lemma exp_tail (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have c := cdf_expMeasure_eq (NNReal.coe_pos.mpr hr) t
  rw [ite_eq_left ht, cdf_eq_real] at c
  rw [← compl_Iic, ← ofReal_measureReal, probReal_compl_eq_one_sub measurableSet_Iic, c]
  congr 1; ring

/-- These tails determine the distribution, as in the definition of the text. -/
lemma exp_iff (hr : 0 < r) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ν = expMeasure r ↔ ∀ t, 0 ≤ t → ν (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
  refine ⟨fun e t ht => e ▸ exp_tail hr ht, fun h => ?_⟩
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  suffices H : ∀ t, ν (Ioi t) = expMeasure r (Ioi t) by
    refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun t => ?_)
    rw [cdf_eq_real, cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, measureReal_def, H]
  intro t
  rcases le_total 0 t with ht | ht
  · rw [h t ht, exp_tail hr ht]
  · have full (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
        (h : ∀ t, 0 ≤ t → ρ (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t)))) : ρ (Ioi t) = 1 := by
      refine le_antisymm prob_le_one ?_
      calc 1 = ρ (Ioi 0) := by rw [h 0 le_rfl]; simp
        _ ≤ _ := measure_mono (Ioi_subset_Ioi ht)
    rw [full ν h, full _ fun t ht => exp_tail hr ht]

lemma measurable_expPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-! ### The sequence of all waiting times -/

/-- The law of the sequence of the waiting times. -/
def seqLaw (r : ℝ≥0) : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure r

lemma prob_exp (hr : 0 < r) : IsProbabilityMeasure (expMeasure r) :=
  isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)

lemma prob_seq (hr : 0 < r) : IsProbabilityMeasure (seqLaw r) := by
  have := prob_exp hr
  unfold seqLaw; infer_instance

/-- The coordinates of a sequence with this law are such waiting times. -/
lemma waiting_seq (hr : 0 < r) : Waiting (seqLaw r) r fun i x => x i := by
  have := prob_exp hr
  exact ⟨fun i => measurable_pi_apply i, fun i => Measure.infinitePi_map_eval _ i,
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id⟩

namespace Waiting
variable {T : ℕ → Ω → ℝ}

lemma measurable (h : Waiting P r T) : Measurable fun ω i => T i ω := measurable_pi_iff.mpr h.meas

lemma map_eq (h : Waiting P r T) : P.map (fun ω i => T i ω) = seqLaw r := by
  have := h.indep.isProbabilityMeasure
  rw [h.indep.map_fun_eq_infinitePi_map h.meas]
  simp only [h.law, seqLaw]

lemma of_map_eq [IsProbabilityMeasure P] (hr : 0 < r) (hT : ∀ i, Measurable (T i))
    (h : P.map (fun ω i => T i ω) = seqLaw r) : Waiting P r T := by
  have := prob_exp hr
  have law (i : ℕ) : P.map (T i) = expMeasure r := by
    rw [← (waiting_seq hr).law i, ← h, Measure.map_map (measurable_pi_apply i)
      (measurable_pi_iff.mpr hT)]
    rfl
  exact ⟨hT, law, (iIndepFun_iff_map_fun_eq_infinitePi_map hT).mpr (by simp only [law, h, seqLaw])⟩

/-- Exponential waiting times are almost surely positive. -/
lemma times (hr : 0 < r) (h : Waiting P r T) : Times P T where
  meas := h.meas
  pos i := by
    have := h.indep.isProbabilityMeasure
    have e : P (T i ⁻¹' Ioi 0) = 1 := by
      rw [← Measure.map_apply (h.meas i) measurableSet_Ioi, h.law, exp_tail hr le_rfl]; simp
    exact (prob_compl_eq_zero_iff (h.meas i measurableSet_Ioi)).mpr e
  ident i := ⟨(h.meas i).aemeasurable, (h.meas 0).aemeasurable, by rw [h.law, h.law]⟩
  indep := h.indep

/-- Almost surely all waiting times are positive and `Sₙ → ∞`. -/
lemma good (hr : 0 < r) (h : Waiting P r T) : ∀ᵐ ω ∂P, Good fun i => T i ω := (h.times hr).good

end Waiting

lemma good_seq (hr : 0 < r) : ∀ᵐ x ∂seqLaw r, Good x := (waiting_seq hr).good hr

/-- A first waiting time followed by a sequence of waiting times. -/
def cons (z : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => z.1
  | i + 1 => z.2 i

/-- The first waiting time is independent of the sequence of the later ones. -/
lemma cons_law (hr : 0 < r) :
    Measurable cons ∧ ((expMeasure r).prod (seqLaw r)).map cons = seqLaw r := by
  have := prob_exp hr
  exact split_one _ (f := cons) (a := 0) (b := Nat.succ) Nat.succ_injective
    (fun k => (Nat.succ_ne_zero k).symm) (fun i => by cases i <;> simp) (fun _ => rfl)
    fun _ _ => rfl

lemma arrival_cons (z : ℝ × (ℕ → ℝ)) (n : ℕ) :
    arrival (cons z) (n + 1) = z.1 + arrival z.2 n := by
  rw [arrival, Finset.sum_range_succ']; exact add_comm _ _

/-! ### The property (a) through the joint distribution -/

/-- Independence with given distributions is an equation for the joint distribution. -/
lemma indep_iff [IsProbabilityMeasure P] {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] :
    (iIndepFun X P ∧ ∀ i, P.map (X i) = ν i) ↔ P.map (fun ω i => X i ω) = Measure.pi ν := by
  rw [iIndepFun_iff_map_fun_eq_pi_map hX]
  constructor
  · rintro ⟨h, e⟩; rw [h]; simp only [e]
  · intro h
    have e (i : ι) : P.map (X i) = ν i := by
      rw [← (measurePreserving_eval ν i).map_eq, ← h, AEMeasurable.map_map_of_aemeasurable]
      · rfl
      · exact (measurable_pi_apply i).aemeasurable
      · exact aemeasurable_pi_iff.mpr hX
    exact ⟨by simp only [e, h], e⟩

/-- It is enough to know the probabilities of the single values of the increments. -/
lemma indep_of_values [IsProbabilityMeasure P] {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] {X : ι → Ω → E}
    (hX : ∀ i, Measurable (X i)) (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ k : ι → E, P {ω | ∀ i, X i ω = k i} = ∏ i, ν i {k i}) :
    iIndepFun X P ∧ ∀ i, P.map (X i) = ν i := by
  refine (indep_iff (fun i => (hX i).aemeasurable) ν).mpr (Measure.ext_of_singleton fun k => ?_)
  rw [Measure.pi_singleton, ← h, Measure.map_apply (measurable_pi_iff.mpr hX)
    (measurableSet_singleton k)]
  congr 1; ext ω; exact funext_iff

/-- The property (a) for the sequence of waiting times on its own space carries over to every
Poisson process. -/
theorem increments_of_seq (hr : 0 < r)
    (h : Increments (seqLaw r) r fun t x => count x t) {N : ℝ≥0 → Ω → ℕ} (hN : IsPoisson P r N) :
    Increments P r N := by
  obtain ⟨T, hT, e⟩ := hN
  have := hT.indep.isProbabilityMeasure
  have := prob_seq hr
  intro m t t0 ht
  have mD (j : Fin m) : Measurable fun x : ℕ → ℝ => count x (t j.succ) - count x (t j.castSucc) :=
    (measurable_count _).sub (measurable_count _)
  have ae (j : Fin m) : (fun ω => count (fun i => T i ω) (t j.succ) -
      count (fun i => T i ω) (t j.castSucc)) =ᵐ[P]
        fun ω => N (t j.succ) ω - N (t j.castSucc) ω := by
    filter_upwards [e] with ω e; rw [e, e]
  have mN (j : Fin m) : AEMeasurable (fun ω => N (t j.succ) ω - N (t j.castSucc) ω) P :=
    ((mD j).comp hT.measurable).aemeasurable.congr (ae j)
  rw [indep_iff mN]
  have := (indep_iff (fun j => (mD j).aemeasurable) _).mp (h m t t0 ht)
  rw [← this, ← hT.map_eq, Measure.map_map (measurable_pi_iff.mpr mD) hT.measurable]
  refine Measure.map_congr ?_
  filter_upwards [e] with ω e
  funext j
  simp [e]

end
end Arche.Lessons.Processes.Poisson
