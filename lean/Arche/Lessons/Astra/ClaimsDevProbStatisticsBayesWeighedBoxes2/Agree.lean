import Arche.Lessons.Statistics.BayesConsistent

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Agree
open MeasureTheory ProbabilityTheory Filter Topology
open Arche.Lessons.Statistics.SharedB Arche.Lessons.Statistics.BayesConsistent
noncomputable section

def heads : Fin 3 → ℝ := ![1/4, 1/2, 3/4]
def mass (j : Fin 3) (b : Bool) := if b then heads j else 1 - heads j
def law (j : Fin 3) : Measure Bool := Measure.count.withDensity fun b => ENNReal.ofReal (mass j b)

lemma positive (j : Fin 3) (b : Bool) : 0 < mass j b := by
  fin_cases j <;> cases b <;> norm_num [mass, heads]

lemma density (j : Fin 3) : Density Measure.count (law j) (mass j) :=
  ⟨Measurable.of_discrete, fun b => (positive j b).le, fun _ h => withDensity_apply _ h⟩

instance (j : Fin 3) : IsProbabilityMeasure (law j) := by
  constructor
  rw [law, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_count, tsum_fintype,
    Fintype.sum_bool, ← ENNReal.ofReal_add (positive j _).le (positive j _).le]
  simp [mass]

lemma chance (j : Fin 3) : (law j).real {true} = heads j := by
  rw [measureReal_def, law, withDensity_apply _ (measurableSet_singleton true),
    lintegral_singleton, Measure.count_singleton, mul_one, ENNReal.toReal_ofReal (positive j true).le]
  rfl

lemma distinct (j : Fin 3) (hne : j ≠ 2) : law j ≠ law 2 := by
  intro h
  have e := chance j
  rw [h, chance] at e
  fin_cases j <;> norm_num [heads] at e
  exact hne rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool}

def Learns (P : Measure Ω) (X : ℕ → Ω → Bool) (w : Fin 3 → ℝ) :=
  ∀ᵐ ω ∂P, Tendsto (fun n => posterior w mass X n 2 ω) atTop (𝓝 1)

lemma never {w : Fin 3 → ℝ} (h : w 2 = 0) : ¬ Learns P X w := by
  intro a
  obtain ⟨ω, hω⟩ := a.exists
  have z : Tendsto (fun n => posterior w mass X n 2 ω) atTop (𝓝 0) := by
    simp [posterior, h]
  exact zero_ne_one (tendsto_nhds_unique z hω)

def Defined (X : ℕ → Ω → Bool) (w : Fin 3 → ℝ) : Prop :=
  ∀ n : ℕ, ∀ ω : Ω, 0 < ∑ j, w j * ∏ i ∈ Finset.range n, mass j (X i ω)

omit [MeasurableSpace Ω] in
lemma defined (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : 0 < w 1) : Defined X w := by
  intro n ω
  have t (j : Fin 3) : 0 < ∏ i ∈ Finset.range n, mass j (X i ω) :=
    Finset.prod_pos fun _ _ => positive _ _
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (t j).le)
    ⟨1, Finset.mem_univ _, mul_pos h1 (t 1)⟩

theorem will_they_agree (h : Sample P (law 2) X) :
    Learns P X ![1/3, 1/3, 1/3] ∧ Learns P X ![99/200, 99/200, 1/100] ∧
    ¬ Learns P X ![1/2, 1/2, 0] ∧ ¬ Learns P X ![0, 1, 0] ∧
    Defined X ![1/3, 1/3, 1/3] ∧ Defined X ![99/200, 99/200, 1/100] ∧
    Defined X ![1/2, 1/2, 0] ∧ Defined X ![0, 1, 0] ∧
    ∀ n ω, posterior ![1/2, 1/2, 0] mass X n 2 ω = 0 ∧
      posterior ![0, 1, 0] mass X n 2 ω = 0 ∧ posterior ![0, 1, 0] mass X n 1 ω = 1 := by
  have good (w : Fin 3 → ℝ) (hw : 0 < w 2) : Learns P X w := converge density hw distinct h
  refine ⟨good _ (by norm_num), good _ (by norm_num), never (by simp), never (by simp),
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try exact defined _ (by intro i; fin_cases i <;> norm_num) (by norm_num)
  intro n ω
  have ht : 0 < ∏ i ∈ Finset.range n, mass 1 (X i ω) :=
    Finset.prod_pos fun i _ => positive 1 _
  simp [posterior, Fin.sum_univ_succ, ht.ne']

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Agree
