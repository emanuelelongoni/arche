import Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Model

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Limits
open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def conditions (U : ℕ → ℝ → Ω → ℝ) (θ : ℝ) (est : ℕ → Ω → ℝ) : Prop :=
  Tendsto (fun n => P.real {ω | U n (est n ω) ω = 0}) atTop (𝓝 1) ∧
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {ω | |est n ω - θ| < ε}) atTop (𝓝 1)

def replaceAt (est : ℕ → Ω → ℝ) (t : ℝ) (N n : ℕ) (ω : Ω) :=
  if n = N then t else est n ω

/-- Neither asymptotic hypothesis constrains a fixed index. At least
one of two legal constant replacements misses the limiting CDF at 0 by ≥ 1/2. -/
theorem finite_index (U : ℕ → ℝ → Ω → ℝ) (θ δ : ℝ) (hδ : 0 < δ)
    (est : ℕ → Ω → ℝ) (h : conditions P U θ est) (N : ℕ) :
    ∃ t ∈ ({θ,θ+δ} : Set ℝ), conditions P U θ (replaceAt est t N) ∧
      1/2 ≤ |P.real {ω | replaceAt est t N N ω ≤ θ} - (gaussianReal 0 1).real (Iic 0)| := by
  have keep (t : ℝ) : conditions P U θ (replaceAt est t N) := by
    constructor
    · apply h.1.congr'
      filter_upwards [eventually_gt_atTop N] with n hn
      simp [replaceAt,hn.ne']
    · intro ε he
      apply (h.2 ε he).congr'
      filter_upwards [eventually_gt_atTop N] with n hn
      simp [replaceAt,hn.ne']
  by_cases small : (gaussianReal 0 1).real (Iic 0) ≤ 1/2
  · refine ⟨θ,by simp,keep _,?_⟩
    simp only [replaceAt,ite_true,le_refl,ofPred_true,probReal_univ]
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨θ+δ,by simp,keep _,?_⟩
    have e : ¬ θ + δ ≤ θ := by linarith
    simp only [replaceAt,ite_true,e,ofPred_false,measureReal_empty,zero_sub,abs_neg]
    exact le_trans (le_of_not_ge small) (le_abs_self _)

omit [IsProbabilityMeasure P] in
/-- Apply the cited theorem in its CDF formulation for a continuous normal law. -/
theorem threshold (θ : ℝ) (I : ℝ≥0) (hI : 0 < I) (est : ℕ → Ω → ℝ)
    (law : ∀ t : ℝ, Tendsto (fun n : ℕ => P.real {ω | √(n:ℝ)*(est n ω - θ) ≤ t})
      atTop (𝓝 ((gaussianReal 0 (1/I)).real (Iic t)))) (c : ℝ) :
    Tendsto (fun n : ℕ => P.real {ω | est n ω ≤ θ + c / √((n:ℝ)*I)})
      atTop (𝓝 ((gaussianReal 0 1).real (Iic c))) := by
  have hi : 0 < (I : ℝ) := hI
  have h := law (c / √(I:ℝ))
  have eq : (gaussianReal 0 (1/I)).real (Iic (c / √(I:ℝ))) =
      (gaussianReal 0 1).real (Iic c) := by
    have e : (gaussianReal 0 1).map (· / √(I:ℝ)) = gaussianReal 0 (1/I) := by
      rw [gaussianReal_map_div_const,zero_div]
      rw [show (NNReal.mk (√(I:ℝ) ^ 2) (sq_nonneg _)) = I by ext; exact sq_sqrt hi.le]
    have pre : (fun x : ℝ => x / √(I:ℝ)) ⁻¹' Iic (c / √(I:ℝ)) = Iic c := by
      ext x
      exact div_le_div_iff_of_pos_right (by positivity : 0 < √(I:ℝ))
    unfold Measure.real
    rw [← e,Measure.map_apply (by fun_prop) measurableSet_Iic,pre]
  rw [eq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq,sqrt_mul (by positivity : 0 ≤ (n:ℝ))]
  rw [← sub_le_iff_le_add']
  field_simp

open Model in
theorem what_does_it_promise (θ : ℝ) (I : ℝ≥0) (hI : 0 < I) (est : ℕ → Ω → ℝ)
    (lawLimit : ∀ t : ℝ, Tendsto (fun n : ℕ => P.real {ω | √(n:ℝ)*(est n ω - θ) ≤ t})
      atTop (𝓝 ((gaussianReal 0 (1/I)).real (Iic t)))) :
    (∀ c : ℝ, Tendsto (fun n : ℕ => P.real {ω | est n ω ≤ θ + c / √((n:ℝ)*I)})
      atTop (𝓝 ((gaussianReal 0 1).real (Iic c)))) ∧
    (∀ (score : ℕ → ℝ → Ω → ℝ) (δ : ℝ), 0 < δ → conditions P score θ est →
      ∃ t ∈ ({θ,θ+δ} : Set ℝ), conditions P score θ (replaceAt est t 30) ∧
      1/2 ≤ |P.real {ω | replaceAt est t 30 30 ω ≤ θ} - (gaussianReal 0 1).real (Iic 0)|) ∧
    (∀ t : Θ, law t = Measure.count.withDensity (fun x => ENNReal.ofReal (p x t))) ∧
    (∀ t ∈ Θ, ∀ x, 0 < p x t) ∧ (∀ x, ContDiffOn ℝ 3 (ell x) Θ) ∧
    (∫ x, deriv (ell x) (1/2) ∂law truth) = 0 ∧
    (∫ x, (deriv (ell x) (1/2))^2 ∂law truth) = 16/15 ∧ (0 : ℝ) < 16/15 ∧
    (∫ x, deriv (deriv (ell x)) (1/2) ∂law truth) = -(16/15) ∧
    (∃ K : Bool → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable K (law truth) ∧
      ∀ x t, |t - 1/2| ≤ 1/4 → |iteratedDeriv 3 (ell x) t| ≤ K x) ∧
    (law truth).real {true} = 5/8 ∧ (law truth).real {false} = 3/8 ∧
    (Measure.pi (fun _ : Fin 8 => law truth)) {data} > 0 ∧
    U 0 = 0 ∧ U (1/2) = 0 ∧ U (-1/2) = 0 := by
  exact ⟨threshold P θ I hI est lawLimit,
    fun score δ hd h => finite_index P score θ δ hd est h 30, Model.counterexample⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Limits

