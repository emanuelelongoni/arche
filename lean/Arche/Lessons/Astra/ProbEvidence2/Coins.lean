import Mathlib

open MeasureTheory ProbabilityTheory Set
namespace Arche.Lessons.Astra.ProbEvidence2.Coins
noncomputable section

abbrev Ω := Fin 2 × Fin 2
abbrev coin := uniformOn (univ : Set (Fin 2))
abbrev P := coin.prod coin

def jump (θ : ℝ) (i : Fin 2) : ℝ := if i = 0 then θ + 1 else θ - 1
def X (θ : ℝ) (ω : Ω) : ℝ := jump θ ω.1
def Y (θ : ℝ) (ω : Ω) : ℝ := jump θ ω.2

def C (x y : ℝ) : Set ℝ :=
  if x ≠ y then {(x+y)/2} else {x-1}

def success (θ : ℝ) : Set Ω := {ω | θ ∈ C (X θ ω) (Y θ ω)}
def D (θ : ℝ) : Set Ω := {ω | X θ ω = Y θ ω}

private lemma mass (ω : Ω) : P.real {ω} = 1/4 := by
  obtain ⟨i,j⟩ := ω
  rw [measureReal_def, ← singleton_prod_singleton, Measure.prod_prod, uniformOn_univ,
    uniformOn_univ]
  norm_num

private lemma calcP (S : Set Ω) :
    P.real S = ∑ ω : Ω, (1/4 : ℝ) * (S.indicator (fun _ => (1:ℝ)) ω) := by
  have hm : MeasurableSet S := Set.Finite.measurableSet (toFinite S)
  have he := integral_indicator_const (μ := P) (1:ℝ) hm
  rw [integral_fintype ((integrable_const _).indicator hm), smul_eq_mul, mul_one] at he
  simpa only [mass, smul_eq_mul] using he.symm

private lemma condP (A B : Set Ω) : (P[B | A]).toReal = (P.real A)⁻¹ * P.real (A ∩ B) := by
  rw [cond_apply (toFinite A).measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

theorem witness (θ : ℝ) :
    IsProbabilityMeasure P ∧ IndepFun (X θ) (Y θ) P ∧
    P.real {ω | X θ ω = θ + 1} = 1/2 ∧ P.real {ω | X θ ω = θ - 1} = 1/2 ∧
    P.real {ω | Y θ ω = θ + 1} = 1/2 ∧ P.real {ω | Y θ ω = θ - 1} = 1/2 ∧
    (∀ ω, X θ ω ≠ Y θ ω → θ = (X θ ω + Y θ ω)/2 ∧ ω ∈ success θ) ∧
    (∀ ω ∈ D θ, ω ∈ success θ ↔ X θ ω = θ + 1 ∧ Y θ ω = θ + 1) ∧
    P.real (success θ) = 3/4 ∧ P.real (D θ) = 1/2 ∧ 0 < P.real (D θ) ∧
    (P[success θ | D θ]).toReal = 1/2 ∧ (P[success θ | D θ]).toReal < 3/4 ∧
    (P[success θ | (D θ)ᶜ]).toReal = 1 := by
  have hp : θ + 1 ≠ θ - 1 := by linarith
  have hn : θ ≠ θ - 1 - 1 := by linarith
  have mid1 : (θ + 1 + (θ - 1)) / 2 = θ := by ring
  have mid2 : (θ - 1 + (θ + 1)) / 2 = θ := by ring
  refine ⟨inferInstance, indepFun_prod (X := jump θ) (Y := jump θ)
    Measurable.of_discrete Measurable.of_discrete, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;>
        norm_num [X, Y, jump, success, D, C, hp, hp.symm, hn, mid1, mid2]
    | norm_num [condP, calcP, Fintype.sum_prod_type, Fin.sum_univ_two,
        Set.indicator, X, Y, jump, success, D, C, hp, hp.symm, hn, mid1, mid2]

end
end Arche.Lessons.Astra.ProbEvidence2.Coins
