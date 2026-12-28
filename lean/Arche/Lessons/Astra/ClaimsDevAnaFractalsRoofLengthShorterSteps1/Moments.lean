import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

/-! Finite distributions with arbitrary nonnegative real weights. A
finite-valued variable is represented by its masses on the finite range. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

variable {Ω : Type*} [Fintype Ω]

def law (p : Ω → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def E (p X : Ω → ℝ) := ∑ x, p x * X x

def masses (m : ℝ) : Fin 3 → ℝ := ![1/(2*m^4), 1/(2*m^4), 1-1/m^4]
def rare (m : ℝ) : Fin 3 → ℝ := ![m^3,-m^3,0]

/-- Three possible outcomes suffice. At m = 1 the third has mass zero.
The test function g specifies the full pushforward distribution. -/
theorem rare_outcomes (m : ℤ) (hm : 1 ≤ m) :
    law (masses m) ∧
    (∀ g : ℝ → ℝ, E (masses m) (g ∘ rare m) =
      (g ((m:ℝ)^3) + g (-((m:ℝ)^3)))/(2*(m:ℝ)^4) + (1-1/(m:ℝ)^4)*g 0) ∧
    E (masses m) (fun x => rare m x ^ 2) = (m:ℝ)^2 ∧
    E (masses m) (fun x => |rare m x|) = 1/(m:ℝ) := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have p : (0:ℝ) < m := by linarith
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    fin_cases x <;> simp [masses]
    all_goals first | positivity | exact inv_le_one_of_one_le₀ (one_le_pow₀ h)
  · simp [Fin.sum_univ_succ,masses]
    ring
  · intro g
    simp [E,Fin.sum_univ_succ,masses,rare]
    ring
  · simp [E,Fin.sum_univ_succ,masses,rare]
    field_simp
    ring
  · simp [E,Fin.sum_univ_succ,masses,rare,abs_of_pos p]
    field_simp
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments

