import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer2.Rotation

open Complex
noncomputable section

/-- The four update equations in the order of the choices. -/
def update (m : Fin 4) (h : ℝ) (z w : ℂ) : Prop :=
  match m with
  | 0 => w = z + h * (I*z)
  | 1 => w = z + h * (I*w)
  | 2 => w = z + (h:ℂ)/2 * (I*z + I*w)
  | 3 => w = z + h * (I * (z + (h:ℂ)/2 * (I*z)))

def factor (m : Fin 4) (h : ℝ) : ℂ :=
  match m with
  | 0 => 1 + I*h
  | 1 => (1 - I*h)⁻¹
  | 2 => (2 + I*h) / (2 - I*h)
  | 3 => 1 + I*h - (h:ℂ)^2/2

theorem solve (m : Fin 4) (h : ℝ) (z w : ℂ) :
    update m h z w ↔ w = factor m h * z := by
  have one : 1 - I*(h:ℂ) ≠ 0 := by
    intro e
    simpa using congrArg Complex.re e
  have two : 2 - I*(h:ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
  fin_cases m <;> simp only [update, factor]
  · ring_nf
  · rw [← div_eq_inv_mul, eq_div_iff one]
    constructor <;> intro e <;> linear_combination e
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff two]
    constructor
    · intro e; linear_combination 2 * e
    · intro e; linear_combination e / 2
  · rw [show z + h * (I * (z + (h:ℂ)/2 * (I*z))) = (1 + I*h - (h:ℂ)^2/2)*z by
      linear_combination (h:ℂ)^2*z/2 * Complex.I_sq]

theorem radii (h : ℝ) (hh : 0 < h) :
    1 < ‖factor 0 h‖ ∧ ‖factor 1 h‖ < 1 ∧ ‖factor 2 h‖ = 1 ∧
    ‖factor 3 h‖^2 = 1 + h^4/4 ∧ 1 < ‖factor 3 h‖ := by
  have plus : ‖1 + I*(h:ℂ)‖^2 = 1+h^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have minus : ‖1 - I*(h:ℂ)‖^2 = 1+h^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have den : ‖2 - I*(h:ℂ)‖^2 = 4+h^2 := by
    norm_num [Complex.sq_norm,Complex.normSq_apply]; ring
  have num : ‖2 + I*(h:ℂ)‖^2 = 4+h^2 := by
    norm_num [Complex.sq_norm,Complex.normSq_apply]; ring
  have mid : ‖factor 3 h‖^2 = 1 + h^4/4 := by
    rw [factor,Complex.sq_norm,Complex.normSq_apply]
    norm_num [pow_two]
    ring
  refine ⟨?_,?_,?_,mid,?_⟩
  · rw [factor]
    nlinarith [norm_nonneg (1 + I*(h:ℂ))]
  · rw [factor,norm_inv]
    exact inv_lt_one_of_one_lt₀ (by nlinarith [norm_nonneg (1 - I*(h:ℂ))])
  · rw [factor,norm_div]
    have hn : 0 < ‖2 - I*(h:ℂ)‖ := by nlinarith [norm_nonneg (2 - I*(h:ℂ))]
    exact (div_eq_one_iff_eq hn.ne').mpr
      ((sq_eq_sq₀ (norm_nonneg _) hn.le).mp (num.trans den.symm))
  · nlinarith [norm_nonneg (factor 3 h), pow_pos hh 4]

/-- The only option preserving the initial radius throughout every run. -/
theorem going_round (m : Fin 4) :
    (∀ h : ℝ, 0 < h → ∀ y : ℕ → ℂ, (∀ n, update m h (y n) (y (n+1))) →
      ∀ n, ‖y n‖ = ‖y 0‖) ↔ m = 2 := by
  constructor
  · intro h
    have eq := h 1 zero_lt_one (fun n => (factor m 1)^n)
      (fun n => (solve _ _ _ _).mpr (pow_succ' _ _)) 1
    rw [pow_one,pow_zero,norm_one] at eq
    obtain ⟨a,b,_,_,d⟩ := radii 1 zero_lt_one
    fin_cases m
    · exact (a.ne' eq).elim
    · exact (b.ne eq).elim
    · rfl
    · exact (d.ne' eq).elim
  · rintro rfl h hh y hy n
    induction n with
    | zero => rfl
    | succ n ih => rw [(solve _ _ _ _).mp (hy n),norm_mul,(radii h hh).2.2.1,one_mul,ih]

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer2.Rotation
