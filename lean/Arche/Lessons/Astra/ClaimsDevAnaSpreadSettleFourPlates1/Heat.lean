import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Heat
open Real
noncomputable section

def solves (w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, DifferentiableAt ℝ (w x y) t ∧
    DifferentiableAt ℝ (fun z => w z y t) x ∧ DifferentiableAt ℝ (fun z => w x z t) y ∧
    DifferentiableAt ℝ (deriv fun z => w z y t) x ∧
    DifferentiableAt ℝ (deriv fun z => w x z t) y ∧
    deriv (w x y) t = deriv (deriv fun z => w z y t) x + deriv (deriv fun z => w x z t) y

def barrier (R x _y t : ℝ) := exp (-t/R^2) * cos (x/R)

theorem comparison (R : ℝ) (hr : 0 < R) :
    solves (barrier R) ∧ (∀ x : ℝ, |x| ≤ R → cos 1 ≤ cos (x/R)) ∧ 1/2 < cos 1 := by
  refine ⟨?_,?_,?_⟩
  · intro x y t
    have dt := (((hasDerivAt_id' t).neg.div_const (R^2)).exp).mul_const (cos (x/R))
    have dx (z : ℝ) := (((hasDerivAt_id' z).div_const R).cos).const_mul (exp (-t/R^2))
    have ex : deriv (fun z => barrier R z y t) =
        fun z => exp (-t/R^2) * (-sin (z/R)*(1/R)) := by
      funext z
      exact (dx z).deriv
    have dxx := (((((hasDerivAt_id' x).div_const R).sin).neg).mul_const (1/R)).const_mul (exp (-t/R^2))
    have dy : HasDerivAt (fun z => barrier R x z t) 0 y := hasDerivAt_const y _
    have ey : deriv (fun z => barrier R x z t) = fun _ => 0 := by
      funext z
      exact (hasDerivAt_const z (barrier R x y t)).deriv
    refine ⟨dt.differentiableAt,(dx x).differentiableAt,dy.differentiableAt,?_,?_,?_⟩
    · rw [ex]; exact dxx.differentiableAt
    · rw [ey]; exact differentiableAt_const _
    · rw [ex,ey]
      erw [dt.deriv,dxx.deriv, (hasDerivAt_const y (0:ℝ)).deriv]
      simp only [Pi.neg_apply]
      ring
  · intro x hx
    rw [← cos_abs (x/R)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three])
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact hx
  · have h := one_sub_sq_div_two_lt_cos (one_ne_zero : (1:ℝ) ≠ 0)
    linarith

def mode (a x y t : ℝ) := exp (-2*π^2*t/a^2) * sin (π*x/a) * sin (π*y/a)

theorem square (a : ℝ) (ha : 0 < a) :
    solves (mode a) ∧
    (∀ x y t, x = 0 ∨ x = a ∨ y = 0 ∨ y = a → mode a x y t = 0) ∧
    21 < (100/(2*π^2))*(1/0.23) ∧ (100/(2*π^2))*(1/0.23) < 23 ∧
    (50:ℝ)*(1/0.23) < 4*60 := by
  refine ⟨?_,?_,?_,?_,by norm_num⟩
  · intro x y t
    let E := exp (-2*π^2*t/a^2)
    have dt := (((((hasDerivAt_id' t).const_mul (-2*π^2)).div_const (a^2)).exp).mul_const
      (sin (π*x/a))).mul_const (sin (π*y/a))
    have s (z : ℝ) : HasDerivAt (fun r => sin (π*r/a)) (cos (π*z/a)*(π/a)) z := by
      simpa using (((hasDerivAt_id' z).const_mul π).div_const a).sin
    have c (z : ℝ) := ((((hasDerivAt_id' z).const_mul π).div_const a).cos).mul_const (π/a)
    have dx (z : ℝ) := ((s z).const_mul E).mul_const (sin (π*y/a))
    have dy (z : ℝ) := (s z).const_mul (E * sin (π*x/a))
    have ex : deriv (fun z => mode a z y t) =
        fun z => E * (cos (π*z/a)*(π/a)) * sin (π*y/a) := funext fun z => (dx z).deriv
    have ey : deriv (fun z => mode a x z t) =
        fun z => E * sin (π*x/a) * (cos (π*z/a)*(π/a)) := funext fun z => (dy z).deriv
    have dxx := ((c x).const_mul E).mul_const (sin (π*y/a))
    have dyy := (c y).const_mul (E * sin (π*x/a))
    refine ⟨dt.differentiableAt,(dx x).differentiableAt,(dy y).differentiableAt,?_,?_,?_⟩
    · rw [ex]; exact dxx.differentiableAt
    · rw [ey]; exact dyy.differentiableAt
    · rw [ex,ey]
      erw [dt.deriv,dxx.deriv,dyy.deriv]
      unfold E
      ring
  · intro x y t h
    rcases h with rfl|rfl|rfl|rfl <;> simp [mode, mul_div_cancel_right₀ _ ha.ne']
  · field_simp
    nlinarith [pi_lt_d2,pi_pos]
  · field_simp
    nlinarith [pi_gt_d2]
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Heat

