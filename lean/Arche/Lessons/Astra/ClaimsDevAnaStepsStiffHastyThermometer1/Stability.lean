import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Stability
noncomputable section

def f (g : ℝ → ℝ) (t y : ℝ) := -1000*(y-g t)
theorem euler (g : ℝ → ℝ) (t : ℕ → ℝ) (h : ℝ) (hh : 0 < h) :
    ((|1-1000*h| ≤ 1) ↔ h ≤ 1/500) ∧
    (∀ x y : ℕ → ℝ, (∀ n, x (n+1) = x n + h*f g (t n) (x n)) →
      (∀ n, y (n+1) = y n + h*f g (t n) (y n)) →
      ∀ n, x (n+1) - y (n+1) = (1-1000*h)*(x n-y n)) ∧
    (∀ x y : ℕ → ℝ, (∀ n, x (n+1) = x n + h*f g (t (n+1)) (x (n+1))) →
      (∀ n, y (n+1) = y n + h*f g (t (n+1)) (y (n+1))) →
      ∀ n, x (n+1) - y (n+1) = 1/(1+1000*h)*(x n-y n)) := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor
    · rintro ⟨a,_⟩; linarith
    · intro a; constructor <;> linarith
  · intro x y hx hy n
    rw [hx,hy]
    unfold f
    ring
  · intro x y hx hy n
    have a := hx n
    have b := hy n
    unfold f at a b
    field_simp
    linarith

theorem trapezium : ((1-50)/(1+50):ℝ) = -49/51 ∧
    0.66 < (49/51:ℝ)^10 ∧ (49/51:ℝ)^10 < 0.68 := by norm_num

def R (z : ℝ) := 1 + z + z^2/2 + z^3/6 + z^4/24
def cubic (x : ℝ) := x^3 - 4*x^2 + 12*x - 24

theorem four :
    ∃ r : ℝ, 2.78 < r ∧ r < 2.79 ∧ ∀ z : ℝ, z < 0 → (|R z| ≤ 1 ↔ -r ≤ z) := by
  have mono : StrictMono cubic := by
    intro x y h
    have pos : 0 < y^2+x*y+x^2-4*(x+y)+12 := by
      nlinarith [sq_nonneg (x-y),sq_nonneg (3*(x+y)-8)]
    unfold cubic
    linarith [mul_pos (sub_pos.mpr h) pos]
  have cont : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨r,⟨a,b⟩,e⟩ := intermediate_value_Ioo
    (show (2.78:ℝ) ≤ 2.79 by norm_num) cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubic 2.78) (cubic 2.79) by norm_num [cubic])
  refine ⟨r,a,b,fun z hz => ?_⟩
  have pos : 0 < R z := by
    unfold R
    nlinarith [sq_nonneg (z^2+2*z),sq_nonneg (2*z+3)]
  rw [abs_of_pos pos,show -r ≤ z ↔ -z ≤ r by constructor <;> intro <;> linarith,
      ← (show cubic (-z) ≤ cubic r ↔ -z ≤ r from mono.le_iff_le),e]
  have eq : R z - 1 = (-z/24)*cubic (-z) := by unfold R cubic; ring
  rw [← sub_nonpos,eq,← mul_zero (-z/24), mul_le_mul_iff_right₀ (by linarith : 0 < -z/24),mul_zero]
end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Stability

