import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer2.Euler
open Filter Topology
noncomputable section

def stable (f : ℝ → ℝ → ℝ) (h : ℝ) :=
  ∀ t x y, |(x + h*f t x) - (y + h*f t y)| ≤ |x-y|

lemma criterion (c h : ℝ) (g : ℝ → ℝ) :
    stable (fun t x => -c*(x-g t)) h ↔ |1-c*h| ≤ 1 := by
  have eq (t x y : ℝ) :
      x+h*(-c*(x-g t))-(y+h*(-c*(y-g t))) = (1-c*h)*(x-y) := by ring
  unfold stable
  simp only [eq,abs_mul]
  exact ⟨fun h => by simpa using h 0 1 0,fun h _ _ _ =>
    mul_le_of_le_one_left (abs_nonneg _) h⟩

/-- Componentwise stability for the independent equations, equivalent to
nonexpansion in Euclidean length by testing one component at a time. -/
def both (h : ℝ) := stable (fun _ x => -x) h ∧ stable (fun _ y => -400*y) h

theorem longest (h : ℝ) (hp : 0 < h) :
    (stable (fun _ y => -50*y) h ↔ h ≤ 1/25) ∧
    (stable (fun t y => -200*(y-t)) h ↔ h ≤ 1/100) ∧
    (both h ↔ h ≤ 1/200) := by
  have one := criterion 1 h (fun _ => 0)
  have fifty := criterion 50 h (fun _ => 0)
  have four := criterion 400 h (fun _ => 0)
  simp only [sub_zero,neg_mul,one_mul] at one fifty four
  have two := criterion 200 h id
  simp only [id_eq,neg_mul] at two
  unfold both
  simp only [neg_mul,one,fifty,four,two,abs_le]
  constructor
  · constructor
    · rintro ⟨a,b⟩; linarith
    · intro H; constructor <;> linarith
  constructor
  · constructor
    · rintro ⟨a,b⟩; linarith
    · intro H; constructor <;> linarith
  · constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      linarith
    · intro H
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem behaviour (z : ℕ → ℝ) (initial : z 0 = 1)
    (step : ∀ n, z (n+1) = z n + 3/20 * (-10*z n)) :
    (∀ n, z n = (-1/2)^n) ∧ (∀ n, z n * z (n+1) < 0) ∧
    (∀ n, |z (n+1)| < |z n|) ∧ Tendsto z atTop (𝓝 0) := by
  have e (n : ℕ) : z (n+1) = -1/2 * z n := by rw [step]; ring
  have formula (n : ℕ) : z n = (-1/2)^n := by
    induction n with
    | zero => simp [initial]
    | succ n ih => rw [e,ih,pow_succ,mul_comm]
  have nz (n : ℕ) : z n ≠ 0 := by rw [formula]; exact pow_ne_zero _ (by norm_num)
  refine ⟨formula,?_,?_,?_⟩
  · intro n
    rw [e]
    nlinarith [sq_pos_of_ne_zero (nz n)]
  · intro n
    rw [e,abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr (nz n)) (by norm_num)
  · rw [funext formula]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer2.Euler
