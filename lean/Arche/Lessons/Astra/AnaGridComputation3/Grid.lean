import Mathlib
noncomputable section
open Real
namespace Arche.Lessons.Astra.AnaGridComputation3.Grid

def half (i : ℕ) := π / (2 : ℝ)^i
def evolve (r h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => fun x => evolve r h n f x - r/2 *
      (evolve r h n f (x+h) - evolve r h n f (x-h))

variable (r h : ℝ) (n : ℕ) (f g : ℝ → ℝ)

lemma add (x : ℝ) : evolve r h n (fun y => f y + g y) x =
    evolve r h n f x + evolve r h n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [evolve, ih]; ring

lemma translate (a b : ℝ) (hf : ∀ x, f (x+a) = b * f x) (x : ℝ) :
    evolve r h n f (x+a) = b * evolve r h n f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    simp only [evolve, show x+a+h = x+h+a by ring, show x+a-h = x-h+a by ring, ih]
    ring

lemma phase (i : ℕ) (x : ℝ) :
    Real.cos (2^i * (x + half i)) = -Real.cos (2^i * x) := by
  rw [mul_add, half, mul_div_cancel₀ _ (by positivity), Real.cos_add_pi]

lemma twice (i : ℕ) : half (i+1) + half (i+1) = half i := by
  unfold half
  rw [pow_succ]
  field_simp
  ring

lemma energy (i : ℕ) (a : ℝ) :
    let v := evolve r (half (i+1)) n (fun x => a * Real.cos (2^i*x))
    v 0 ^ 2 + v (half (i+1)) ^ 2 = a^2 * (1+r^2)^n := by
  let d := half (i+1)
  let u := fun x => a * Real.cos (2^i*x)
  have neg (x) : u (x+half i) = -1 * u x := by unfold u; rw [phase]; ring
  change evolve r d n u 0 ^ 2 + evolve r d n u d ^ 2 = _
  induction n with
  | zero =>
    have hd : 2^i * d = π/2 := by unfold d half; rw [pow_succ]; field_simp
    simp [evolve, u, hd]
  | succ n ih =>
    have h₁ := translate r d n u (half i) (-1) neg 0
    rw [zero_add, ← twice i] at h₁
    have h₂ := translate r d n u (half i) (-1) neg (0-d)
    rw [show 0-d + half i = d by rw [← twice i]; unfold d; ring] at h₂
    have h₃ : evolve r d n u (0-d) = -evolve r d n u d := by linarith
    change evolve r d n u (d+d) = _ at h₁
    rw [pow_succ (1+r^2) n, ← mul_assoc, ← ih]
    simp only [evolve, zero_add, sub_self, h₁, h₃]
    ring

end Arche.Lessons.Astra.AnaGridComputation3.Grid
