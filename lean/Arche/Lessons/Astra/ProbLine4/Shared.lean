import Mathlib
namespace Arche.Lessons.Astra.ProbLine4.Shared
noncomputable section
variable {n : ℕ}
def avg (x : Fin n → ℝ) := (∑ i, x i) / (n : ℝ)
def dev (x : Fin n → ℝ) (i : Fin n) := x i - avg x
def spread (x : Fin n → ℝ) := ∑ i, dev x i ^ 2
def slope (x : Fin n → ℝ) (i : Fin n) := dev x i / spread x
def wt (x : Fin n → ℝ) (t : ℝ) (i : Fin n) := 1 / (n : ℝ) + (t - avg x) * slope x i
def lev (x : Fin n → ℝ) (t : ℝ) := 1 / (n : ℝ) + (t - avg x)^2 / spread x
end
end Arche.Lessons.Astra.ProbLine4.Shared
