
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Shared

open Filter
open scoped Topology

def Valid (m n : ℕ → ℝ) : Prop :=
  m 0 = 1 ∧ n 0 = 3 ∧
  (∀ i, (m (i+1) = 2*m i ∧ n (i+1) = n i) ∨
        (m (i+1) = m i ∧ n (i+1) = 2*n i) ∨
        (m (i+1) = 2*m i ∧ n (i+1) = 2*n i)) ∧
  Tendsto m atTop atTop ∧ Tendsto n atTop atTop

noncomputable def share (m n : ℕ → ℝ) (i : ℕ) := m i / (m i + n i)

def Possible (L : ℝ) := ∃ m n, Valid m n ∧ Tendsto (share m n) atTop (𝓝 L)

noncomputable def level (d : ℤ) : ℝ := 1 / (1 + 3 * (2:ℝ)^d)

example : level (-1) = 2/5 := by norm_num [level]

end Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Shared
