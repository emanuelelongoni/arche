import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.AnaStepsComputation1.Shared
open Finset Filter Set
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def time (T : ℝ) (N k : ℕ) := (k:ℝ) * (T / N)

def lhs (m : ℕ) (a : ℕ → ℝ) (x : ℕ → V) (k : ℕ) :=
  ∑ j ∈ range (m+1), a j • x (k+j)

def rhs (m : ℕ) (b : ℕ → ℝ) (f : ℝ → V → V) (T : ℝ) (N : ℕ) (x : ℕ → V) (k : ℕ) :=
  (T/N) • ∑ j ∈ range m, b j • f (time T N (k+j)) (x (k+j))

def consistent (m : ℕ) (a b : ℕ → ℝ) :=
  (∑ j ∈ range (m+1), a j) = 0 ∧
  (∑ j ∈ range (m+1), a j * (j:ℝ)) = ∑ j ∈ range m, b j

def stable (m : ℕ) (a : ℕ → ℝ) :=
  ∀ x : ℕ → ℝ, (∀ k, lhs m a x k = 0) → ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B

def converges (m : ℕ) (a b : ℕ → ℝ) :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ T : ℝ, 0 < T → ∀ (f : ℝ → E → E) (y : ℝ → E) (z : ℕ → ℕ → E),
  ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) →
  (∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L * ‖x-w‖) →
  (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t) →
  (∀ N k : ℕ, k + m ≤ N → lhs m a (z N) k = rhs m b f T N (z N) k) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < m, ‖y (time T N j) - z N j‖ ≤ ε) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k ≤ N, ‖y (time T N k) - z N k‖ ≤ ε

/-- Scalar solution with prescribed first m terms and forcing. -/
def solve (m : ℕ) (a x g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < m then x n else
    g (n-m) - ∑ j ∈ (range m).attach, a j.val * solve m a x g (n-m+j.val)
termination_by n
decreasing_by have := mem_range.mp j.property; omega

lemma initial (m : ℕ) (a x g : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    solve m a x g j = x j := by rw [solve]; simp [hj]

lemma equation (m : ℕ) (a x g : ℕ → ℝ) (ha : a m = 1) (k : ℕ) :
    lhs m a (solve m a x g) k = g k := by
  rw [lhs, sum_range_succ,ha,one_smul,solve.eq_def m a x g (k+m), ite_eq_right (by omega),
    Nat.add_sub_cancel]
  simp only [smul_eq_mul]
  rw [← Finset.sum_attach (range m) (fun j => a j * solve m a x g (k+j))]
  abel

end Arche.Lessons.Astra.AnaStepsComputation1.Shared
