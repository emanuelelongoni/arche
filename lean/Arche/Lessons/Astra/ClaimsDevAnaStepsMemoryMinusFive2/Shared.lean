import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Shared

def Converges (a b c d : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T L : ℝ), 0 < T → 0 ≤ L → ∀ (f : ℝ → V → V) (y : ℝ → V),
    ContinuousOn (fun p : ℝ × V => f p.1 p.2) (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L*‖x-w‖) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t) →
    ∀ z : ℕ → ℕ → V,
    (∀ N k : ℕ, k+2 ≤ N → let h := T/N
      z N (k+2) = a • z N (k+1) + b • z N k +
        h • (c • f ((k+1:ℕ)*h) (z N (k+1)) + d • f (k*h) (z N k))) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k : ℕ, k ≤ 1 → ‖z N k - y (k*(T/N))‖ < ε) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k ≤ N, ‖z N k - y (k*(T/N))‖ < ε

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Shared
