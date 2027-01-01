import Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Thirds
import Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.More

namespace Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Sequences

open Filter Set

theorem certificate (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (dy : ∃ m a b : ℕ, u = a / (2:ℝ)^m ∧ v = b / (2:ℝ)^m) :
    ((∃ᶠ n : ℕ in atTop, Thirds.seq n ∈ Icc u v) ↔
      (1/3:ℝ) ∈ Icc u v ∨ (2/3:ℝ) ∈ Icc u v) ∧
    ((∃ᶠ n : ℕ in atTop, (1:ℝ)/n ∈ Icc u v) ↔ u = 0) ∧
    ((∃ᶠ n : ℕ in atTop, More.seq n ∈ Icc u v) ↔
      (0:ℝ) ∈ Icc u v ∨ (1/2:ℝ) ∈ Icc u v ∨ (1:ℝ) ∈ Icc u v) ∧
    ∀ x : ℕ → ℝ, (∀ q : ℚ, q ∈ Ioo 0 1 → ∃ n, x n = q) →
      ∃ᶠ n : ℕ in atTop, x n ∈ Icc u v :=
  ⟨Thirds.thirds u v dy, More.more u v hu huv hv⟩

end Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Sequences
