import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb2.Evidence
open Finset
-- Ten independent binary outcomes per group. A correct response is scored 1.
def mass (p : ℚ) (k : ℕ) := (Nat.choose 10 k : ℚ) * p^k * (1-p)^(10-k)
def sample (p q : ℚ) (i j : ℕ) := mass p i * mass q j

def law (p : ℚ) :=
  (∀ k, 0 ≤ mass p k) ∧ (∑ k ∈ range 11, mass p k) = 1 ∧
  (∑ k ∈ range 11, (k:ℚ)/10 * mass p k) = p

lemma nonneg (p : ℚ) (h : 0 ≤ p) (u : p ≤ 1) (k : ℕ) : 0 ≤ mass p k := by
  have := sub_nonneg.mpr u
  unfold mass
  positivity

theorem certificate :
    law (7/10) ∧ law (6/10) ∧ law (8/10) ∧
    (8/10 - 7/10 : ℚ) = 1/10 ∧
    (8/10 - 6/10 : ℚ) = 1/5 ∧
    (1/2 : ℚ) < 6/10 ∧
    1/20 < sample (7/10) (7/10) 7 8 ∧
    1/20 < sample (6/10) (8/10) 7 8 ∧
    0 < sample (8/10) (6/10) 7 8 ∧
    1/5 < ∑ k ∈ range 10, (sample (7/10) (7/10) k (k+1) +
      sample (7/10) (7/10) (k+1) k) := by
  refine ⟨⟨nonneg _ (by norm_num) (by norm_num),?_⟩,
    ⟨nonneg _ (by norm_num) (by norm_num),?_⟩,
    ⟨nonneg _ (by norm_num) (by norm_num),?_⟩,?_⟩
  all_goals decide +kernel
end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb2.Evidence
