import Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Diagonal
import Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Lengths

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Way
open Diagonal Lengths Set
noncomputable section

def pt (n k : ℕ) (u v : ℝ) : E := !₂[((k:ℝ)+u)/n, ((k:ℝ)+v)/n]

/-- At each step join either diagonal endpoint j to the intermediate vertex. -/
def way (n : ℕ) (a b : ℝ) : Set E :=
  {z | ∃ k < n, ∃ j : ℝ, (j = 0 ∨ j = 1) ∧ ∃ t ∈ Icc (0:ℝ) 1,
    z = pt n k ((1-t)*j+t*a) ((1-t)*j+t*b)}

def length (n : ℕ) (a b : ℝ) :=
  ∑ k ∈ Finset.range n, (dist (pt n k 0 0) (pt n k a b) +
    dist (pt n k a b) (pt n k 1 1))

lemma step (n k : ℕ) (a b u v : ℝ) :
    dist (pt n k a b) (pt n k u v) = Real.sqrt ((u-a)^2+(v-b)^2) / n := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  congr 2
  ring

lemma total (n : ℕ) (hn : 0 < n) (a b : ℝ) : length n a b = len a b := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [length, step, sub_zero, ← add_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_div_cancel₀ _ hn', len]

lemma coord {n k : ℕ} (hk : k < n) {j t a : ℝ}
    (hj : j ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    ((k:ℝ)+((1-t)*j+t*a))/n ∈ Icc (0:ℝ) 1 := by
  have h : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
  have hn : (0:ℝ) < n := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have u := sub_nonneg.mpr ht.2
  exact ⟨div_nonneg (add_nonneg (by positivity)
    (add_nonneg (mul_nonneg u hj.1) (mul_nonneg ht.1 ha.1))) hn.le,
    (div_le_iff₀ hn).mpr (by linarith [mul_le_mul_of_nonneg_left hj.2 u,
      mul_le_mul_of_nonneg_left ha.2 ht.1])⟩

theorem farthest (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IsGreatest ((fun z => Metric.infDist z diag) '' way n a b)
      (|a-b| / (n * Real.sqrt 2)) := by
  have hn' : (0:ℝ) < n := by positivity
  have formula (k : ℕ) (hk : k < n) (j t : ℝ) (hj : j ∈ Icc (0:ℝ) 1)
      (ht : t ∈ Icc (0:ℝ) 1) :
      Metric.infDist (pt n k ((1-t)*j+t*a) ((1-t)*j+t*b)) diag =
        t * (|a-b| / (n * Real.sqrt 2)) := by
    rw [pt, distance _ _ (coord hk hj ht ha) (coord hk hj ht hb), ← sub_div,
      show (k:ℝ)+((1-t)*j+t*a)-((k:ℝ)+((1-t)*j+t*b)) = t*(a-b) by ring,
      abs_div, abs_mul, abs_of_pos hn', abs_of_nonneg ht.1]
    ring
  constructor
  · exact ⟨_, ⟨0, hn, 0, Or.inl rfl, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
      (formula 0 hn 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).trans (one_mul _)⟩
  · rintro _ ⟨_, ⟨k,hk,j,hj,t,ht,rfl⟩, rfl⟩
    have hj' : j ∈ Icc (0:ℝ) 1 := by rcases hj with rfl|rfl <;> simp
    dsimp only
    rw [formula k hk j t hj' ht]
    exact mul_le_of_le_one_left (by positivity) ht.2

theorem certificate (n : ℕ) (hn : 0 < n) :
    (∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      length n a b = len a b ∧
      IsGreatest ((fun z => Metric.infDist z diag) '' way n a b)
        (|a-b| / (n * Real.sqrt 2))) ∧
    {l : ℝ | ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, length n a b = l} =
      Icc (Real.sqrt 2) 2 := by
  refine ⟨fun a ha b hb => ⟨total n hn a b, farthest n hn a b ha hb⟩, ?_⟩
  simp only [total n hn]
  exact lengths

end
end Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Way
