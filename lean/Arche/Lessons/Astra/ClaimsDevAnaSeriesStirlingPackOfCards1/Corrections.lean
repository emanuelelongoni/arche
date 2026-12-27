import Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Table
import Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Bounds
import Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Diverge

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Corrections

open Bounds Table Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

noncomputable def E (n m : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n - 1/(2*(n:ℝ)) + ∑ j ∈ Finset.range m,
    (bernoulli (2*(j+1)) : ℝ) / (2*((j:ℝ)+1) * (n:ℝ)^(2*(j+1)))

def approxError (n m : ℕ) : ℚ :=
  harmonic n - center n - 1/(2*(n:ℚ)) + ∑ j ∈ Finset.range m,
    B (j+1) / (2*((j:ℚ)+1) * (n:ℚ)^(2*(j+1)))

theorem gap : ∀ i : Fin 4, ∀ j : Fin 16, j.val ≠ 3*(i.val+1) →
    |approxError (i.val+1) (3*(i.val+1))| + 2*radius < |approxError (i.val+1) j.val| := by
  decide +kernel

theorem compare (n m : ℕ) (hn : 1 ≤ n) (hu : n ≤ 4) (hm : m ≤ 15) :
    |(|E n m - eulerMascheroniConstant| - |(approxError n m : ℝ)|)| ≤ (radius : ℝ) := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold E approxError
  push_cast
  have he : (∑ j ∈ Finset.range m, (bernoulli (2*(j+1)) : ℝ) /
      (2*((j:ℝ)+1) * (n:ℝ)^(2*(j+1)))) =
      ∑ j ∈ Finset.range m, (B (j+1) : ℝ) / (2*((j:ℝ)+1) * (n:ℝ)^(2*(j+1))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [table _ (by omega) (by have := Finset.mem_range.mp hj; omega)]
  rw [he]
  convert enclosure n hn hu using 2
  ring

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 → 3*n ≤ 15 ∧ ∀ m : ℕ, m ≤ 15 → m ≠ 3*n →
      |E n (3*n) - eulerMascheroniConstant| < |E n m - eulerMascheroniConstant|) ∧
    (∀ n : ℕ, 0 < n → ∀ b : ℝ, ∀ N : ℕ, ∃ m ≥ N, b < |E n m - eulerMascheroniConstant|) := by
  constructor
  · intro n hn hu
    refine ⟨by omega, ?_⟩
    intro m hm hne
    have h := gap ⟨n-1, by omega⟩ ⟨m, by omega⟩
    dsimp only at h
    rw [Nat.sub_add_cancel hn] at h
    have g := (Rat.cast_lt (K := ℝ)).2 (h hne)
    push_cast at g
    linarith [(abs_le.mp (compare n m hn hu hm)).1,
      (abs_le.mp (compare n (3*n) hn hu (by omega))).2]
  · intro n hn b N
    obtain ⟨m,hm,h⟩ := Diverge.unbounded n hn
      ((harmonic n : ℝ) - log n - 1/(2*(n:ℝ)) - eulerMascheroniConstant) b N
    refine ⟨m,hm,?_⟩
    unfold E
    rw [add_sub_right_comm]
    exact h

end Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Corrections
