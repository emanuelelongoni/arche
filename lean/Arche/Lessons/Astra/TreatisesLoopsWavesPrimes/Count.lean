import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Count

/-- Only the jumps need to be tested, including for nonintegral arguments. -/
theorem jumps (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ioi 1)) (B : ℕ)
    (test : ∀ p : ℕ, p.Prime → p ≤ B → (p.primeCounting : ℝ) < f p)
    (x : ℝ) (hx : 2 ≤ x) (hb : x ≤ B) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < f x := by
  have step : ∀ n : ℕ, 2 ≤ n → n ≤ B → (n.primeCounting : ℝ) < f n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact test 2 Nat.prime_two
    | succ n hn ih =>
      intro h
      by_cases hp : Nat.Prime (n+1)
      · exact test _ hp h
      have eq : Nat.primeCounting (n+1) = Nat.primeCounting n := by
        change Nat.count Nat.Prime (n+1+1) = Nat.count Nat.Prime (n+1)
        rw [Nat.count_succ, ite_eq_right hp, Nat.add_zero]
      rw [eq]
      exact (ih (by omega)).trans_le (hf (by change (1:ℝ) < ↑n; exact_mod_cast (show 1 < n by omega))
        (by change (1:ℝ) < ↑(n+1); exact_mod_cast (show 1 < n+1 by omega))
        (by exact_mod_cast Nat.le_succ n))
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have he := Nat.floor_le (show 0 ≤ x from le_trans (by norm_num) hx)
  exact (step _ hn (by exact_mod_cast he.trans hb)).trans_le
    (hf (by change (1:ℝ) < ↑⌊x⌋₊; exact_mod_cast (show 1 < ⌊x⌋₊ by omega))
      (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hx) he)

end Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Count
