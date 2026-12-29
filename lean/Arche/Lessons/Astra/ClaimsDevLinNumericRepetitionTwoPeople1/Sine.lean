import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Sine
open Real Module.End
noncomputable section

def angle (n : ℕ) := π / ((n : ℝ) + 1)

def wave (n : ℕ) (j : Fin n) : ℝ := sin (((j.val : ℝ) + 1) * angle n)

def G (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j.val + 1 = i.val ∨ j.val = i.val + 1 then 1/2 else 0

/-- The extension of the sine wave by zero at positions 0 and n+1
lets the same row calculation apply at both ends. -/
private lemma pick (n m : ℕ) (hm : m ≤ n + 1) :
    (∑ j : Fin n, if j.val + 1 = m then (1/2 : ℝ) * wave n j else 0) =
      (1/2 : ℝ) * sin ((m : ℝ) * angle n) := by
  by_cases hz : m = 0
  · subst m
    simp
  by_cases he : m = n + 1
  · subst m
    have miss (j : Fin n) : j.val + 1 ≠ n + 1 := by omega
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [miss, ite_false, Finset.sum_const_zero, Nat.cast_add, Nat.cast_one, angle]
    rw [mul_div_cancel₀ _ hp, sin_pi, mul_zero]
  let k : Fin n := ⟨m - 1, by omega⟩
  have hk : k.val + 1 = m := by dsimp [k]; omega
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left hk, wave]
    have hc : (k.val : ℝ) + 1 = m := by exact_mod_cast hk
    rw [hc]
  · intro j _ hj
    exact ite_eq_right (fun e => hj (Fin.ext (by omega)))
  · simp

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    HasEigenvector (G n).mulVecLin (cos (angle n)) (wave n) := by
  refine hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [Matrix.mulVecLin_apply]
    funext i
    change (∑ j : Fin n, G n i j * wave n j) = cos (angle n) * wave n i
    have row (j : Fin n) : G n i j * wave n j =
        (if j.val + 1 = i.val then (1/2 : ℝ) * wave n j else 0) +
        (if j.val + 1 = i.val + 2 then (1/2 : ℝ) * wave n j else 0) := by
      simp only [G, Matrix.of_apply]
      split_ifs <;> first | omega | ring
    simp_rw [row]
    rw [Finset.sum_add_distrib, pick n i.val (by omega), pick n (i.val + 2) (by omega), wave]
    push_cast
    rw [show (i.val : ℝ) * angle n = ((i.val : ℝ) + 1) * angle n - angle n by ring,
      show ((i.val : ℝ) + 2) * angle n = ((i.val : ℝ) + 1) * angle n + angle n by ring,
      sin_sub, sin_add]
    ring
  · have ht : 0 < angle n := by unfold angle; positivity
    have hl : angle n < π := by
      have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact div_lt_self pi_pos (by linarith : 1 < (n : ℝ) + 1)
    intro e
    have h := congrFun e (⟨0, hn⟩ : Fin n)
    exact (sin_pos_of_pos_of_lt_pi ht hl).ne' (by simpa [wave] using h)

end
end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Sine
