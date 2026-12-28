import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Halving

open Filter Set Topology

noncomputable section

/-- Subtract the target value before bisecting. A tie keeps the right half. -/
def cut (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if f m ≤ 0 then (m, p.2) else (p.1, m)

def run (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) := (cut f)^[n] (a, b)

lemma step (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    run f a b (n+1) = cut f (run f a b n) := Function.iterate_succ_apply' _ _ _

lemma width (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    (run f a b n).2 - (run f a b n).1 = (b-a) / 2^n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [step, pow_succ, div_mul_eq_div_div, ← ih]
    unfold cut
    dsimp
    split <;> dsimp <;> ring

def squareRun := run (fun x => x^2 - 2) 1 2

theorem how_many_halvings :
    (∀ n, (squareRun n).2 - (squareRun n).1 = 1 / 2^n) ∧
    IsLeast {n : ℕ | (squareRun n).2 - (squareRun n).1 < 1 / 1000} 10 := by
  have hw (n : ℕ) : (squareRun n).2 - (squareRun n).1 = 1 / 2^n := by
    unfold squareRun
    rw [width]
    norm_num
  refine ⟨hw, ?_, ?_⟩
  · norm_num [hw]
  · intro n hn
    change (squareRun n).2 - (squareRun n).1 < 1 / 1000 at hn
    rw [hw] at hn
    by_contra! h
    have le : (2:ℝ)^n ≤ 2^9 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hn
    linarith

end
end Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Halving
