import Arche.Lessons.ContinuedFractions.Pairs
import Arche.Lessons.ContinuedFractions.EverySequence

namespace Arche.Lessons.ContinuedFractions.ConstantDigits
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Error
open Arche.Lessons.ContinuedFractions.Pairs
open Filter Topology
noncomputable section

variable {x : ℝ} (h : Irrational x) {A : ℤ} (hd : ∀ k, a x k = A)
include h hd

/-- Step 1, first part: every `α_k` has the partial quotients of `α`, so it is `α`. -/
lemma quotients (k : ℕ) : t x k = x :=
  EverySequence.unique (irr h k) h fun n => by rw [digit_tail, hd, hd]

lemma one_lt : 1 < x := by rw [← quotients h hd 1]; exact large h 0

lemma equation : x = A + 1/x := by
  have := t_step x 0
  rwa [hd, quotients h hd, quotients h hd] at this

lemma root : x^2 = A * x + 1 := by
  have P := one_pos.trans (one_lt h hd)
  have := congrArg (· * x) (equation h hd)
  simp only [add_mul, div_mul_cancel₀ _ P.ne'] at this
  linarith

/-- Step 1. The positive root of `X² - A X - 1`. -/
lemma number : x = (A + √((A:ℝ)^2 + 4))/2 ∧ x + 1/x = √((A:ℝ)^2 + 4) := by
  have P := one_lt h hd
  have E := equation h hd
  have i : 0 < 1/x := one_div_pos.mpr (one_pos.trans P)
  have S : √((A:ℝ)^2 + 4) = 2*x - A := by
    rw [show (A:ℝ)^2 + 4 = (2*x - A)^2 by linear_combination (-4) * root h hd]
    exact Real.sqrt_sq (by linarith)
  rw [S]
  constructor <;> linarith

/-- `β_{k+1}` and `β_k` lie on different sides of `1/α`. -/
lemma jump (k : ℕ) : (1/x < beta x (k+1) ↔ beta x k < 1/x) ∧
    (beta x (k+1) < 1/x ↔ 1/x < beta x k) := by
  have P := one_pos.trans (one_lt h hd)
  have E := equation h hd
  have B := beta_step h k
  rw [hd] at B
  have b := beta_pos h k
  have C : beta x (k+1) = 1/(A + beta x k) := by rw [← B, one_div_one_div]
  have D : 0 < A + beta x k := by rw [← B]; exact one_div_pos.mpr b
  rw [C, one_div_lt_one_div P D, one_div_lt_one_div D P]
  constructor <;> constructor <;> intro <;> linarith

/-- For all odd `k` we have `β_k > 1/α`. -/
lemma odd_side (j : ℕ) : 1/x < beta x (2*j+1) := by
  induction j with
  | zero =>
    refine (jump h hd 0).1.mpr ?_
    rw [beta_zero]
    exact one_div_pos.mpr (one_pos.trans (one_lt h hd))
  | succ j ih => exact (jump h hd (2*j+2)).1.mpr ((jump h hd (2*j+1)).2.mpr ih)

/-- Step 2. For `0 < c ≤ √(A² + 4)` there are infinitely many pairs. -/
lemma many {c : ℝ} (hc : 0 < c) (le : c ≤ √((A:ℝ)^2 + 4)) : (pairs x c).Infinite := by
  refine pairs_infinite (fractions_infinite h fun N => ⟨2*N+1, by omega, ?_⟩)
  rw [good_iff h hc, quotients h hd]
  have := odd_side h hd N
  have := (number h hd).2
  linarith

/-- Step 3. For `c > √(A² + 4)` there are only finitely many pairs; the integer is
`p² - A p q - q²`. -/
lemma few {c : ℝ} (lt : √((A:ℝ)^2 + 4) < c) : (pairs x c).Finite :=
  finite_pairs h A 1 (by push_cast; exact root h hd) (by linarith [(number h hd).1])
    (Real.sqrt_pos.mpr (by positivity)) lt

omit h hd in
/-- x.nt.continued-fractions.constant-digits.solution. For `A ≥ 1` the fractions with the constant
digit `A` converge to a number `α = [A; A, A, ...]`, the only irrational number with these partial
quotients. (a) `α = (A + √(A² + 4))/2`. (b) For real `c > 0` there are infinitely many pairs
exactly if `c ≤ √(A² + 4)`. -/
theorem constantDigits (hA : 1 ≤ A) : ∃ α : ℝ,
    (Tendsto (fun k => (EverySequence.P (fun _ => A) (k+1) : ℝ) / EverySequence.Q (fun _ => A) (k+1))
        atTop (𝓝 α) ∧ Irrational α ∧ (∀ k, a α k = A) ∧
      ∀ β : ℝ, Irrational β → (∀ k, a β k = A) → β = α) ∧
    α = (A + √((A:ℝ)^2 + 4))/2 ∧
    ∀ c : ℝ, 0 < c →
      ({z : ℤ × ℤ | 1 ≤ z.2 ∧ |α - (z.1:ℝ)/z.2| < 1/(c * (z.2:ℝ)^2)}.Infinite ↔
        c ≤ √((A:ℝ)^2 + 4)) := by
  obtain ⟨α, ⟨lim, h⟩, hd, un⟩ := EverySequence.everySequence (s := fun _ => A) fun _ => hA
  refine ⟨α, ⟨lim, h, hd, un⟩, (number h hd).1, fun c hc => ⟨fun inf => ?_, many h hd hc⟩⟩
  by_contra no
  exact inf (few h hd (not_le.mp no))

end
end Arche.Lessons.ContinuedFractions.ConstantDigits
