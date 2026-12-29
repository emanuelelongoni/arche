import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Exchange
noncomputable section

/-- A prefix law gives the probability of seeing a specified finite initial word. -/
abbrev PrefixLaw := List Bool → ℝ

def Exchangeable (P : PrefixLaw) : Prop :=
  ∀ u v : List Bool, u.Perm v → P u = P v

/-- The probability of a given prefix when the first bit is fixed and then alternates. -/
def alternatingFrom : Bool → PrefixLaw
  | _, [] => 1
  | b, x :: xs => if b = x then alternatingFrom (!b) xs else 0

def alternating (xs : List Bool) : ℝ :=
  (alternatingFrom true xs + alternatingFrom false xs) / 2

def constantCoin (xs : List Bool) : ℝ :=
  ((if false ∈ xs then 0 else 1 : ℝ) + (if true ∈ xs then 0 else 1 : ℝ)) / 2

/-- A word of independent tosses of bias p. -/
def coin (p : ℝ) (xs : List Bool) : ℝ :=
  p ^ xs.count true * (1 - p) ^ xs.count false

def fixedFirst : PrefixLaw
  | [] => 1
  | x :: xs => if x then coin (1/2) xs else 0

def mixture (w p q : ℝ) (xs : List Bool) : ℝ :=
  w * coin p xs + (1 - w) * coin q xs

theorem which_are_exchangeable :
    ¬ Exchangeable alternating ∧ Exchangeable constantCoin ∧ ¬ Exchangeable fixedFirst ∧
    (∀ w p q : ℝ, Exchangeable (mixture w p q)) ∧
    alternating [true, false] = 1/2 ∧ alternating [false, true] = 1/2 ∧
    alternating [true, false, true] = 1/2 ∧ alternating [true, true, false] = 0 ∧
    fixedFirst [true, false] = 1/2 ∧ fixedFirst [false, true] = 0 ∧
    constantCoin = mixture (1/2) 0 1 := by
  have a : alternating [true, false, true] = 1/2 := by norm_num [alternating, alternatingFrom]
  have b : alternating [true, true, false] = 0 := by norm_num [alternating, alternatingFrom]
  have c : fixedFirst [true, false] = 1/2 := by norm_num [fixedFirst, coin]
  have d : fixedFirst [false, true] = 0 := by norm_num [fixedFirst]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, a, b, c, d, ?_⟩
  · intro h
    have e := h [true, false, true] [true, true, false] (.cons true (.swap _ _ _))
    rw [a, b] at e
    norm_num at e
  · intro u v h
    simp only [constantCoin, h.mem_iff]
  · intro h
    have e := h [true, false] [false, true] (.swap _ _ _)
    rw [c, d] at e
    norm_num at e
  · intro w p q u v h
    simp only [mixture, coin, h.count_eq]
  · norm_num [alternating, alternatingFrom]
  · norm_num [alternating, alternatingFrom]
  · funext xs
    have zero (x : Bool) : (0 : ℝ) ^ xs.count x = if x ∈ xs then 0 else 1 := by
      split
      · exact zero_pow (List.count_pos_iff.mpr ‹x ∈ xs›).ne'
      · rw [List.count_eq_zero_of_not_mem ‹x ∉ xs›, pow_zero]
    simp only [mixture, coin, constantCoin, sub_zero, sub_self, zero, one_pow, mul_one, one_mul]
    ring

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Exchange
