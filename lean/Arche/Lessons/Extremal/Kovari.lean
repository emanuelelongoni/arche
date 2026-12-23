import Mathlib.Analysis.SpecialFunctions.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic
open SimpleGraph Finset
namespace Arche.Lessons.Extremal.Kovari
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Step 1. The pairs of a vertex `v` and a set `T` of `t` neighbours of `v`, counted twice. -/
lemma countTwice (s t : ℕ)
    (no : ∀ T : Finset V, #T = t → #{v | ∀ x ∈ T, G.Adj x v} < s) :
    ∑ v, (G.degree v).choose t ≤ (s - 1) * (Fintype.card V).choose t := by
  have pairs (v : V) : (G.degree v).choose t =
      ∑ T ∈ powersetCard t (univ : Finset V), if ∀ x ∈ T, G.Adj x v then 1 else 0 := by
    rw [← card_filter, ← card_neighborFinset_eq_degree, ← card_powersetCard]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_univ T, true_and]
    simp only [subset_iff, mem_neighborFinset, G.adj_comm v, and_comm]
  simp_rw [pairs]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (s - 1) fun T hT => ?_).trans_eq ?_
  · rw [← card_filter]
    exact Nat.le_sub_one_of_lt (no T (mem_powersetCard.mp hT).2)
  · rw [card_powersetCard, card_univ, smul_eq_mul, mul_comm]

/-- Step 2, the mean degree. For `t - 1 ≤ d` the convex function `x (x - 1) ⋯ (x - t + 1) / t!`
is at least `(d - t + 1) ^ t / t!` at `d`, and its mean value over the degrees is at least its
value at the mean. -/
lemma meanDegree [Nonempty V] (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (no : ∀ T : Finset V, #T = t → #{v | ∀ x ∈ T, G.Adj x v} < s)
    (d : ℝ) (hd : d = 2 * #G.edgeFinset / Fintype.card V) (big : (t : ℝ) - 1 ≤ d) :
    (d - t + 1) ^ t ≤ (s - 1) * (Fintype.card V : ℝ) ^ (t - 1) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have mean : ∑ v : V, (1 / (Fintype.card V : ℝ)) * G.degree v = d := by
    rw [← mul_sum, hd, div_eq_inv_mul (2 * _), one_div]
    congr 1
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have jensen := descPochhammer_eval_div_factorial_le_sum_choose (n := t) (t := univ)
    (fun v => G.degree v) (fun _ : V => 1 / (Fintype.card V : ℝ)) (fun _ _ => by positivity)
    (by simp [n0.ne']) (by rw [mean]; exact big)
  rw [mean, ← mul_sum] at jensen
  have low : (d - t + 1) ^ t ≤ (descPochhammer ℝ t).eval d := pow_le_descPochhammer_eval big
  have one : (∑ v, ((G.degree v).choose t : ℝ)) ≤ (s - 1) * (Fintype.card V).choose t := by
    have := countTwice G s t no
    rw [← Nat.cast_one, ← Nat.cast_sub hs]
    exact_mod_cast this
  have up : ((Fintype.card V).choose t : ℝ) ≤ (Fintype.card V : ℝ) ^ t / t.factorial :=
    Nat.choose_le_pow_div t _
  have s0 : (0 : ℝ) ≤ s - 1 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have f0 : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have chain : (d - t + 1) ^ t / t.factorial ≤
      1 / (Fintype.card V : ℝ) * ((s - 1) * ((Fintype.card V : ℝ) ^ t / t.factorial)) :=
    (div_le_div_of_nonneg_right low f0.le).trans <| jensen.trans <|
      mul_le_mul_of_nonneg_left (one.trans (mul_le_mul_of_nonneg_left up s0)) (by positivity)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [div_le_iff₀ f0] at chain
  refine chain.trans_eq ?_
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- comb.extremal.kovari.proof, for the graphs in which no `t` different vertices have `s` common
neighbours. -/
theorem kovari [Nonempty V] (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (no : ∀ T : Finset V, #T = t → #{v | ∀ x ∈ T, G.Adj x v} < s) :
    (#G.edgeFinset : ℝ) ≤ 1 / 2 * (((s : ℝ) - 1) ^ (1 / (t : ℝ)) *
      (Fintype.card V : ℝ) ^ (2 - 1 / (t : ℝ)) + (t - 1) * Fintype.card V) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have s0 : (0 : ℝ) ≤ s - 1 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * #G.edgeFinset / Fintype.card V := ⟨_, rfl⟩
  have m : (#G.edgeFinset : ℝ) = 1 / 2 * (d * Fintype.card V) := by
    rw [hd]; field_simp
  have goal : d ≤ ((s : ℝ) - 1) ^ (1 / (t : ℝ)) * (Fintype.card V : ℝ) ^ (1 - 1 / (t : ℝ)) +
      (t - 1) := by
    rcases lt_or_ge d ((t : ℝ) - 1) with small | big
    · have : 0 ≤ ((s : ℝ) - 1) ^ (1 / (t : ℝ)) * (Fintype.card V : ℝ) ^ (1 - 1 / (t : ℝ)) := by
        positivity
      linarith
    have key := meanDegree G s t hs ht no d hd big
    have root := Real.rpow_le_rpow (pow_nonneg (by linarith) t) key
      (show (0 : ℝ) ≤ 1 / t by positivity)
    rw [← Real.rpow_natCast (d - t + 1) t, ← Real.rpow_mul (by linarith),
      mul_one_div_cancel t0.ne', Real.rpow_one, Real.mul_rpow s0 (by positivity),
      ← Real.rpow_natCast _ (t - 1), ← Real.rpow_mul n0.le, Nat.cast_sub ht, Nat.cast_one,
      show ((t : ℝ) - 1) * (1 / t) = 1 - 1 / t by field_simp] at root
    linarith
  rw [m, show (2 : ℝ) - 1 / t = (1 - 1 / t) + 1 by ring, Real.rpow_add_one n0.ne']
  nlinarith [mul_le_mul_of_nonneg_right goal n0.le]
end Arche.Lessons.Extremal.Kovari
