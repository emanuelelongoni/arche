import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Closed walks of length four

The lower bound for the number of closed walks of length four, by using the inequality between
the square of a mean and the mean of the squares once for vertices and once for pairs.
-/

open Finset

namespace Arche.Lessons.Extremal.Sidorenko

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The families `(x₁, x₂, x₃, x₄)` in which `x₁x₂`, `x₂x₃`, `x₃x₄`, `x₄x₁` are edges. -/
def closedWalks : Finset (V × V × V × V) :=
  {w | G.Adj w.1 w.2.1 ∧ G.Adj w.2.1 w.2.2.1 ∧ G.Adj w.2.2.1 w.2.2.2 ∧ G.Adj w.2.2.2 w.1}

/-- The probability `2m/n²` that two vertices chosen independently at random are neighbours. -/
noncomputable def density : ℝ := 2 * #G.edgeFinset / (Fintype.card V : ℝ) ^ 2

/-- The number of the common neighbours of `x` and `y`; for `x = y` it is the degree. -/
def common (x y : V) : ℕ := #{z | G.Adj x z ∧ G.Adj z y}

lemma common_self (x : V) : common G x x = G.degree x := by
  rw [common, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp [G.adj_comm z x]

/-- The degrees have the sum `p n²`. -/
lemma sum_degree [Nonempty V] :
    ∑ z, (G.degree z : ℝ) = density G * (Fintype.card V : ℝ) ^ 2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [density, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Step 1, the count: the triples `(x, z, y)` with `z` a neighbour of `x` and of `y`. -/
lemma sum_common : ∑ x, ∑ y, common G x y = ∑ z, G.degree z ^ 2 := by
  have h (z : V) : G.degree z ^ 2 = ∑ x, ∑ y, if G.Adj x z ∧ G.Adj z y then 1 else 0 := by
    have hd : G.degree z = ∑ x, if G.Adj z x then 1 else 0 := by
      rw [← G.card_neighborFinset_eq_degree, ← card_filter]
      congr 1
      ext x
      simp
    rw [sq, hd, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have := G.adj_comm x z
    split_ifs <;> simp_all
  simp_rw [h, common, card_filter]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- Step 1: `∑ c(x,y) ≥ p² n³`. -/
lemma step_one [Nonempty V] :
    density G ^ 2 * (Fintype.card V : ℝ) ^ 3 ≤ ∑ x, ∑ y, (common G x y : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc : ∑ x, ∑ y, (common G x y : ℝ) = ∑ z, (G.degree z : ℝ) ^ 2 := by
    exact_mod_cast sum_common G
  have hs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun z => (G.degree z : ℝ))
  rw [sum_degree, card_univ] at hs
  rw [hc]
  refine le_of_mul_le_mul_left ?_ hn
  calc _ = (density G * (Fintype.card V : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ _ := hs

/-- Step 2, the count: a closed walk of length four is a pair `(x₁, x₃)` with two common
neighbours `x₂` and `x₄`. -/
lemma card_closedWalks : #(closedWalks G) = ∑ x, ∑ y, common G x y ^ 2 := by
  have h : #(closedWalks G) = ∑ q : V × V, #(({z | G.Adj q.1 z ∧ G.Adj z q.2} : Finset V) ×ˢ
      ({z | G.Adj q.1 z ∧ G.Adj z q.2} : Finset V)) := by
    rw [← card_sigma]
    refine card_bij' (fun w _ => ⟨(w.1, w.2.2.1), (w.2.1, w.2.2.2)⟩)
      (fun s _ => (s.1.1, s.2.1, s.1.2, s.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hw
      simp only [closedWalks, mem_filter, mem_univ, true_and] at hw
      simp [hw.1, hw.2.1, hw.2.2.1.symm, hw.2.2.2.symm]
    · rintro ⟨⟨a, c⟩, b, d⟩ hw
      simp only [mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hw
      simp [closedWalks, hw.1.1, hw.1.2, hw.2.1.symm, hw.2.2.symm]
    · intros; rfl
    · intros; rfl
  rw [h, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [card_product, sq]
  rfl

/-- Certifies `comb.extremal.sidorenko.proof`: a graph with `n ≥ 1` vertices and density `p` has
at least `p⁴n⁴` closed walks of length four. -/
theorem sidorenko [Nonempty V] :
    density G ^ 4 * (Fintype.card V : ℝ) ^ 4 ≤ #(closedWalks G) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := step_one G
  have hs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun q => (common G q.1 q.2 : ℝ))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, card_univ, Fintype.card_prod] at hs
  have hc : (#(closedWalks G) : ℝ) = ∑ x, ∑ y, (common G x y : ℝ) ^ 2 := by
    exact_mod_cast card_closedWalks G
  rw [hc]
  have h0 : (0 : ℝ) ≤ density G ^ 2 * (Fintype.card V : ℝ) ^ 3 := by positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  refine le_of_mul_le_mul_left ?_ (pow_pos hn 2)
  calc _ = (density G ^ 2 * (Fintype.card V : ℝ) ^ 3) ^ 2 := by ring
    _ ≤ _ := h2
    _ ≤ _ := hs
    _ = _ := by push_cast; ring

end Arche.Lessons.Extremal.Sidorenko
