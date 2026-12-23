import Mathlib
import Arche.Lessons.Positive.Balance
import Arche.Lessons.Positive.Stationary
import Arche.Lessons.MarkovChains.Metropolis
import Arche.Lessons.MarkovChains.Steps

open Matrix Finset
open Arche.Lessons.Positive.Stationary
open Arche.Lessons.MarkovChains.Metropolis (Irred)
noncomputable section
namespace Arche.Lessons.Mixing.Hastings
variable {S : Type} [Fintype S] [DecidableEq S] {π : S → ℝ} {Q : Matrix S S ℝ}

/-- The entries for `x ≠ y`: a proposed move is accepted with the probability
`min(1, π_y q_yx / (π_x q_xy))`. -/
def move (π : S → ℝ) (Q : Matrix S S ℝ) (x y : S) : ℝ :=
  if 0 < Q x y then Q x y * min 1 (π y * Q y x / (π x * Q x y)) else 0

/-- The matrix of Metropolis and Hastings. -/
def hastings (π : S → ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ := fun x y =>
  if x = y then 1 - ∑ z ∈ univ.erase x, move π Q x z else move π Q x y

lemma off_diag {x y : S} (h : x ≠ y) : hastings π Q x y = move π Q x y := ite_eq_right h

omit [Fintype S] [DecidableEq S] in
lemma move_bounds (hp : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y) (x y : S) :
    0 ≤ move π Q x y ∧ move π Q x y ≤ Q x y := by
  unfold move
  split_ifs with h
  · have : 0 ≤ π y * Q y x / (π x * Q x y) :=
      div_nonneg (mul_nonneg (hp y).le (hQ y x)) (mul_pos (hp x) h).le
    exact ⟨mul_nonneg h.le (le_min zero_le_one this),
      mul_le_of_le_one_right h.le (min_le_left _ _)⟩
  · exact ⟨le_rfl, hQ x y⟩

omit [Fintype S] [DecidableEq S] in
/-- Step 1: between two states the smaller of the two flows passes. -/
lemma flow (hp : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y)
    (sym : ∀ x y, 0 < Q x y ↔ 0 < Q y x) (x y : S) :
    π x * move π Q x y = min (π x * Q x y) (π y * Q y x) := by
  unfold move
  split_ifs with h
  · have m := mul_pos (hp x) h
    rw [← mul_assoc, mul_min_of_nonneg _ _ m.le, mul_one, mul_div_cancel₀ _ m.ne']
  · have h1 : Q x y = 0 := le_antisymm (not_lt.mp h) (hQ x y)
    have h2 : Q y x = 0 := le_antisymm (not_lt.mp (mt (sym x y).mpr h)) (hQ y x)
    simp [h1, h2]

/-- The diagonal does not become smaller, and `P` is stochastic. -/
lemma stochastic (hp : ∀ x, 0 < π x) (hQ : Chain Q) : Chain (hastings π Q) := by
  have diag (x : S) : Q x x ≤ hastings π Q x x := by
    have s := hQ.2 x
    rw [← add_sum_erase _ _ (mem_univ x)] at s
    have := sum_le_sum fun z (_ : z ∈ univ.erase x) => (move_bounds hp hQ.1 x z).2
    rw [hastings, ite_eq_left rfl]
    linarith
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · by_cases h : x = y
    · subst h; exact (hQ.1 x x).trans (diag x)
    · rw [off_diag h]; exact (move_bounds hp hQ.1 x y).1
  · rw [← add_sum_erase _ _ (mem_univ x), sum_congr rfl fun z hz =>
      off_diag (ne_of_mem_erase hz).symm, hastings, ite_eq_left rfl]
    ring

lemma balance (hp : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y)
    (sym : ∀ x y, 0 < Q x y ↔ 0 < Q y x) (x y : S) :
    π x * hastings π Q x y = π y * hastings π Q y x := by
  by_cases h : x = y
  · rw [h]
  · rw [off_diag h, off_diag (Ne.symm h), flow hp hQ sym, flow hp hQ sym, min_comm]

omit [Fintype S] [DecidableEq S] in
/-- Step 2: the same moves are possible. -/
lemma move_pos (hp : ∀ x, 0 < π x) (sym : ∀ x y, 0 < Q x y ↔ 0 < Q y x) (x y : S) :
    0 < move π Q x y ↔ 0 < Q x y := by
  unfold move
  split_ifs with h
  · have := div_pos (mul_pos (hp y) ((sym x y).mp h)) (mul_pos (hp x) h)
    exact iff_of_true (mul_pos h (lt_min one_pos this)) h
  · exact iff_of_false (lt_irrefl _) h

/-- Reaching by positive powers and by paths of positive entries is the same. -/
lemma irred_iff {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) :
    Irred P ↔ ∀ x y, Relation.ReflTransGen (fun u v => 0 < P u v) x y := by
  simp_rw [MarkovChains.Steps.reach_iff P hP, MarkovChains.Steps.endpoint]
  rfl

lemma irreducible (hp : ∀ x, 0 < π x) (hQ : Chain Q)
    (sym : ∀ x y, 0 < Q x y ↔ 0 < Q y x) (irr : Irred Q) : Irred (hastings π Q) := by
  rw [irred_iff (stochastic hp hQ).1]
  rw [irred_iff hQ.1] at irr
  intro x y
  induction irr x y with
  | refl => exact .refl
  | @tail u v _ edge ih =>
    by_cases h : u = v
    · exact h ▸ ih
    · exact ih.tail (by rw [off_diag h]; exact (move_pos hp sym u v).mpr edge)

/-- Step 3: every other balanced correction accepts at most as much. -/
lemma largest (hp : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y)
    (sym : ∀ x y, 0 < Q x y ↔ 0 < Q y x) (P' : Matrix S S ℝ)
    (le : ∀ x y, x ≠ y → P' x y ≤ Q x y) (bal : ∀ x y, π x * P' x y = π y * P' y x)
    (x y : S) (h : x ≠ y) : P' x y ≤ hastings π Q x y := by
  have h1 := mul_le_mul_of_nonneg_left (le x y h) (hp x).le
  have h2 := mul_le_mul_of_nonneg_left (le y x h.symm) (hp y).le
  rw [← bal] at h2
  have := le_min h1 h2
  rw [← flow hp hQ sym, ← off_diag h] at this
  exact le_of_mul_le_mul_left this (hp x)

/-- Only the quotients of the weights matter. -/
lemma scale {c : ℝ} (hc : 0 < c) : hastings (fun x => c * π x) Q = hastings π Q := by
  have e (x y : S) : move (fun x => c * π x) Q x y = move π Q x y := by
    simp only [move, mul_assoc, mul_div_mul_left _ _ hc.ne']
  funext x y
  simp only [hastings, e]

/-- prob.mixing.hastings.proof -/
theorem metropolisHastings (hπ : π ∈ simplex S) (hp : ∀ x, 0 < π x) (hQ : Chain Q)
    (sym : ∀ x y, 0 < Q x y ↔ 0 < Q y x) :
    (Chain (hastings π Q) ∧ (∀ x y, π x * hastings π Q x y = π y * hastings π Q y x) ∧
      π ᵥ* hastings π Q = π) ∧
    (Irred Q → Irred (hastings π Q)) ∧
    (∀ P' : Matrix S S ℝ, Chain P' → (∀ x y, x ≠ y → P' x y ≤ Q x y) →
      (∀ x y, π x * P' x y = π y * P' y x) → ∀ x y, x ≠ y → P' x y ≤ hastings π Q x y) ∧
    ∀ c : ℝ, 0 < c → hastings (fun x => c * π x) Q = hastings π Q := by
  have st := stochastic hp hQ
  have bal := balance hp hQ.1 sym
  exact ⟨⟨st, bal, Positive.Balance.detailed _ st.1 st.2 π hπ.1 hπ.2 bal⟩,
    irreducible hp hQ sym, fun P' _ le b => largest hp hQ.1 sym P' le b, fun _ => scale⟩

end Arche.Lessons.Mixing.Hastings
