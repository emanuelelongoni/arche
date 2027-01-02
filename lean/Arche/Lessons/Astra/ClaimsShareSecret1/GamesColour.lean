import Mathlib

/-! Try caught. The colouring may depend on the entire previous play,
including private choices, but it is fixed before the next line is drawn. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsShareSecret1.GamesColour

open Finset

variable {V Ω : Type*} {m : ℕ}

abbrev Net (V : Type*) (m : ℕ) := Fin m → V × V
abbrev Colour (V : Type*) := V → Fin 3

def correct (net : Net V m) (c : Colour V) : Prop :=
  ∀ i, c (net i).1 ≠ c (net i).2

/-- A fresh private choice for each round, with its distribution determined
by the history. A single possible choice models deterministic play. -/
structure Strategy (V Ω : Type*) [Fintype Ω] (m : ℕ) where
  weight : List (Ω × Fin m) → Ω → ℝ
  nonneg : ∀ h w, 0 ≤ weight h w
  total : ∀ h, ∑ w, weight h w = 1
  colour : List (Ω × Fin m) → Ω → Colour V

/-- Given the fixed colouring, draw a uniformly random line. A failed
test contributes zero, a passed test continues with the remaining rounds. -/
def draw (net : Net V m) (c : Colour V) (next : Fin m → ℝ) : ℝ :=
  (∑ i, if c (net i).1 ≠ c (net i).2 then next i else 0) / m

variable [Fintype Ω]

def survival (net : Net V m) (s : Strategy V Ω m) : ℕ → List (Ω × Fin m) → ℝ
  | 0, _ => 1
  | t + 1, h => ∑ w, s.weight h w * draw net (s.colour h w)
      (fun i => survival net s t ((w, i) :: h))

lemma draw_bound (net : Net V m) (hm : 0 < m) (c : Colour V) (bad : ¬ correct net c)
    (next : Fin m → ℝ) {a : ℝ} (ha : 0 ≤ a) (bound : ∀ i, next i ≤ a) :
    draw net c next ≤ a * (1 - 1 / (m : ℝ)) := by
  unfold correct at bad
  push Not at bad
  obtain ⟨j, hj⟩ := bad
  have pos : (0 : ℝ) < m := by positivity
  rw [draw, div_le_iff₀ pos, ← add_sum_erase _ _ (mem_univ j)]
  simp only [hj, ne_eq, not_true_eq_false, ite_false, zero_add]
  calc
    _ ≤ ∑ _i ∈ univ.erase j, a := by
      apply sum_le_sum
      intro i _
      split
      · exact bound i
      · exact ha
    _ = _ := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
      field_simp

/-- The bound holds conditionally upon any past history. -/
theorem colouring_game (net : Net V m) (hm : 0 < m) (impossible : ¬ ∃ c, correct net c)
    (s : Strategy V Ω m) (t : ℕ) (history : List (Ω × Fin m)) :
    survival net s t history ≤ (1 - 1 / (m : ℝ)) ^ t := by
  have low : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have nonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one low |>.trans (by norm_num))
  induction t generalizing history with
  | zero => simp [survival]
  | succ t ih =>
    rw [survival, pow_succ]
    calc
      _ ≤ ∑ w, s.weight history w * ((1 - 1 / (m : ℝ)) ^ t * (1 - 1 / (m : ℝ))) := by
        apply sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left
          (draw_bound net hm _ (fun hc => impossible ⟨_, hc⟩) _ (pow_nonneg nonneg t)
            (fun i => ih ((w, i) :: history))) (s.nonneg history w)
      _ = _ := by rw [← sum_mul, s.total, one_mul]

end Arche.Lessons.Astra.ClaimsShareSecret1.GamesColour
