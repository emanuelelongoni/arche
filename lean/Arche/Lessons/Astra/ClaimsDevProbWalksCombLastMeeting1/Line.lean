import Arche.Drills.Items.PackOfCards
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Line

open Arche.Drills.Items.PackOfCards (tie tie_eq tie_limit)

/-- A signed step of a fair walk. -/
def step (head : Bool) : ℤ := if head then 1 else -1

/-- All (2m) bits are uniform. The first (m) encode one walk's steps and the
last (m) the negatives of the other walk's steps. -/
def meet {m : ℕ} (bits : Fin (2 * m) → Bool) : Prop :=
  (∑ i, step (bits i)) = 0

instance {m : ℕ} (bits : Fin (2 * m) → Bool) : Decidable (meet bits) :=
  inferInstanceAs (Decidable ((∑ i, step (bits i)) = 0))

/-- The sum being zero is exactly equality of the two positions from any common start. -/
theorem meet_iff_positions {m : ℕ} (bits : Fin (2 * m) → Bool) (start : ℤ) :
    meet bits ↔
      start + (∑ i : Fin m, step (bits (Fin.cast (by omega) (Fin.castAdd m i)))) =
      start + (∑ i : Fin m, -step (bits (Fin.cast (by omega) (Fin.natAdd m i)))) := by
  let row : Fin (m + m) → Bool := fun i => bits (Fin.cast (by omega) i)
  have reindex : (∑ i, step (bits i)) = ∑ i, step (row i) := by
    exact (Fintype.sum_equiv (finCongr (show m + m = 2 * m by omega))
      (fun i => step (row i)) (fun i => step (bits i)) (fun _ => rfl)).symm
  rw [meet, reindex, Fin.sum_univ_add, sum_neg_distrib]
  change (∑ i : Fin m, step (row (Fin.castAdd m i))) +
      (∑ i : Fin m, step (row (Fin.natAdd m i))) = 0 ↔
    start + (∑ i : Fin m, step (row (Fin.castAdd m i))) =
      start + -(∑ i : Fin m, step (row (Fin.natAdd m i)))
  omega

/-- The meeting probability after `m` steps from the same place. -/
def chance (m : ℕ) : ℝ :=
  (Fintype.card {bits : Fin (2 * m) → Bool // meet bits} : ℝ) /
    Fintype.card (Fin (2 * m) → Bool)

private theorem chance_eq (m : ℕ) : chance m = tie m := by
  have same (bits : Fin (2 * m) → Bool) :
      meet bits ↔ (univ.filter fun i => bits i = true).card = m := by
    have step_eq (bit : Bool) : step bit = 2 * (if bit = true then (1 : ℤ) else 0) - 1 := by
      cases bit <;> decide
    simp only [meet, step_eq, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
  unfold chance tie
  congr 2
  exact Fintype.card_congr (Equiv.subtypeEquivRight same)

private theorem chance_zero : chance 0 = 1 := by
  rw [chance_eq, tie_eq]
  norm_num [Nat.centralBinom]

private theorem recurrence (m : ℕ) :
    ((m : ℝ) + 1) * chance (m + 1) = ((m : ℝ) + 1 / 2) * chance m := by
  have identity := Nat.succ_mul_centralBinom_succ m
  have e : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by exact_mod_cast identity
  rw [chance_eq, chance_eq, tie_eq, tie_eq, pow_succ]
  field_simp
  nlinarith only [e]

private theorem sum_chances (n : ℕ) :
    1 + (∑ m ∈ range n, chance (m + 1)) = (2 * (n : ℝ) + 1) * chance n := by
  induction n with
  | zero => simp [chance_zero]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih, Nat.cast_succ]
    nlinarith only [recurrence n]

private theorem step_limit :
    Tendsto (fun m : ℕ => √(m : ℝ) * chance m) atTop (𝓝 (1 / √Real.pi)) := by
  have limit := tie_limit.div_const √Real.pi
  refine limit.congr fun m => ?_
  rw [chance_eq, Real.sqrt_mul Real.pi_pos.le]
  have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

private theorem mean_limit :
    Tendsto (fun h : ℕ => (∑ m ∈ range (h ^ 2), chance (m + 1)) / h)
      atTop (𝓝 (2 / √Real.pi)) := by
  have squares : Tendsto (fun h : ℕ => h ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun h : ℕ => by cases h <;> simp [pow_succ]) tendsto_id
  have main := step_limit.comp squares
  have correction := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have factor : Tendsto (fun h : ℕ => 2 + 1 / ((h ^ 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
    simpa [Function.comp_def] using (correction.comp squares).const_add (2 : ℝ)
  have limit := (factor.mul main).sub correction
  rw [sub_zero, mul_one_div] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hs := sum_chances (h ^ 2)
  change (2 + 1 / ((h ^ 2 : ℕ) : ℝ)) * (√(((h ^ 2 : ℕ) : ℝ)) * chance (h ^ 2)) -
    1 / (h : ℝ) = (∑ m ∈ range (h ^ 2), chance (m + 1)) / h
  push_cast at hs ⊢
  rw [Real.sqrt_sq hp.le]
  field_simp
  linear_combination hs.symm

/-- Both limits for the independent walks, and the leading decimals of the constants. -/
theorem certificate :
    Tendsto (fun m : ℕ => √(m : ℝ) * chance m) atTop (𝓝 (1 / √Real.pi)) ∧
    Tendsto (fun h : ℕ => (∑ m ∈ range (h ^ 2), chance (m + 1)) / h)
      atTop (𝓝 (2 / √Real.pi)) ∧
    0.564 < 1 / √Real.pi ∧ 1 / √Real.pi < 0.565 ∧
    1.128 < 2 / √Real.pi ∧ 2 / √Real.pi < 1.129 := by
  have hp := Real.sqrt_pos.2 Real.pi_pos
  have lower : (0.564 : ℝ) < 1 / √Real.pi := by
    rw [lt_div_iff₀ hp, ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    nlinarith [Real.pi_lt_d4]
  have upper : (1 / √Real.pi : ℝ) < 0.5645 := by
    rw [div_lt_iff₀ hp, ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    nlinarith [Real.pi_gt_d4]
  refine ⟨step_limit, mean_limit, lower, by linarith, ?_, ?_⟩ <;>
    rw [← mul_one_div] <;> linarith

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Line
