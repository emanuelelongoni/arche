import Mathlib
import Arche.Lessons.Statistics.CramerRaoCoin

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Reports

open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.CramerRao
open Arche.Lessons.Statistics.CramerRaoCoin
open MeasureTheory Set

noncomputable section

def both (t : ℝ) (b : Bool) := if b then t ^ 2 else 1 - t ^ 2

/-- Index the waiting time by the number n of tails before the first head.
The report itself is n+1. -/
def waitMass (t : ℝ) (n : ℕ) := (1 - t) ^ n * t

lemma waitScore {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    score waitMass t n = 1/t - n/(1-t) := by
  have hp := sub_pos.mpr ht.2
  have ht0 := ht.1
  have hd := ((((hasDerivAt_id' t).const_sub 1).pow n).mul (hasDerivAt_id' t)).deriv
  unfold score dp waitMass
  rw [ite_eq_left (by positivity)]
  erw [hd]
  simp only [Pi.pow_apply]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp
    ring

lemma waitHalf (n : ℕ) : waitMass (1/2) n = (1/2 : ℝ)^n * (1/2) := by
  rw [waitMass, show (1 : ℝ) - 1/2 = 1/2 by norm_num]

lemma moments :
    HasSum (fun n : ℕ => waitMass (1/2) n * (n + 1 : ℝ)) 2 ∧
    HasSum (fun n : ℕ => waitMass (1/2) n * ((n + 1 : ℝ) - 2)^2) 2 := by
  have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have zero : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
    convert hasSum_geometric_of_norm_lt_one h using 1
    norm_num
  have one : HasSum (fun n : ℕ => (n : ℝ) * (1/2 : ℝ)^n) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one h using 1
    norm_num
  have two : HasSum (fun n : ℕ => (n : ℝ)^2 * (1/2 : ℝ)^n) 6 := by
    convert hasSum_pow_mul_geometric_of_norm_lt_one 2 h using 1
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]
  constructor
  · have s := (one.add zero).mul_right (1/2)
    rw [show (2 + 2 : ℝ) * (1/2) = 2 by norm_num] at s
    exact s.congr_fun fun n => by rw [waitHalf]; ring
  · have s := ((two.sub (one.mul_left 2)).add zero).mul_right (1/2)
    rw [show (6 - 2 * 2 + 2 : ℝ) * (1/2) = 2 by norm_num] at s
    exact s.congr_fun fun n => by rw [waitHalf]; ring

theorem information_of_reports :
    info coin coinMass (1/2) = ENNReal.ofReal 4 ∧
    info (tosses 10) (prodDensity coinMass 10) (1/2) = ENNReal.ofReal 40 ∧
    info (tosses 2) (prodDensity coinMass 2) (1/2) = ENNReal.ofReal 8 ∧
    score both (1/2) true = 4 ∧ score both (1/2) false = -4/3 ∧
    (∑ b : Bool, both (1/2) b * score both (1/2) b ^ 2) = 16/3 ∧
    (16/3 : ℝ) < 8 ∧
    (∀ n : ℕ, score waitMass (1/2) n = 4 - 2 * (n + 1 : ℝ)) ∧
    HasSum (fun n : ℕ => waitMass (1/2) n * score waitMass (1/2) n ^ 2) 8 := by
  have ht : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have single : info coin coinMass (1/2) = ENNReal.ofReal 4 := by
    rw [info_coin ht]
    norm_num
  have many (n : ℕ) : info (tosses n) (prodDensity coinMass n) (1/2) =
      ENNReal.ofReal ((n : ℝ) * 4) := by
    obtain ⟨-, -, add⟩ := (cramerRao (S := fun _ => 0)).2 smoothOne _ ht
      (by rw [single]; exact ENNReal.ofReal_lt_top) n
    change info (fun t => Measure.pi fun _ : Fin n => coin t) _ _ = _
    rw [add, single, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have yes : score both (1/2) true = 4 := by norm_num [score, both, dp]
  have no : score both (1/2) false = -4/3 := by norm_num [score, both, dp]
  have waiting (n : ℕ) : score waitMass (1/2) n = 4 - 2 * (n + 1 : ℝ) := by
    rw [waitScore ht]; ring
  refine ⟨single, by rw [many]; norm_num, by rw [many]; norm_num, yes, no, ?_,
    by norm_num, waiting, ?_⟩
  · rw [Fintype.sum_bool, yes, no]
    norm_num [both]
  · have s := moments.2.mul_left 4
    rw [show (4 * 2 : ℝ) = 8 by norm_num] at s
    exact s.congr_fun fun n => by rw [waiting]; ring

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Reports
