import Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Rare
open Arche.Lessons.Astra.ClaimsAveragesSettle1.Friends
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def time (k : ℕ) := 2^(k+1)

lemma above (k : ℕ) : k < time k := (Nat.lt_two_pow_self).trans
  (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self k))

lemma growth : StrictMono time := fun _ _ h =>
  pow_lt_pow_right₀ (by decide) (Nat.add_lt_add_right h _)

/-- At time n the sum includes precisely the payoffs at dates 2,4,8,... up to n. -/
def total (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, if time k ≤ n then Y k ω else 0

def average (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := total Y n ω / n

omit [MeasurableSpace Ω] in
lemma jump (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    total Y (time k) ω = total Y (time k - 1) ω + Y k ω := by
  let n := time k
  have hn : k < n := above k
  have e : total Y (time k - 1) ω =
      ∑ j ∈ Finset.range n, if time j ≤ n-1 then Y j ω else 0 := by
    conv_rhs => rw [show n = n-1+1 by omega,Finset.sum_range_succ]
    have f := above (n-1)
    simp [Nat.sub_add_cancel (show 1 ≤ n by omega), f.not_ge,total,n]
  rw [e]
  have z : Y k ω = ∑ j ∈ Finset.range n, if k = j then Y j ω else 0 := by
    simp [Finset.mem_range.mpr hn]
  conv_rhs => rhs; rw [z]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with l|rfl|r
  · have h : time j ≤ n-1 := by have : time j < n := growth l; omega
    simp [l.ne',h, (growth l).le]
  · simp [show ¬time j ≤ n-1 by unfold n at *;omega]
  · have h : n < time j := growth r
    simp [r.ne, (growth r).not_ge, show ¬ time j ≤ n-1 by omega]

#check mul_meas_ge_le_integral_of_nonneg
#check meas_ge_le_lintegral_div
#check measureReal_union
#check measureReal_congr
#check Integrable.finsetSum
#check Finset.abs_sum_le_sum_abs
#check tendsto_sub_atTop_nat
#check tendsto_natCast_atTop_atTop
#check Filter.Tendsto.atTop_sub_const
