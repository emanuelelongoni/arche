import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Tosses

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def k (n : ℕ) := ⌈2 * Real.logb 2 n⌉₊

def run (H : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {ω | 2 ≤ n ∧ ∀ j ∈ Finset.Ioc n (n + k n), ω ∈ H j}

private lemma size {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)^2 ≤ (2 : ℝ)^k n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : Real.logb 2 ((n : ℝ)^2) ≤ (k n : ℝ) := by
    rw [Real.logb_pow]
    norm_num [k]
    exact Nat.le_ceil _
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hh

private lemma event {H : ℕ → Set Ω} (hi : iIndepSet H μ)
    (hf : ∀ j, μ (H j) = ENNReal.ofReal (1/2)) (n : ℕ) :
    μ (run H n) ≤ ENNReal.ofReal (1/(n:ℝ)^2) := by
  by_cases hn : 2 ≤ n
  · have eq : run H n = ⋂ j ∈ Finset.Ioc n (n+k n), H j := by
      ext; simp [run, hn]
    rw [eq, hi.meas_biInter]
    simp only [hf, Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]
    rw [← ENNReal.ofReal_pow (by norm_num), div_pow, one_pow]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le
      (pow_pos (Nat.cast_pos.mpr (show 0 < n by omega)) _) (size hn))
  · simp [run, hn]

/-- Independence is used within each block only. The blocks themselves can overlap. -/
theorem certificate {H : ℕ → Set Ω} (hi : iIndepSet H μ)
    (hf : ∀ j, μ (H j) = ENNReal.ofReal (1/2)) :
    (∀ n, μ (run H n) ≤ ENNReal.ofReal (1/(n:ℝ)^2)) ∧
    ∀ᵐ ω ∂μ, {n | ω ∈ run H n}.Finite := by
  refine ⟨event hi hf, ae_finite_setOfPred_mem ?_⟩
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun n : ℕ => ENNReal.ofReal (1/(n:ℝ)^2))
    (fun n => event hi hf n)) ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_lt_top

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Tosses
