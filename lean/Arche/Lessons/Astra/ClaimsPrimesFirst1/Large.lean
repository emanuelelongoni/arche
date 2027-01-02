import Arche.Lessons.ElementaryPrimes.Smooth

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Large

open Arche.Lessons.ElementaryPrimes.Smooth
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def count (N : ℕ) :=
  #{m ∈ Icc 1 N | ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ Real.sqrt N < p}

lemma complement (N : ℕ) :
    Psi N ((N:ℝ)^(1/(2:ℝ))) + count N = N := by
  rw [Psi,Nat.floor_natCast,← Real.sqrt_eq_rpow]
  have h := card_filter_add_card_filter_not (s := Icc 1 N)
    (fun m => ∀ p : ℕ, p.Prime → p ∣ m → (p:ℝ) ≤ Real.sqrt N)
  push Not at h
  simpa [count] using h

/-- Complement the smooth numbers at u = 2, where the smooth-number
estimate counts disjoint sets of multiples of primes above the cutoff. -/
theorem certificate :
    Tendsto (fun N : ℕ => (count N : ℝ) / N) atTop (𝓝 (log 2)) := by
  have h := (smooth.2 2 (by norm_num) le_rfl).comp tendsto_natCast_atTop_atTop
  rw [rho_two.1] at h
  have t := h.const_sub 1
  rw [sub_sub_cancel] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (n:ℝ) ≠ 0 := by positivity
  have b := congrArg Nat.cast (α := ℕ) (β := ℝ) (complement n)
  rw [Nat.cast_add] at b
  simp only [Function.comp_apply]
  field_simp
  linarith

end
end Arche.Lessons.Astra.ClaimsPrimesFirst1.Large
