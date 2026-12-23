import Arche.Lessons.PadicAnalysis.Integers
import Arche.Lessons.PadicAnalysis.Logarithm
import Arche.Lessons.PadicAnalysis.MahlerDifferences

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Powers
open Integers Shared LogarithmTerms Logarithm MahlerDifferences

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_coe (a : ℤ_[p]) : ‖(a:ℚ_[p]) - 1‖ = ‖a - 1‖ := by
  rw [← PadicInt.coe_one, ← PadicInt.coe_sub]
  rfl

/-- Step 1. The binomial series converges uniformly to a continuous function with values in `ℤ_p`,
and by the binomial formula it has the usual values at the natural numbers. -/
lemma exists_power (a : ℤ_[p]) (ha : ‖a-1‖ < 1) :
    ∃ f : ℤ_[p] → ℤ_[p], Continuous f ∧ (∀ n : ℕ, f n = a^n) ∧
      ∀ x, Sums (fun n => binom x n * ((a:ℚ_[p])-1)^n) (f x : ℚ_[p]) := by
  have small : ‖(a:ℚ_[p])-1‖ < 1 := by rwa [norm_coe]
  obtain ⟨g, cg, hg⟩ := series_continuous (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small)
  have int (x : ℤ_[p]) : ‖g x‖ ≤ 1 := (hg x).norm_le fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small.le)).trans
      (binom_norm x n)
  refine ⟨fun x => ⟨g x, int x⟩, cg.subtype_mk _, fun m => PadicInt.ext ?_, fun x =>
    (hg x).congr fun n => mul_comm _ _⟩
  have fin := sums_finite (x := fun n => ((a:ℚ_[p])-1)^n * binom (m : ℤ_[p]) n) (m+1) fun n hn => by
    rw [binom_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have e := (hg m).unique fin
  change g m = _
  rw [e]
  have := add_pow ((a:ℚ_[p])-1) 1 m
  rw [sub_add_cancel] at this
  push_cast
  rw [this]
  exact sum_congr rfl fun n _ => by rw [binom_nat, one_pow, mul_one]

section function
variable {a : ℤ_[p]} {f : ℤ_[p] → ℤ_[p]} (hf : Continuous f) (h : ∀ n : ℕ, f n = a^n)
include hf h

/-- Step 1. The equation `a^(x+y) = a^x a^y` holds for all `x` and `y`, since it holds for natural
numbers: first for `y` in `ℕ` and `x` in `ℤ_p`, and then for all `y`. -/
lemma add (x y : ℤ_[p]) : f (x+y) = f x * f y := by
  have one (n : ℕ) : (fun x => f (x+n)) = fun x => f x * f n :=
    ext_nat (by fun_prop) (by fun_prop) fun m => by
      rw [← Nat.cast_add, h, h, h, pow_add]
  exact congrFun (ext_nat (f := fun y => f (x+y)) (g := fun y => f x * f y) (by fun_prop)
    (by fun_prop) fun n => congrFun (one n) x) y

/-- All values are `1` modulo `p`. -/
lemma close (ha : ‖a-1‖ < 1) (x : ℤ_[p]) : ‖f x - 1‖ ≤ (p:ℝ)⁻¹ := by
  have div (b : ℤ_[p]) : ‖b‖ < 1 ↔ ‖b‖ ≤ (p:ℝ)⁻¹ := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
      ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simp
  refine PadicInt.denseRange_natCast.induction_on (p := fun x : ℤ_[p] => ‖f x - 1‖ ≤ (p:ℝ)⁻¹) x
    (isClosed_le (by fun_prop) continuous_const) fun n => ?_
  rw [h, ← div]
  have := pow_close (u := (a:ℚ_[p])) (by rwa [norm_coe]) n
  rwa [← PadicInt.coe_pow, norm_coe] at this

/-- Step 2. `log (a^x) = x log a` for odd `p`, first for natural numbers and then by continuity:
on `1 + pℤ_p` the logarithm preserves distances. -/
lemma log_power (odd : p ≠ 2) (ha : ‖a-1‖ < 1) (x : ℤ_[p]) :
    plog (f x : ℚ_[p]) = x * plog (a : ℚ_[p]) := by
  have rho := inv_lt_rho odd
  have near (x : ℤ_[p]) : ‖(f x : ℚ_[p]) - 1‖ < LogarithmTerms.rho p := by
    rw [norm_coe]
    exact (close hf h ha x).trans_lt rho
  have near1 (x : ℤ_[p]) : ‖(f x : ℚ_[p]) - 1‖ < 1 := (near x).trans (rho_lt_one p)
  have f0 : f 0 = 1 := by simpa using h 0
  have dist (x y : ℤ_[p]) : plog (f x : ℚ_[p]) - plog (f y : ℚ_[p]) = plog (f (x-y) : ℚ_[p]) := by
    have := log_mul p (near1 (x-y)) (near1 y)
    rw [← PadicInt.coe_mul, ← add hf h, sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have cont : Continuous fun x => plog (f x : ℚ_[p]) := by
    rw [Metric.continuous_iff]
    intro y ε he
    obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.mp hf 0 ε he
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have := log_size p (near (x-y))
    rw [add_sub_cancel] at this
    rw [dist_eq_norm, dist, this]
    have := H (x-y) (by simpa [dist_eq_norm] using hx)
    rwa [f0, dist_eq_norm, ← norm_coe] at this
  refine congrFun (eq_of_nat cont (g := fun x => (x : ℚ_[p]) * plog (a : ℚ_[p])) (by fun_prop) fun m => ?_) x
  rw [h, PadicInt.coe_pow, log_pow p (by rwa [norm_coe]), PadicInt.coe_natCast]

/-- Step 2. For odd `p` and `a ≠ 1` the equation `a^x = 1` holds only for `x = 0`. -/
lemma eq_one (odd : p ≠ 2) (ha : ‖a-1‖ < 1) (ne : a ≠ 1) (x : ℤ_[p]) : f x = 1 ↔ x = 0 := by
  constructor
  · intro e
    have l := log_power hf h odd ha x
    have one : plog (1:ℚ_[p]) = 0 := by simpa using log_pow p (u := (1:ℚ_[p])) (by simp) 0
    rw [e, PadicInt.coe_one, one, eq_comm, mul_eq_zero] at l
    rcases l with l | l
    · exact PadicInt.ext l
    -- `|log a| = |a - 1|`
    · have near : ‖(a:ℚ_[p]) - 1‖ < rho p := by
        have := (close hf h ha 1).trans_lt (inv_lt_rho odd)
        rw [← Nat.cast_one, h, pow_one] at this
        rwa [norm_coe]
      have size := log_size p near
      rw [add_sub_cancel, l, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at size
      exact (ne (PadicInt.ext size)).elim
  · rintro rfl
    simpa using h 0

end function

/-- x.nt.padic-analysis.powers.solution. For `a ∈ 1 + pℤ_p` there is exactly one continuous function
`f` on `ℤ_p` with `f n = a^n` for natural `n`. It is given by the binomial series, and
`f (x+y) = f x * f y`. For odd `p` and `a ≠ 1` it has the value `1` only at `0`. For `p = 2` and
`a = -1` the logarithm of `a` is zero, and `f` is `1` at the even and `-1` at the odd numbers. -/
theorem powers (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (ha : ∃ b, a = 1 + p * b) :
    ∃ f : ℤ_[p] → ℤ_[p], (Continuous f ∧ ∀ n : ℕ, f n = a^n) ∧
      (∀ g : ℤ_[p] → ℤ_[p], Continuous g → (∀ n : ℕ, g n = a^n) → g = f) ∧
      (∀ x, Sums (fun n => binom x n * ((a:ℚ_[p])-1)^n) (f x : ℚ_[p])) ∧
      (∀ x y, f (x+y) = f x * f y) ∧
      (p ≠ 2 → a ≠ 1 → ∀ x, f x = 1 ↔ x = 0) ∧
      (p = 2 → a = -1 → plog (a:ℚ_[p]) = 0 ∧ ∀ x, f (2*x) = 1 ∧ f (2*x+1) = -1) := by
  have small : ‖a-1‖ < 1 := by
    obtain ⟨b, rfl⟩ := ha
    rw [add_sub_cancel_left, PadicInt.norm_lt_one_iff_dvd]
    exact dvd_mul_right _ _
  obtain ⟨f, cf, hf, series⟩ := exists_power a small
  refine ⟨f, ⟨cf, hf⟩, fun g cg hg => ext_nat cg cf fun m => (hg m).trans (hf m).symm, series,
    add cf hf, fun odd ne => eq_one cf hf odd small ne, ?_⟩
  rintro rfl rfl
  have even (x : ℤ_[2]) : f (2*x) = 1 :=
    congrFun (ext_nat (f := fun x => f (2*x)) (g := fun _ => 1) (by fun_prop) (by fun_prop)
      fun m => by
        have := hf (2*m)
        push_cast at this
        rw [this, pow_mul, neg_one_sq, one_pow]) x
  refine ⟨?_, fun x => ⟨even x, ?_⟩⟩
  · -- `(-1)^2 = 1`
    exact (log_zero 2 (by rwa [norm_coe])).mpr ⟨1, by push_cast; norm_num⟩
  · have := hf 1
    rw [Nat.cast_one, pow_one] at this
    rw [add cf hf, even, this, one_mul]

end Arche.Lessons.PadicAnalysis.Powers
