import Mathlib
open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Continuous
set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev T : ℝ := 1/10

/-- A classical solution on the rod, allowing the left time derivative at T. -/
structure Solution (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (1/10))
  start : ∀ x ∈ Icc (0:ℝ) 1, u x 0 = 1 - |2*x-1|
  ends : ∀ t ∈ Icc (0:ℝ) (1/10), u 0 t = 0 ∧ u 1 t = 0
  heat : ∀ t ∈ Ioc (0:ℝ) (1/10), ∃ g : ℝ → ℝ, ∀ x ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun y => u y t) (g x) x ∧
    ∃ b, HasDerivAt g b x ∧ HasDerivWithinAt (u x) b (Icc 0 (1/10)) t

private def a (n : ℕ) : ℝ := 4 / π^2 * (1 / (n:ℝ)^2) * (1 - cos (n*π))
private def freq (n : ℕ) : ℝ := n * π
private def wave (n : ℕ) (x t : ℝ) : ℝ :=
  a n * cos (freq n * (x-1/2)) * exp (-(freq n)^2 * t)
private def U (x t : ℝ) := ∑' n, wave n x t

private lemma apos (n : ℕ) : 0 ≤ a n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))

private lemma bern {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n:ℝ)^2 * cos (2 * π * n * x))
      (π^2 * (x^2-x+1/6)) := by
  convert hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero hx using 1
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Nat.factorial,
    Polynomial.map_monomial, Polynomial.eval_monomial, bernoulli_two, bernoulli_one]
  ring

private lemma phase (n : ℕ) (x : ℝ) :
    a n * cos (freq n * (x-1/2)) =
    4 / π^2 * (1 / (n:ℝ)^2 * cos (2 * π * n * (|x-1/2|/2)) -
    1 / (n:ℝ)^2 * cos (2 * π * n * (1/2-|x-1/2|/2))) := by
  have hh : cos (2 * π * n * (|x-1/2|/2)) = cos (freq n * (x-1/2)) := by
    rw [← cos_abs (freq n * _), abs_mul, abs_of_nonneg (by unfold freq; positivity : 0 ≤ freq n)]
    unfold freq
    congr 1; ring
  rw [show 2 * π * n * (1/2-|x-1/2|/2) = n*π - 2*π*n*(|x-1/2|/2) by ring,
    cos_nat_mul_pi_sub, hh, a, cos_nat_mul_pi]
  ring

private lemma initial (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => a n * cos (freq n * (x-1/2))) (1 - |2*x-1|) := by
  have h : |x - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₀ := abs_nonneg (x-1/2)
  have hy : |x-1/2|/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz : 1/2-|x-1/2|/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  simp_rw [phase]
  convert ((bern hy).sub (bern hz)).mul_left (4/π^2) using 1
  rw [show 2*x-1 = 2*(x-1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  ring

private lemma mass : HasSum a 1 := by
  simpa using initial (1/2) (by constructor <;> norm_num)

private lemma wave_end (n : ℕ) (x t : ℝ) (hx : x = 0 ∨ x = 1) : wave n x t = 0 := by
  rw [wave, phase]
  rcases hx with rfl | rfl <;> norm_num

private lemma wave_le (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖wave n x t‖ ≤ a n := by
  rw [Real.norm_eq_abs, wave, abs_mul, abs_mul, abs_of_nonneg (apos n), abs_of_pos (exp_pos _)]
  simpa using mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (apos n))
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (freq n))) ht))
    (exp_pos _).le (by simpa using apos n)

private lemma wave_sum (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n => wave n x t) :=
  Summable.of_norm_bounded mass.summable (fun n => wave_le n x ht)

