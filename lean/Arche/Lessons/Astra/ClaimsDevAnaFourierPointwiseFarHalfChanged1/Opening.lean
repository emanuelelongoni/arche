import Mathlib

open Real intervalIntegral
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Opening

def f (x : ℝ) := max (cos (2*π*x)) 0

def mode (n : ℤ) (x : ℝ) : ℂ :=
  (f x : ℂ) * Complex.exp (-(↑(2*π*n*x : ℝ) * Complex.I))

-- One full period, beginning at the left endpoint of the positive arc.
def coeff (n : ℤ) := ∫ x in (-1/4:ℝ)..(3/4), mode n x

def c (n : ℤ) := ∫ x in (-1/4:ℝ)..(1/4), cos (2*π*n*x) * cos (2*π*x)

private lemma mirror (n : ℤ) : coeff n = (c n : ℂ) := by
  have hc : Continuous (mode n) := by unfold mode f; fun_prop
  have zero : (∫ x in (1/4:ℝ)..(3/4), mode n x) = 0 := by
    rw [integral_congr (g := fun _ => (0:ℂ)) _]
    · simp
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have neg := cos_nonpos_of_pi_div_two_le_of_le (x := 2*π*x)
      (by nlinarith [hx.1, pi_pos]) (by nlinarith [hx.2, pi_pos])
    simp [mode, f, max_eq_right neg]
  have eq (x : ℝ) (hx : x ∈ Set.uIcc (-1/4:ℝ) (1/4)) :
      mode n x + mode n (-x) = ↑(2 * (cos (2*π*n*x) * cos (2*π*x))) := by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have pos := cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2*π*x)
      (by nlinarith [hx.1, pi_pos]) (by nlinarith [hx.2, pi_pos])
    simp only [mode, f, mul_neg, cos_neg, max_eq_left pos, Complex.ofReal_neg,
      neg_mul, neg_neg]
    push_cast
    simp only [Complex.cos]
    ring_nf
  unfold coeff c
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable _ (1/4))
    (hc.intervalIntegrable _ _), zero, add_zero]
  have m := integral_comp_neg (a := (-1/4:ℝ)) (b := 1/4) (mode n)
  rw [show -(1/4:ℝ) = -1/4 by ring, show -(-1/4:ℝ) = 1/4 by ring] at m
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul]
  conv_lhs => rhs; rw [← m]
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => mode n (-t)) by fun_prop).intervalIntegrable _ _),
    integral_congr eq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  push_cast
  rfl

def kernel (r : ℝ) := ∫ x in (-1/4:ℝ)..(1/4), cos (2*π*r*x)

private lemma calcKernel {r : ℝ} (hr : r ≠ 0) :
    kernel r = sin (r*π/2) / (π*r) := by
  unfold kernel
  rw [integral_comp_mul_left cos (by positivity : 2*π*r ≠ 0), integral_cos, smul_eq_mul,
    show 2*π*r*(1/4) = r*π/2 by ring, show 2*π*r*(-1/4) = -(r*π/2) by ring, sin_neg]
  field_simp
  ring_nf

private lemma pair (n : ℤ) : c n = (kernel (n+1) + kernel (n-1)) / 2 := by
  apply (eq_div_iff two_ne_zero).2
  unfold c kernel
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
    ((show Continuous (fun x : ℝ => cos (2*π*(n+1)*x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => cos (2*π*(n-1)*x)) by fun_prop).intervalIntegrable _ _)]
  apply integral_congr
  intro x _
  simp only [show 2*π*(n+1)*x = 2*π*n*x + 2*π*x by ring,
    show 2*π*(n-1)*x = 2*π*n*x - 2*π*x by ring, cos_add, cos_sub]
  ring_nf

private lemma sym (n : ℤ) : c (-n) = c n := by simp [c, neg_mul, cos_neg]

private lemma even (k : ℕ) :
    c (2*k) = (-1:ℝ)^(k+1) / (π * (4*(k:ℝ)^2-1)) := by
  have lo : (2:ℝ)*k-1 ≠ 0 := by cases k <;> push_cast <;> linarith
  rw [pair]
  push_cast
  rw [calcKernel (by positivity), calcKernel lo,
    show (2*(k:ℝ)+1)*π/2 = π/2+k*π by ring,
    show (2*(k:ℝ)-1)*π/2 = k*π-π/2 by ring,
    sin_add_nat_mul_pi, sin_nat_mul_pi_sub, sin_pi_div_two, pow_succ (-1:ℝ) k]
  rw [show 4*(k:ℝ)^2-1 = (2*k-1)*(2*k+1) by ring]
  field_simp
  ring_nf

private lemma odd (k : ℕ) :
    c (2*k+1) = if k = 0 then 1/4 else 0 := by
  rw [pair]
  push_cast
  rw [add_sub_cancel_right, calcKernel (by positivity),
    show (2*(k:ℝ)+1+1)*π/2 = (↑(k+1 : ℕ):ℝ)*π by push_cast; ring, sin_nat_mul_pi]
  by_cases h : k = 0
  · simp [h, kernel]; norm_num
  rw [ite_eq_right h, calcKernel (by positivity), show 2*(k:ℝ)*π/2 = k*π by ring, sin_nat_mul_pi]
  simp

-- Pair the positive and negative frequencies at zero.
def S (N : ℕ) := c 0 + ∑ j ∈ Finset.range N, 2 * c (j+1)

private lemma zero : c 0 = 1/π := by
  have e := even 0
  norm_num at e
  simpa using e

private lemma one : c 1 = 1/4 := by simpa using odd 0

private lemma rat (n : ℕ) (h : 1 < n) : ∃ q : ℚ, c n * π = q := by
  rcases Nat.even_or_odd' n with ⟨k,rfl|rfl⟩
  · refine ⟨(-1:ℚ)^(k+1) / (4*k^2-1), ?_⟩
    push_cast
    rw [even, mul_comm π, div_mul_eq_div_div, div_mul_cancel₀ _ pi_ne_zero]
  · refine ⟨0, ?_⟩
    push_cast
    simp [odd, show k ≠ 0 by omega]

private lemma noExact (N : ℕ) : S N ≠ 1 := by
  cases N with
  | zero =>
    have e : (1:ℝ)/π < 1 := (div_lt_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
    simpa [S, zero] using e.ne
  | succ n =>
    have ex (m : ℕ) : ∃ q : ℚ, (S (m+1) - 1/2) * π = q := by
      induction m with
      | zero =>
        refine ⟨1, ?_⟩
        simp [S, zero, one]
        field_simp
        ring_nf
      | succ m ih =>
        obtain ⟨q,hq⟩ := ih
        obtain ⟨r,hr⟩ := rat (m+2) (by omega)
        refine ⟨q+2*r, ?_⟩
        rw [show S (m+1+1) = S (m+1) + 2*c ((m:ℤ)+1+1) by
          simp only [S, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring]
        push_cast at hr ⊢
        rw [show (m:ℤ)+1+1 = m+2 by ring]
        linear_combination hq + 2*hr
    obtain ⟨q,hq⟩ := ex n
    intro eq
    rw [eq] at hq
    apply irrational_pi
    refine ⟨2*q, ?_⟩
    push_cast
    linarith

set_option maxHeartbeats 600000 in
private lemma approx :
    |S 1 - 0.818| < 0.0006 ∧ |S 2 - 1.031| < 0.0006 ∧
    |S 4 - 0.988| < 0.0006 ∧ |S 6 - 1.006| < 0.0006 := by
  have a := even 1
  have b := odd 1
  have d := even 2
  have e := odd 2
  have g := even 3
  norm_num at a b d e g
  norm_num [S, Finset.sum_range_succ, zero, one, a,b,d,e,g, abs_lt]
  repeat' constructor
  all_goals field_simp; linarith [pi_gt_d6, pi_lt_d6]

theorem certificate :
    Function.Periodic f 1 ∧
    (∀ n, coeff n = (c n : ℂ)) ∧ (∀ n, c (-n) = c n) ∧
    c 0 = 1/π ∧ c 1 = 1/4 ∧
    (∀ k : ℕ, c (2*k+1) = if k = 0 then 1/4 else 0) ∧
    (∀ k : ℕ, c (2*k) = (-1:ℝ)^(k+1) / (π * (4*(k:ℝ)^2-1))) ∧
    (∀ N, (S N : ℂ) = coeff 0 + ∑ j ∈ Finset.range N, (coeff (j+1) + coeff (-(j+1)))) ∧
    (|S 1 - 0.818| < 0.0006 ∧ |S 2 - 1.031| < 0.0006 ∧
    |S 4 - 0.988| < 0.0006 ∧ |S 6 - 1.006| < 0.0006) ∧
    ∀ N, S N ≠ 1 := by
  refine ⟨?_, mirror, sym, zero, one, odd, even, ?_, approx, noExact⟩
  · intro x
    simp [f, mul_add, cos_add_two_pi]
  intro N
  simp only [S, mirror, sym, two_mul, Complex.ofReal_sum, Complex.ofReal_add]

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Opening
