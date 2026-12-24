import Arche.Lessons.ElementaryPrimes.MangoldtSums
import Arche.Lessons.ArithmeticFunctions.MoebiusSum
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

/-! Selberg's formula: nt.elementary-primes.selberg.proof. -/

namespace Arche.Lessons.ElementaryPrimes.Selberg
open Finset Real
open Arche.Lessons.ElementaryPrimes.Defs
open Arche.Lessons.ArithmeticFunctions
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Chebyshev

/-- Möbius inversion of `log = Λ * 1`. -/
lemma mangoldt_eq {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (μ d : ℝ) * log ((m / d : ℕ) : ℝ) = Λ m := by
  have h := (MoebiusSum.viaExchange (A := ℝ) (fun n => Λ n) (fun n => log (n : ℝ))).mp
    (fun n _ => ArithmeticFunction.vonMangoldt_sum.symm) m hm
  rw [h, ← Nat.sum_div_divisors m (fun d => (μ d : ℝ) * log ((m / d : ℕ) : ℝ))]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm.ne']

/-- Step 1, the inner sum over the divisors of `m`. -/
lemma inner {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (μ d : ℝ) * log (x / d) = (if m = 1 then log x else 0) + Λ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ d ∈ m.divisors, (μ d : ℝ) * log (x / d) =
      (μ d : ℝ) * log (x / m) + (μ d : ℝ) * log ((m / d : ℕ) : ℝ) := by
    intro d hd
    have dm := Nat.dvd_of_mem_divisors hd
    have d0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos dm hm
    rw [← mul_add, ← log_mul (by positivity) (by rw [Nat.cast_div dm d0.ne']; positivity),
      Nat.cast_div dm d0.ne']
    congr 2
    field_simp
  rw [sum_congr rfl e, sum_add_distrib, mangoldt_eq hm, ← sum_mul]
  have s : ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
    exact_mod_cast MoebiusSum.divisorSum m hm
  rw [s]
  split_ifs with h
  · subst h; simp
  · simp

/-- Step 1. The inversion formula with a logarithm. -/
lemma inversion (F : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (log (x / n) * ∑ k ∈ Ioc 0 ⌊x / n⌋₊, F (x / n / k)) =
      F x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * F (x / n) := by
  have one : 1 ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr ⟨one_pos, Nat.le_floor (by simpa using hx)⟩
  calc _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, ∑ k ∈ Ioc 0 ⌊x / d⌋₊,
        (μ d : ℝ) * log (x / d) * F (x / ((d * k : ℕ) : ℝ)) := by
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.cast_mul, div_div, mul_assoc]
    _ = ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ m.divisors, (μ d : ℝ) * log (x / d) * F (x / m) := by
        rw [← pairs x (fun d k => (μ d : ℝ) * log (x / d) * F (x / ((d * k : ℕ) : ℝ)))]
        refine sum_congr rfl fun m _ => sum_congr rfl fun d hd => ?_
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = ∑ m ∈ Ioc 0 ⌊x⌋₊, ((if m = 1 then log x * F x else 0) + Λ m * F (x / m)) := by
        refine sum_congr rfl fun m hm => ?_
        rw [← sum_mul, inner (by linarith) (mem_Ioc.mp hm).1, add_mul]
        split_ifs with h
        · subst h; simp
        · simp
    _ = _ := by
        rw [sum_add_distrib, sum_ite_eq' _ 1 (fun _ => log x * F x), ite_eq_left one, mul_comm]

/-- The function of step 2. -/
noncomputable def F (x : ℝ) : ℝ := ψ x - x + HarmonicSum.gamma + 1

/-- The constant of step 2. -/
noncomputable def K₁ : ℝ := 3 + |HarmonicSum.gamma + 1|

lemma K₁_pos : 0 < K₁ := by unfold K₁; positivity

lemma sum_inv {x : ℝ} : ∑ n ∈ Ioc 0 ⌊x⌋₊, x / (n : ℝ) = x * HarmonicSum.H x := by
  rw [HarmonicSum.H, HarmonicSum.h, mul_sum]
  exact sum_congr (by ext; simp; omega) fun n _ => by ring

/-- Step 2. The sums of `F (x / n)` are small. -/
lemma small {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, F (x / n)| ≤ K₁ * (1 + log x) := by
  have x0 : 0 < x := by linarith
  have l : 0 ≤ log x := log_nonneg hx
  have e : ∑ n ∈ Ioc 0 ⌊x⌋₊, F (x / n) =
      (∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) - (x * log x - x))
        - x * (HarmonicSum.H x - log x - HarmonicSum.gamma)
        - (HarmonicSum.gamma + 1) * (x - ⌊x⌋₊) := by
    simp only [F, add_assoc, sum_add_distrib, sum_sub_distrib, sum_inv, sum_psi_div]
    simp
    ring
  have a := MangoldtSums.sum_log_abs hx
  have b : |x * (HarmonicSum.H x - log x - HarmonicSum.gamma)| ≤ 2 := by
    rw [abs_mul, abs_of_pos x0]
    calc _ ≤ x * (2 / x) := mul_le_mul_of_nonneg_left (HarmonicSum.estimate hx) x0.le
      _ = 2 := by field_simp
  have c : |(HarmonicSum.gamma + 1) * (x - ⌊x⌋₊)| ≤ |HarmonicSum.gamma + 1| := by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [Nat.floor_le x0.le]
    · linarith [Nat.lt_floor_add_one x]
  rw [e]
  calc _ ≤ (1 + log x) + 2 + |HarmonicSum.gamma + 1| :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a b)) c)
    _ ≤ _ := by
        have := mul_nonneg (abs_nonneg (HarmonicSum.gamma + 1)) l
        unfold K₁; nlinarith

/-- Step 3. A square of a logarithm is small compared with the root. -/
lemma log_sq {x : ℝ} (hx : 1 ≤ x) : log x * (1 + log x) ≤ 16 * √x := by
  set s := √√x
  have s1 : 1 ≤ s := by rw [one_le_sqrt, one_le_sqrt]; exact hx
  have e : √x = s ^ 2 := (sq_sqrt (sqrt_nonneg _)).symm
  have e' : x = s ^ 4 := by
    calc x = √x ^ 2 := (sq_sqrt (by linarith)).symm
      _ = s ^ 4 := by rw [e]; ring
  have l : log x ≤ 4 * (s - 1) := by
    rw [e', log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by linarith : 0 < s)]
  have l0 := log_nonneg hx
  rw [e]
  nlinarith

lemma sum_inv_sqrt (N : ℕ) : ∑ n ∈ Ioc 0 N, 1 / √(n : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have p : 0 < √((N + 1 : ℕ) : ℝ) := sqrt_pos.mpr (by positivity)
    have a : √((N + 1 : ℕ) : ℝ) ^ 2 = N + 1 := by rw [sq_sqrt (by positivity)]; push_cast; ring
    have b : √(N : ℝ) ^ 2 = N := sq_sqrt (by positivity)
    have : 1 / √((N + 1 : ℕ) : ℝ) ≤ 2 * √((N + 1 : ℕ) : ℝ) - 2 * √(N : ℝ) := by
      rw [div_le_iff₀ p]
      nlinarith [sq_nonneg (√((N + 1 : ℕ) : ℝ) - √(N : ℝ))]
    linarith

lemma sum_sqrt {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, √(x / n) ≤ 2 * x := by
  have x0 : 0 ≤ x := by linarith
  calc _ = √x * ∑ n ∈ Ioc 0 ⌊x⌋₊, 1 / √(n : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by rw [sqrt_div x0]; ring
    _ ≤ √x * (2 * √x) := by
        refine mul_le_mul_of_nonneg_left ((sum_inv_sqrt _).trans ?_) (sqrt_nonneg _)
        gcongr
        exact Nat.floor_le x0
    _ = 2 * x := by nlinarith [mul_self_sqrt x0]

/-- Step 3. The estimate after inversion. -/
lemma inverted {x : ℝ} (hx : 1 ≤ x) :
    |F x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * F (x / n)| ≤ 32 * K₁ * x := by
  rw [← inversion F hx]
  calc _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, 16 * K₁ * √(x / n) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
        have h := one_le_div hn
        have l := log_nonneg h
        have m : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        rw [abs_mul, abs_mul, abs_of_nonneg l]
        calc _ ≤ 1 * (log (x / n) * (K₁ * (1 + log (x / n)))) := by
              refine mul_le_mul m (mul_le_mul_of_nonneg_left (small h) l) (by positivity) one_pos.le
          _ = K₁ * (log (x / n) * (1 + log (x / n))) := by ring
          _ ≤ K₁ * (16 * √(x / n)) := mul_le_mul_of_nonneg_left (log_sq h) K₁_pos.le
          _ = _ := by ring
    _ ≤ _ := by
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (sum_sqrt hx) (by linarith [K₁_pos] : 0 ≤ 16 * K₁)
        linarith

/-- nt.elementary-primes.selberg.proof. Selberg's formula. -/
theorem selberg : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    |ψ x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * log x| ≤ K * x := by
  set c := HarmonicSum.gamma + 1
  refine ⟨32 * K₁ + 6 * |c| + 5, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have e : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * F (x / n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n + c * ψ x := by
    conv_rhs => rw [Chebyshev.psi]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by simp only [F, c]; ring
  have i := inverted hx
  have a := mul_le_mul_of_nonneg_left (MangoldtSums.sum_div hx) x0.le
  have p := MangoldtSums.psi_le hx
  have b : |c * ψ x| ≤ |c| * (5 * x) := by
    rw [abs_mul, abs_of_nonneg (Chebyshev.psi_nonneg x)]
    exact mul_le_mul_of_nonneg_left p (abs_nonneg _)
  have l : |c * log x| ≤ |c| * x := by
    rw [abs_mul, abs_of_nonneg (log_nonneg hx)]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos x0]) (abs_nonneg _)
  have split : ψ x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * log x =
      (F x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * F (x / n))
        + x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x) - c * ψ x - c * log x := by
    rw [e]; simp only [F, c]; ring
  rw [split]
  rw [← abs_of_pos x0, ← abs_mul, abs_of_pos x0] at a
  calc _ ≤ 32 * K₁ * x + x * 5 + |c| * (5 * x) + |c| * x :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add i a)) b)) l)
    _ = _ := by ring

end Arche.Lessons.ElementaryPrimes.Selberg
