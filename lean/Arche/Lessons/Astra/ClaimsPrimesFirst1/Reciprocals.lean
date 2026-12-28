import Arche.Lessons.Astra.ClaimsPrimesFirst1.Account
import Arche.Lessons.AnalyticPrimes.Mertens

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Reciprocals

open Arche.Lessons.AnalyticPrimes.Mertens (A f c)
open Real Finset MeasureTheory

private lemma first {x : ℝ} (hx : 2 ≤ x) : |A x - log x| ≤ 3 := by
  have e : (Icc 0 ⌊x⌋₊).filter Nat.Prime = (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩, fun h => ⟨⟨Nat.zero_le _,h.1.2⟩,h.2⟩⟩
  unfold A c
  rw [← sum_filter,e]
  exact (Account.certificate x (by linarith)).le

private lemma df {t : ℝ} (ht : 2 ≤ t) : HasDerivAt f (-(t⁻¹) / log t ^ 2) t :=
  (hasDerivAt_log (by linarith : t ≠ 0)).inv (log_pos (by linarith)).ne'

private lemma endpoint {x : ℝ} (hx : 2 ≤ x) :
    1 - 3 * f x ≤ f x * A x ∧ f x * A x ≤ 1 + 3 * f x := by
  have l : 0 < log x := log_pos (by linarith)
  have eq : f x * log x = 1 := inv_mul_cancel₀ l.ne'
  have nn : 0 ≤ f x := (inv_pos.mpr l).le
  obtain ⟨a,b⟩ := abs_le.mp (first hx)
  constructor <;> linarith [mul_le_mul_of_nonneg_left a nn,mul_le_mul_of_nonneg_left b nn]

/-- Use Abel summation on the interval itself. The account's error of
three enters at both endpoints and under the integral against -f'. -/
theorem certificate (y x : ℝ) (hy : 2 ≤ y) (h : y < x) :
    |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
      log (log x / log y)| ≤ 6 / log y := by
  have y0 : 0 ≤ y := by linarith
  have hx := hy.trans h.le
  have ht (t) (u : t ∈ Set.Icc y x) : 2 ≤ t := hy.trans u.1
  have cont : ContinuousOn (deriv f) (Set.Icc y x) := by
    refine ContinuousOn.congr (f := fun t : ℝ => -(t⁻¹) / log t ^ 2) ?_
      (fun t u => (df (ht t u)).deriv)
    intro t u
    have h₁ : t ≠ 0 := by linarith [ht t u]
    have h₂ : log t ≠ 0 := (log_pos (by linarith [ht t u] : 1 < t)).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have eq : (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) =
      f x * A x - f y * A y - ∫ t in y..x, deriv f t * A t := by
    unfold A
    rw [intervalIntegral.integral_of_le h.le,← sum_mul_eq_sub_sub_integral_mul c y0 h.le
      (fun t u => (df (ht t u)).differentiableAt) cont.integrableOn_Icc, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · have hlog := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
      simp only [c,hp,ite_true,f]
      field_simp
    · simp [c,hp]
  have ia : IntervalIntegrable (fun t => deriv f t * A t) volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr
      (integrableOn_mul_sum_Icc c y0 cont.integrableOn_Icc)
  have aux (d : ℝ) :
      IntervalIntegrable (fun t => deriv f t * (log t + d)) volume y x ∧
      (∫ t in y..x, deriv f t * (log t + d)) =
        (-log (log x) + f x*d) - (-log (log y) + f y*d) := by
    have i : IntervalIntegrable (fun t => deriv f t * (log t + d)) volume y x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr
        (cont.mul ((continuousOn_id.log (fun t u => by
          change t ≠ 0
          linarith [ht t u])).add continuousOn_const)).integrableOn_Icc
    refine ⟨i,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -log (log t) + f t*d) ?_ i⟩
    rw [Set.uIcc_of_le h.le]
    intro t u
    have h₁ : t ≠ 0 := by linarith [ht t u]
    have h₂ := (log_pos (show 1 < t by linarith [ht t u])).ne'
    convert (((hasDerivAt_log h₁).log h₂).neg.add ((df (ht t u)).mul_const d)) using 1
    rw [(df (ht t u)).deriv]
    field_simp
    ring
  have neg (t) (u : t ∈ Set.Icc y x) : deriv f t ≤ 0 := by
    rw [(df (ht t u)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (y0.trans u.1))) (sq_nonneg _)
  have lo := intervalIntegral.integral_mono_on h.le (aux 3).1 ia fun t u =>
    mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp (first (ht t u))).2]) (neg t u)
  have up := intervalIntegral.integral_mono_on h.le ia (aux (-3)).1 fun t u =>
    mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp (first (ht t u))).1]) (neg t u)
  rw [(aux 3).2] at lo
  rw [(aux (-3)).2] at up
  rw [eq, log_div (log_pos (by linarith : 1 < x)).ne' (log_pos (by linarith : 1 < y)).ne',
    show 6 / log y = 6*f y from div_eq_mul_inv _ _,abs_le]
  obtain ⟨a,b⟩ := endpoint hx
  obtain ⟨d,e⟩ := endpoint hy
  constructor <;> linarith

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Reciprocals
