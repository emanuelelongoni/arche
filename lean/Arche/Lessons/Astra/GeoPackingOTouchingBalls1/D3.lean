import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Laplace
import Arche.Lessons.Packing.Delsarte
import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Weights

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.D3
noncomputable section

open Arche.Lessons.Approximation.Legendre
open Arche.Lessons.Packing.Delsarte (bound)
open Arche.Lessons.Pde.MeanValue (E)
open Polynomial Shared

open Weights

private lemma lower (k : ℕ) (hk : 700 ≤ k) (t q : ℝ) (hl : -1 < t) (hr : t < 1)
    (hq : 0 < q) (hs : 1 ≤ q^2 * (1-t^2)) :
    -(q * 0.04745) ≤ (P k).eval t := by
  have ht : 0 < 1-t^2 := by nlinarith
  have hb : 1 / Real.sqrt (1-t^2) ≤ q := by
    apply (div_le_iff₀ (by positivity)).mpr
    have e : 1 ≤ (q * Real.sqrt (1-t^2))^2 := by rw [mul_pow, Real.sq_sqrt ht.le]; exact hs
    nlinarith [show 0 < q * Real.sqrt (1-t^2) by positivity]
  have hc : Real.sqrt (Real.pi / (2*k)) ≤ 0.04745 := by
    have kp : (700 : ℝ) ≤ k := by exact_mod_cast hk
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [Real.pi_lt_d4]
  exact (abs_le.mp ((Laplace.bound k (by omega) t hl hr).trans
    (mul_le_mul hb hc (by positivity) hq.le))).1

private lemma big (k : ℕ) (hk : 700 ≤ k) : 0 < total (fun t => (P k).eval t) := by
  have neg : -1 ≤ (P k).eval (-1) := by
    have e := congrArg (eval (1 : ℝ)) (parity k)
    simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_C, endpoint, mul_one] at e
    rw [e]
    rcases neg_one_pow_eq_or ℝ k with h | h <;> norm_num [h]
  unfold total
  simp only [endpoint]
  linarith only [neg,
    lower k hk (-19/20) 3.2026 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-9/10) 2.2942 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-17/20) 1.8984 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-1/2) 1.1548 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-9/20) 1.1198 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-1/4) 1.0328 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-1/5) 1.0207 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (-3/20) 1.0115 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lower k hk (1/2) 1.1548 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

def admissible (m : ℕ) (c : ℕ → ℝ) (f : ℝ[X]) : Prop :=
  0 < c 0 ∧ (∀ k ≤ m, 0 ≤ c k) ∧
  f = ∑ k ∈ Finset.range (m+1), C (c k) * P k ∧
  ∀ t : ℝ, -1 ≤ t → t ≤ 1/2 → f.eval t ≤ 0

def coef : ℕ → ℝ
  | 0 => 348
  | 1 => 6866/7
  | 2 => 1310
  | 3 => 1152
  | 4 => 648
  | 5 => 1296/7
  | _ => 0

def poly : ℝ[X] := (2*X - 1) * (3*X + 1)^2 * (9*X + 8)^2

private lemma good : admissible 5 coef poly := by
  refine ⟨by norm_num [coef], fun k hk => ?_, ?_, ?_⟩
  · interval_cases k <;> norm_num [coef]
  · refine Polynomial.funext fun t => ?_
    have h2 : (P 2).eval t = (3*t^2 - 1)/2 := by
      have h := step 1 (by decide) t
      norm_num [p1, p0] at h
      linarith only [h]
    have h3 : (P 3).eval t = (5*t^3-3*t)/2 := by
      have h := step 2 (by decide) t
      norm_num [h2, p1] at h
      linarith only [h]
    have h4 : (P 4).eval t = (35*t^4-30*t^2+3)/8 := by
      have h := step 3 (by decide) t
      norm_num [h3, h2] at h
      linarith only [h]
    have h5 : (P 5).eval t = (63*t^5-70*t^3+15*t)/8 := by
      have h := step 4 (by decide) t
      norm_num [h4, h3] at h
      linarith only [h]
    norm_num [poly, Finset.sum_range_succ, coef, p0, p1, h2, h3, h4, h5]
    ring
  · intro t _ ht
    simp only [poly, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_ofNat]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

private lemma ratio : poly.eval 1 / coef 0 = 1156 / 87 := by norm_num [poly, coef]

private lemma allDegrees (k : ℕ) : 0 < total (fun t => (P k).eval t) :=
  if h : k < 700 then Weights.finite k h else big k (by omega)

private lemma universal (m : ℕ) (c : ℕ → ℝ) (f : ℝ[X]) (h : admissible m c f) :
    521/40 ≤ f.eval 1 / c 0 := by
  obtain ⟨hc, hn, e, sign⟩ := h
  have up : total (fun t => f.eval t) ≤ 40 * f.eval 1 := by
    simp only [total]
    linarith only [
      sign (-1) (by norm_num) (by norm_num),
      sign (-19/20) (by norm_num) (by norm_num),
      sign (-9/10) (by norm_num) (by norm_num),
      sign (-17/20) (by norm_num) (by norm_num),
      sign (-1/2) (by norm_num) (by norm_num),
      sign (-9/20) (by norm_num) (by norm_num),
      sign (-1/4) (by norm_num) (by norm_num),
      sign (-1/5) (by norm_num) (by norm_num),
      sign (-3/20) (by norm_num) (by norm_num),
      sign (1/2) (by norm_num) (by norm_num)]
  have swap : total (fun t => f.eval t) =
      ∑ k ∈ Finset.range (m+1), c k * total (fun t => (P k).eval t) := by
    simp only [e, total, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [swap] at up
  have lo := Finset.single_le_sum (f := fun k => c k * total (fun t => (P k).eval t))
    (fun k hk => mul_nonneg (hn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (allDegrees k).le)
    (show 0 ∈ Finset.range (m+1) by simp)
  have both := lo.trans up
  simp only [total, p0] at both
  apply (le_div_iff₀ hc).mpr
  linarith only [both]

theorem certificate :
    admissible 5 coef poly ∧
    poly.eval 1 / coef 0 = 1156 / 87 ∧ (1156 : ℝ) / 87 < 14 ∧
    (∀ a C, Touching a C → C.Finite ∧ C.ncard ≤ 13) ∧
    (∀ m c f, admissible m c f → 521/40 ≤ f.eval 1 / c 0) ∧
    (13 : ℝ) < 521/40 := by
  refine ⟨good, ratio, by norm_num, transfer ?_, universal, by norm_num⟩
  intro n x h
  have b := bound (n := 3) le_rfl (s := 1/2) (by norm_num) (by norm_num) x h.1 h.2
    (fun k _ => isP k) good.1 good.2.1 good.2.2.1 good.2.2.2
  rw [ratio] at b
  by_contra! h
  have : (14 : ℝ) ≤ n := by exact_mod_cast (show 14 ≤ n by omega)
  linarith

end
end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.D3
