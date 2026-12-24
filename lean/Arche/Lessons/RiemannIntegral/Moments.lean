import Mathlib

open Set Polynomial intervalIntegral
namespace Arche.Lessons.RiemannIntegral.Moments

variable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
  (hm : ∀ n : ℕ, (∫ x in (0:ℝ)..1, x^n * f x) = 0)

include hf hm in
private lemma orthogonal (p : ℝ[X]) :
    (∫ x in (0:ℝ)..1, f x * p.eval x) = 0 := by
  have hi (q : ℝ[X]) : IntervalIntegrable (fun x => f x * q.eval x)
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hf.mul q.continuous.continuousOn)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, mul_add]
    rw [integral_add (hi p) (hi q), hp, hq, zero_add]
  | monomial n a =>
    simp only [eval_monomial]
    simp_rw [show ∀ x, f x * (a * x^n) = a * (x^n * f x) from fun x => by ring]
    rw [integral_const_mul, hm, mul_zero]

include hf hm in
private lemma squareZero : (∫ x in (0:ℝ)..1, f x ^ 2) = 0 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  simp only [Real.norm_eq_abs] at hM
  have hM0 := (abs_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  have bound (ε : ℝ) (he : 0 < ε) :
      (∫ x in (0:ℝ)..1, f x ^ 2) ≤ M * ε := by
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf ε he
    have hc := p.continuous.continuousOn (s := Icc (0:ℝ) 1)
    calc
      _ = ∫ x in (0:ℝ)..1, f x * (f x - p.eval x) := by
        simp_rw [mul_sub, ← sq]
        rw [integral_sub (f := fun x => f x ^ 2) (g := fun x => f x * p.eval x) (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hf.pow 2))
          (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hf.mul hc)),
          orthogonal hf hm, sub_zero]
      _ ≤ ∫ _ in (0:ℝ)..1, M * ε := by
        apply integral_mono_on zero_le_one
          (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hf.mul (hf.sub hc)))
          intervalIntegrable_const
        intro x hx
        refine (le_abs_self _).trans ?_
        change |f x * (f x - p.eval x)| ≤ M * ε
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hM x hx) (hp x hx).le (abs_nonneg _) hM0
      _ = _ := by simp
  refine le_antisymm ?_ (integral_nonneg zero_le_one fun x _ => sq_nonneg _)
  by_contra! h
  let I := ∫ x in (0:ℝ)..1, f x ^ 2
  have hi : 0 < I := h
  have hb : I ≤ M * (I / (M+1)) := bound _ (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hb
  nlinarith

/-- ana.integral.moments.proof. A nonzero value forces positive square integral. -/
theorem vanishes (hf' : ContinuousOn f (Icc 0 1))
    (hm' : ∀ n : ℕ, (∫ x in (0:ℝ)..1, x^n * f x) = 0) :
    ∀ c ∈ Icc (0:ℝ) 1, f c = 0 := by
  intro c hc
  by_contra hn
  have h0 := squareZero hf' hm'
  have hs : ContinuousOn (fun x => f x ^ 2) (Icc 0 1) := hf'.pow 2
  have hp : 0 < f c ^ 2 / 2 := by positivity
  obtain ⟨d,hd,h⟩ := Metric.continuousWithinAt_iff.mp (hs c hc) _ hp
  let a := max 0 (c - d/2)
  let b := min 1 (c + d/2)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    have := hc.1
    have := hc.2
    exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have lower : (∫ _ in a..b, f c ^ 2 / 2) ≤ ∫ x in a..b, f x ^ 2 := by
    apply integral_mono_on hab.le intervalIntegrable_const
      (ContinuousOn.intervalIntegrable_of_Icc hab.le (hs.mono sub))
    intro x hx
    have hl := (le_max_right _ _).trans hx.1
    have hu := hx.2.trans (min_le_right _ _)
    have hh := h (sub hx) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hh
    linarith
  have upper := integral_mono_interval ha hab.le hb
    (Filter.Eventually.of_forall (fun x => sq_nonneg (f x)))
    (ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one hs)
  rw [integral_const, smul_eq_mul] at lower
  exact (mul_pos (sub_pos.mpr hab) hp).not_ge ((lower.trans upper).trans_eq h0)

end Arche.Lessons.RiemannIntegral.Moments
