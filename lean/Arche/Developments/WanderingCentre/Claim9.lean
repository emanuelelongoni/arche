import Mathlib.Analysis.Calculus.ContDiff.Basic
import Arche.Developments.WanderingCentre.Basic
import Arche.Lessons.Derivatives.Taylor

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.ana.deriv.taylor.wandering-centre`, stated in the problem
"Peak, valley or neither?". The proof is that of the page.
-/

namespace Arche.Developments.WanderingCentre.Claim9

open Filter Topology Set Nat
open scoped ContDiff

/-- `iteratedDeriv k f` is read off from Mathlib's `k`-linear derivative. -/
lemma apply_ones (f : ℝ → ℝ) (k : ℕ) : iteratedDeriv k f =
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ fun _ => 1) ∘
      iteratedFDeriv ℝ k f := rfl

/-- The formula of the hint: near 0, `f(x) - f(0)` is `x^m` times a number with the sign of
`f^(m)(0)`. It needs `f^(m)` only near 0. -/
lemma near {f : ℝ → ℝ} {m : ℕ} (hf : ContDiffAt ℝ m f 0) (hm : 1 ≤ m)
    (first : ∀ k, 1 ≤ k → k < m → iteratedDeriv k f 0 = 0) (ne : iteratedDeriv m f 0 ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 →
      ∃ q > 0, f x - f 0 = q * iteratedDeriv m f 0 * x ^ m := by
  -- near 0 the derivative of the order `m` has the same sign as at 0, because it is continuous
  have cont : ContinuousAt (iteratedDeriv m f) 0 := by
    rw [apply_ones]
    exact (ContinuousLinearMap.continuous _).continuousAt.comp
      (hf.continuousAt_iteratedFDeriv le_rfl)
  have sign : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < iteratedDeriv m f t / iteratedDeriv m f 0 := by
    have c := cont.div_const (iteratedDeriv m f 0)
    refine c.eventually_const_lt ?_
    simp only [div_self ne]
    exact one_pos
  have smooth := hf.eventually (by simp)
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.mp (sign.and smooth)
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun x hx x0 => ?_⟩
  rw [Real.dist_0_eq_abs] at hx
  have between {t : ℝ} (ht : t ∈ uIcc 0 x) : dist t 0 < ε := by
    have := abs_sub_left_of_mem_uIcc ht
    rw [sub_zero, sub_zero] at this
    rw [Real.dist_0_eq_abs]
    exact this.trans_lt hx
  -- Taylor's theorem with `m - 1` steps
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨ξ, hξ, e⟩ := Arche.Lessons.Derivatives.Taylor.remainder (fun k => iteratedDeriv k f) n
    x0.symm fun t ht k hk => by
      have d := (ball (between ht)).2.differentiableAt_iteratedFDeriv (m := k)
        (by exact_mod_cast Nat.lt_succ_of_le hk)
      simp only [iteratedDeriv_succ]
      refine DifferentiableAt.hasDerivAt ?_
      rw [apply_ones]
      exact (ContinuousLinearMap.differentiableAt _).comp t d
  -- the Taylor polynomial is only the number `f(0)`
  have poly : Arche.Lessons.Derivatives.Taylor.poly (fun k => iteratedDeriv k f) n x 0 = f 0 := by
    rw [Arche.Lessons.Derivatives.Taylor.poly, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro k hk
      rw [first (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)]
      simp
  rw [poly, sub_zero, iteratedDeriv_zero] at e
  refine ⟨iteratedDeriv (n + 1) f ξ / iteratedDeriv (n + 1) f 0 / (n + 1)!,
    div_pos (ball (between (Ioo_subset_Icc_self hξ))).1 (by positivity), ?_⟩
  rw [e]
  field_simp
  ring

/-- The claim `m9`. It is enough that the derivatives up to the order `m` exist and are continuous
near 0; so it holds for every `f` with continuous derivatives of all orders. The condition
`f'(0) = 0` is contained in `first`, because `m ≥ 2`. -/
theorem certificate (f : ℝ → ℝ) (m : ℕ) (hf : ContDiffAt ℝ m f 0) (hm : 2 ≤ m)
    (first : ∀ k, 1 ≤ k → k < m → iteratedDeriv k f 0 = 0) (ne : iteratedDeriv m f 0 ≠ 0) :
    -- a valley
    (Even m → 0 < iteratedDeriv m f 0 → ∀ᶠ x in 𝓝[≠] (0 : ℝ), f 0 < f x) ∧
    -- a peak
    (Even m → iteratedDeriv m f 0 < 0 → ∀ᶠ x in 𝓝[≠] (0 : ℝ), f x < f 0) ∧
    -- neither: both signs occur in every neighbourhood of 0
    (Odd m → ∀ U ∈ 𝓝 (0 : ℝ), (∃ x ∈ U, f x < f 0) ∧ ∃ x ∈ U, f 0 < f x) := by
  have key := near hf (by omega) first ne
  refine ⟨fun even pos => ?_, fun even neg => ?_, fun odd U hU => ?_⟩
  · filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h x0
    obtain ⟨q, hq, e⟩ := h x0
    have := mul_pos (mul_pos hq pos) (even.pow_pos x0)
    linarith
  · filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h x0
    obtain ⟨q, hq, e⟩ := h x0
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq neg) (even.pow_pos x0)
    linarith
  · obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.mp (key.and hU)
    -- a point on the right and its mirror image on the left
    have r := ball (y := ε / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos] <;> linarith)
    have l := ball (y := -(ε / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos] <;> linarith)
    obtain ⟨q, hq, e⟩ := r.1 (by linarith)
    obtain ⟨p, hp, d⟩ := l.1 (by linarith)
    have w : 0 < (ε / 2) ^ m := by positivity
    rw [odd.neg_pow] at d
    rcases ne.lt_or_gt with neg | pos
    · have a := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq neg) w
      have b := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp neg) w
      exact ⟨⟨_, r.2, by linarith⟩, ⟨_, l.2, by linarith⟩⟩
    · have a := mul_pos (mul_pos hq pos) w
      have b := mul_pos (mul_pos hp pos) w
      exact ⟨⟨_, l.2, by linarith⟩, ⟨_, r.2, by linarith⟩⟩

end Arche.Developments.WanderingCentre.Claim9
