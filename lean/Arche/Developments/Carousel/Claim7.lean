import Arche.Lessons.First.W5Operators.Volterra

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.operators.exponential.carousel`: the problem "Integrating
again and again".

`V` is the space of the continuous real functions on `[0,1]`, with the maximum of `|f|` as norm. The
map `T` is the one in the certificate of `x.ana.operators.volterra`. To write the integral, `f` is
extended to the line by its values at the two ends (`ext f`).
-/

namespace Arche.Developments.Carousel.Claim7

open Set
open scoped Nat
open Arche.Lessons.First.W5Operators.Volterra

/-- `‖Tⁿ‖ = 1/n!`, for `n = 0` too. -/
theorem norm_pow_all (n : ℕ) : ‖T ^ n‖ = 1 / (n ! : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact norm_pow hn

/-- The norm of a multiple of a bounded linear map. -/
theorem norm_multiple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (R : E →L[ℝ] E) :
    ‖c • R‖ = |c| * ‖R‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- For `g = 1` the solution is `e^(Lx)`. -/
theorem S_one (l : ℝ) (x : Icc (0 : ℝ) 1) : S T l 1 x = Real.exp (l * x) := by
  have h1 := (ContinuousMap.evalCLM ℝ x).hasSum (hasSum_S_apply (fun _ => norm_pow_le) l (1 : V))
  have h2 : HasSum (fun n : ℕ => (l * x) ^ n / n !) (Real.exp (l * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine h1.unique (h2.congr_fun fun n => ?_)
  change l ^ n * (T ^ n) 1 x = _
  rw [pow_one_apply, mul_pow, mul_div_assoc]

/-- The claim `m7`. -/
theorem certificate :
    -- the space is complete, and `T` takes `f` to its area function
    CompleteSpace V ∧
    (∀ (f : V) (x : Icc (0 : ℝ) 1), T f x = ∫ s in (0 : ℝ)..x, ext f s) ∧
    (∀ (f : V) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), ext f s = f ⟨s, hs⟩) ∧
    -- if `|f| ≤ 1` everywhere, then `|Tⁿf(x)| ≤ xⁿ/n!`, and `f = 1` reaches this
    (∀ f : V, (∀ x, |f x| ≤ 1) → ∀ (n : ℕ) (x : Icc (0 : ℝ) 1), |(T ^ n) f x| ≤ (x : ℝ) ^ n / n !) ∧
    (∀ (n : ℕ) (x : Icc (0 : ℝ) 1), (T ^ n) 1 x = (x : ℝ) ^ n / n !) ∧
    -- the norms
    (∀ n : ℕ, ‖T ^ n‖ = 1 / (n ! : ℝ)) ∧ ‖T‖ = 1 ∧ ‖T ^ 2‖ = 1 / 2 ∧ ‖T ^ 2‖ < ‖T‖ ^ 2 ∧
    ∀ l : ℝ,
      -- the lengths of the terms have the sum `e^|l|`
      HasSum (fun n : ℕ => ‖l ^ n • T ^ n‖) (Real.exp |l|) ∧
      -- the series converges to a two-sided inverse `S` of `1 - lT`
      ∃ S : V →L[ℝ] V, HasSum (fun n : ℕ => l ^ n • T ^ n) S ∧
        S * (1 - l • T) = 1 ∧ (1 - l • T) * S = 1 ∧
        -- the equation has exactly one solution, `f = Sg`
        (∀ g : V, (∃! f : V, ∀ x : Icc (0 : ℝ) 1, f x = g x + l * ∫ s in (0 : ℝ)..x, ext f s) ∧
          ∀ x : Icc (0 : ℝ) 1, S g x = g x + l * ∫ s in (0 : ℝ)..x, ext (S g) s) ∧
        -- for `g = 1` it is `e^(lx)`
        ∀ x : Icc (0 : ℝ) 1, S 1 x = Real.exp (l * x) := by
  have two : ‖T ^ 2‖ = 1 / 2 := by rw [norm_pow_all]; norm_num [Nat.factorial]
  have hT : ∀ n : ℕ, 1 ≤ n → ‖T ^ n‖ ≤ 1 / (n ! : ℝ) := fun _ => norm_pow_le
  refine ⟨inferInstance, T_apply, fun f s hs => ext_of_mem f hs, fun f hf n x => ?_, pow_one_apply,
    norm_pow_all, norm_T, two, by rw [two, norm_T]; norm_num, fun l => ⟨?_, S T l,
    (summable_series hT l).hasSum, ?_, ?_, fun g => ⟨⟨S T l g, (equation_iff_eq l _ g).2 rfl,
      fun f hf => (equation_iff_eq l f g).1 hf⟩, (equation_iff_eq l _ g).2 rfl⟩, S_one l⟩⟩
  · have hf1 : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 hf
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hf x
    · have h0 : 0 ≤ (x : ℝ) ^ n / n ! := div_nonneg (pow_nonneg x.2.1 n) (by positivity)
      exact (abs_pow_le f hn x).trans (mul_le_of_le_one_right h0 hf1)
  · have h : HasSum (fun n : ℕ => |l| ^ n / n !) (Real.exp |l|) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    refine h.congr_fun fun n => ?_
    rw [norm_multiple, norm_pow_all, abs_pow, mul_one_div]
  · rw [mul_sub, mul_one, S_mul hT, sub_sub_cancel]
  · rw [sub_mul, one_mul, mul_S hT, sub_sub_cancel]

end Arche.Developments.Carousel.Claim7
