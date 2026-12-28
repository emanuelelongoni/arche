import Arche.Lessons.ComplexAnalysis.Liouville


namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Growth

open Arche.Lessons.ComplexAnalysis.Liouville Metric

lemma power {t : ℝ} (ht : 0 ≤ t) : (t^2 : ℝ) ^ (5/2:ℝ) = t^5 := by
  rw [← Real.rpow_natCast_mul ht, show (↑(2:ℕ):ℝ)*(5/2) = ↑(5:ℕ) by norm_num,
    Real.rpow_natCast]

lemma truncation {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ ≤ 10 + ‖z‖ ^ (5/2:ℝ)) (k : ℕ) (hk : 3 ≤ k) : a f k = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨t, ht⟩ := exists_gt (max 1 (11 / ‖a f k‖))
  have ht1 := (max_lt_iff.mp ht).1.le
  have ht0 : 0 < t := by linarith
  have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := 10 + t^5) k (show 0 < t^2 by positivity) hf.diffContOnCl
    (fun z hz => by
      have ez : ‖z‖ = t^2 := by simpa [mem_sphere] using hz
      simpa only [ez,power ht0.le] using h z)
  have ck : ‖a f k‖ * (t^2)^k ≤ 10 + t^5 := by
    simp only [a, norm_div, Complex.norm_natCast]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (k.factorial : ℝ)]
    exact (le_div_iff₀ (by positivity)).mp est
  have b : ‖a f k‖ * t ≤ 11 := by
    apply le_of_mul_le_mul_right _ (show 0 < t^5 by positivity)
    calc
      _ = ‖a f k‖ * (t^2)^3 := by ring
      _ ≤ ‖a f k‖ * (t^2)^k := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_pow₀ ht1) hk) (norm_nonneg _)
      _ ≤ _ := ck.trans (by linarith [one_le_pow₀ ht1 (n := 5)])
  exact (not_lt_of_ge b) (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp (max_lt_iff.mp ht).2)

def fits (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ 10 + ‖z‖ ^ (5/2:ℝ)) ∧
    f 0 = 1 ∧ f 1 = 2 ∧ f (-1) = 4

theorem certificate :
    fits (fun z => 1 - z + 2*z^2) ∧
    ∀ f, fits f → (∀ z, f z = 1 - z + 2*z^2) ∧ f 2 = 7 := by
  constructor
  · refine ⟨by fun_prop, fun z => ?_, by norm_num, by norm_num, by norm_num⟩
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_one,norm_mul,Complex.norm_ofNat,norm_pow]
    let t := Real.sqrt ‖z‖
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have eq : ‖z‖ = t^2 := (Real.sq_sqrt (norm_nonneg _)).symm
    rw [eq, power ht]
    apply sub_nonneg.mp
    rw [show 10 + t^5 - (1 + t^2 + 2*(t^2)^2) =
      (t-7/4)^2 * (t^3 + 3*t^2/2 + 35*t/16 + 33/16) + 133*t/256 + 687/256 by ring]
    positivity
  · rintro f ⟨hf,h,h0,h1,hn⟩
    have e (z : ℂ) : f z = a f 0 + a f 1*z + a f 2*z^2 := by
      have eq := (expansion hf z).unique (hasSum_sum_of_ne_finset_zero
        (s := Finset.range 3) (fun k hk => by
          rw [truncation hf h k (by simp at hk; omega), zero_mul]))
      simpa [Finset.sum_range_succ] using eq
    rw [e] at h0 h1 hn
    have allz (z : ℂ) : f z = 1 - z + 2*z^2 := by
      rw [e]
      linear_combination (1-z^2)*h0 + ((z^2+z)/2)*h1 + ((z^2-z)/2)*hn
    exact ⟨allz,by rw [allz]; norm_num⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Growth
