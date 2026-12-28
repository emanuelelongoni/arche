import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Force

open Filter Set Metric Topology Polynomial

noncomputable def disc := ball (0 : ℂ) 1

private lemma crowd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc)
    (h : ∀ᶠ n : ℕ in atTop, f (1 / (n:ℂ)) = 0) : EqOn f 0 disc := by
  have ht : Tendsto (fun n : ℕ => 1/(n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact one_div_ne_zero (by exact_mod_cast hn.ne')
  exact (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self one_pos) (ht.frequently h.frequently)

private lemma inf : disc.Infinite := infinite_of_mem_nhds (0:ℂ) (ball_mem_nhds _ one_pos)

theorem certificate :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
      (∀ n : ℕ, 2 ≤ n → f (1/(n:ℂ)) = 0) → EqOn f 0 disc) ∧
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧
      (∀ n : ℕ, 2 ≤ n → f (1-1/(n:ℂ)) = 0) ∧ ¬ EqOn f 0 disc) ∧
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
      (∀ x : ℝ, 0 < x → x < 1/10 → f x = 0) → EqOn f 0 disc) ∧
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
      f (1/2) = 0 → (∀ n : ℕ, 0 < n → iteratedDeriv n f (1/2) = 0) → EqOn f 0 disc) ∧
    (∃ s : Finset ℂ, (s : Set ℂ) ⊆ disc ∧ s.card = 1000) ∧
    (∀ s : Finset ℂ, ∃ p : ℂ[X], DifferentiableOn ℂ (fun z => p.eval z) disc ∧
      (∀ z : ℂ, p.eval z = 0 ↔ z ∈ s) ∧ ¬ EqOn (fun z => p.eval z) 0 disc) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, inf.exists_subset_card_eq 1000, ?_⟩
  · intro f hf h
    exact crowd hf ((eventually_ge_atTop 2).mono h)
  · refine ⟨fun z => Complex.sin (Real.pi / (1-z)), ?_, ?_, ?_⟩
    · intro z hz
      have h : 1-z ≠ 0 := by
        intro e
        rw [← sub_eq_zero.mp e] at hz
        simp [disc] at hz
      exact ((differentiableWithinAt_const (Real.pi:ℂ)).div
        ((differentiableWithinAt_const 1).sub differentiableWithinAt_id) h).csin
    · intro n hn
      have h : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      change Complex.sin (Real.pi / (1 - (1-1/(n:ℂ)))) = 0
      rw [show (Real.pi:ℂ) / (1 - (1-1/(n:ℂ))) = n * Real.pi by field_simp; ring,
        Complex.sin_nat_mul_pi]
    · intro h
      have e : Complex.sin (Real.pi / (1-(1/3:ℂ))) = 0 :=
        h (show (1/3:ℂ) ∈ disc by norm_num [disc, norm_div])
      rw [show (Real.pi:ℂ)/(1-(1/3:ℂ)) = Real.pi/2 + (Real.pi:ℂ) by ring,
        Complex.sin_add_pi, Complex.sin_pi_div_two] at e
      norm_num at e
  · intro f hf h
    apply crowd hf
    filter_upwards [eventually_gt_atTop 10] with n hn
    have e : (10:ℝ) < n := by exact_mod_cast hn
    simpa using h (1/n) (by positivity) (one_div_lt_one_div_of_lt (by norm_num) e)
  · intro f hf h0 h
    have all (n : ℕ) : iteratedDeriv n f (1/2) = 0 := by
      cases n with
      | zero => simpa using h0
      | succ n => exact h _ (Nat.succ_pos n)
    have sub : ball (1/2:ℂ) (1/2) ⊆ disc := ball_subset_ball' (by norm_num [norm_div])
    apply (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected (sub (mem_ball_self (by norm_num)))
    filter_upwards [ball_mem_nhds (1/2:ℂ) (by norm_num : (0:ℝ) < 1/2)] with z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono sub)]
    simp only [all, mul_zero, zero_mul, tsum_zero, Pi.zero_apply]
  · intro s
    let p : ℂ[X] := ∏ a ∈ s, (X - C a)
    have roots (z : ℂ) : p.eval z = 0 ↔ z ∈ s := by
      simp [p, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    refine ⟨p, p.differentiable.differentiableOn, roots, ?_⟩
    obtain ⟨z,hz,hne⟩ := inf.exists_notMem_finite s.finite_toSet
    exact fun h => hne ((roots z).mp (h hz))

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Force
