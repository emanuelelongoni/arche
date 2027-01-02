import Mathlib

open Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Limits

def jump (n : ℕ) (x : ℝ) : ℝ := if x < 0 then 0 else 1 / n

/-- All positive indices have a jump, although the limit is continuous. -/
theorem jump_lost :
    Continuous (fun _ : ℝ => (0 : ℝ)) ∧
    TendstoUniformly jump (fun _ => 0) atTop ∧
    (∀ n : ℕ, 0 < n → (∀ x, |jump n x| ≤ 1 / (n : ℝ)) ∧ ¬ ContinuousAt (jump n) 0) ∧
    ¬ ∀ᶠ n in atTop, Continuous (jump n) := by
  have bound (n : ℕ) (x : ℝ) : |jump n x| ≤ 1 / (n : ℝ) := by
    unfold jump
    split
    · rw [abs_zero]; positivity
    · exact le_of_eq (abs_of_nonneg (by positivity))
  have bad (n : ℕ) (hn : 0 < n) : ¬ ContinuousAt (jump n) 0 := by
    intro c
    obtain ⟨d,hd,H⟩ := Metric.continuousAt_iff.mp c (1/(n:ℝ)) (by positivity)
    have h := H (x := -(d/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hd)]; linarith)
    simp [Real.dist_eq, jump, show -(d/2) < 0 by linarith] at h
  refine ⟨continuous_const, Metric.tendstoUniformly_iff.mpr ?_, fun n hn => ⟨bound n, bad n hn⟩, ?_⟩
  · intro ε he
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds he)] with n hn x
    simpa [Real.dist_eq] using (bound n x).trans_lt hn
  · intro h
    obtain ⟨n, c, hn⟩ := (h.and (eventually_gt_atTop 0)).exists
    exact bad n hn c.continuousAt

def ramp (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (n*x))
def step (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1

/-- The remaining two lines are valid once one uniformly good index is supplied. -/
lemma remaining_lines {f g : ℝ → ℝ} {a ε : ℝ} (he : 0 < ε) (cg : ContinuousAt g a)
    (close : ∀ x, |g x - f x| < ε/3) :
    ∃ δ > 0, ∀ x, |x-a| < δ → |g x - g a| < ε/3 ∧ |f x - f a| < ε := by
  obtain ⟨δ, hd, H⟩ := Metric.continuousAt_iff.mp cg (ε/3) (by positivity)
  refine ⟨δ,hd,fun x hx => ?_⟩
  have k := H (x := x) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at k
  exact ⟨k, abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (close x), abs_lt.mp (close a), abs_lt.mp k])⟩

/-- At ε = 1 there is no index that works everywhere. Each point separately
admits a whole tail of good indices, and the limit jumps at zero. -/
theorem order_of_choice :
    (∀ n, Continuous (ramp n)) ∧
    (∀ x, Tendsto (fun n => ramp n x) atTop (𝓝 (step x))) ∧
    (∀ x, ∀ ε : ℝ, 0 < ε → ∃ n, |ramp n x - step x| < ε/3) ∧
    (¬ ∃ n, ∀ x, |ramp n x - step x| < 1/3) ∧
    ¬ ContinuousAt step 0 := by
  have c (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop
  have e (x : ℝ) : ∀ᶠ n : ℕ in atTop, ramp n x = step x := by
    by_cases h : x ≤ 0
    · exact Eventually.of_forall fun n => by
        simp [ramp,step,h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h)]
    · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (lt_of_not_ge h)).eventually
        (eventually_ge_atTop (1:ℝ))] with n hn
      change 1 ≤ (n:ℝ)*x at hn
      simp only [ramp, step, ite_eq_right h, min_eq_left (hn.trans (le_max_right _ _))]
  have bad (δ : ℝ) (hd : 0 < δ) :
      ∃ x, |x-0| < δ ∧ ¬ |step x - step 0| < 1 := by
    refine ⟨δ/2, by rw [sub_zero, abs_of_pos (half_pos hd)]; linarith, ?_⟩
    simp [step, not_le.mpr (half_pos hd)]
  refine ⟨c, fun x => tendsto_const_nhds.congr' ((e x).mono fun n hn => hn.symm), ?_, ?_, ?_⟩
  · intro x ε he
    obtain ⟨n,hn⟩ := (e x).exists
    exact ⟨n, by rw [hn, sub_self, abs_zero]; positivity⟩
  · rintro ⟨n,hn⟩
    obtain ⟨δ,hd,H⟩ := remaining_lines (a := 0) one_pos (c n).continuousAt hn
    obtain ⟨x,hx,h⟩ := bad δ hd
    exact h (H x hx).2
  · intro hc
    obtain ⟨δ,hd,H⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    obtain ⟨x,hx,h⟩ := bad δ hd
    exact h (by simpa only [Real.dist_eq] using H (x := x) (by rwa [Real.dist_eq]))

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Limits
