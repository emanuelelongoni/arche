import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Tauberian.Gaps
noncomputable section

def partialSum (a : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range (n+1), a k

lemma plateau (a : ℕ → ℂ) (p : ℕ → ℕ) (hp : StrictMono p)
    (hz : ∀ k, k ∉ Set.range p → a k = 0)
    {j n : ℕ} (hl : p j ≤ n) (hr : n < p (j+1)) :
    partialSum a n = partialSum a (p j) := by
  apply sub_eq_zero.mp
  unfold partialSum
  rw [← sum_Ico_eq_sub a (Nat.succ_le_succ hl)]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hk
  apply hz
  rintro ⟨i,rfl⟩
  rcases le_or_gt i j with h|h
  · have := hp.monotone h
    omega
  · have := hp.monotone (show j+1 ≤ i from h)
    omega

/-- ana.tauberian.gaps.proof. Cesàro convergence on lacunary support. -/
theorem gaps (a : ℕ → ℂ) (s : ℂ) (p : ℕ → ℕ) (hp : StrictMono p)
    (hz : ∀ k, k ∉ Set.range p → a k = 0)
    (q : ℝ) (hq : 1 < q) (hg : ∀ j, q * p j ≤ (p (j+1) : ℝ))
    (hc : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ range n, partialSum a k)
      atTop (𝓝 s)) :
    Tendsto (partialSum a) atTop (𝓝 s) := by
  let T (n : ℕ) := ∑ k ∈ range n, partialSum a k
  let e (n : ℕ) := (n : ℂ)⁻¹ * T n - s
  have he : Tendsto e atTop (𝓝 0) := by simpa using hc.sub_const s
  have ht (n : ℕ) : T n = n * e n + n * s := by
    by_cases h : n = 0
    · simp [h,T]
    · unfold e
      field_simp
      ring
  have identityGap (j : ℕ) :
      ((p (j+1) : ℂ) - p j) * (partialSum a (p j) - s) =
      p (j+1) * e (p (j+1)) - p j * e (p j) := by
    have h := hp (Nat.lt_succ_self j)
    have hsum : T (p (j+1)) - T (p j) =
        ((p (j+1) : ℂ) - p j) * partialSum a (p j) := by
      unfold T
      rw [← sum_Ico_eq_sub _ h.le, sum_congr rfl (fun k hk =>
        plateau a p hp hz (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)]
      simp [sum_const, nsmul_eq_mul, Nat.cast_sub h.le]
    rw [ht,ht] at hsum
    linear_combination -hsum
  have bound (j : ℕ) : ‖partialSum a (p j) - s‖ ≤
      q/(q-1) * (‖e (p (j+1))‖ + ‖e (p j)‖) := by
    have h : (p j : ℝ) < p (j+1) := by exact_mod_cast hp (Nat.lt_succ_self j)
    have hu := norm_sub_le ((p (j+1) : ℂ) * e (p (j+1))) (p j * e (p j))
    rw [← identityGap] at hu
    simp only [norm_mul, Nat.abs_cast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h)] at hu
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    refine hu.trans ?_
    rw [← mul_assoc]
    apply le_trans (b := (p (j+1) : ℝ) * (‖e (p (j+1))‖ + ‖e (p j)‖))
    · rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < q-1)]
    nlinarith [hg j]
  have hlim : Tendsto (fun j => partialSum a (p j)) atTop (𝓝 s) := by
    have u := (he.comp hp.tendsto_atTop).norm
    have v := (u.comp (tendsto_add_atTop_nat 1)).add u
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) bound (by
      simpa [Function.comp_def] using v.const_mul (q/(q-1)))
  let J (n : ℕ) := Nat.findGreatest (fun j => p j ≤ n) n
  have hj : Tendsto J atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (p b)] with n hn
    exact Nat.le_findGreatest (P := fun i => p i ≤ n) ((hp.id_le b).trans hn) hn
  apply (hlim.comp hj).congr'
  filter_upwards [eventually_ge_atTop (p 0)] with n hn
  symm
  apply plateau a p hp hz (Nat.findGreatest_spec (P := fun i => p i ≤ n) (Nat.zero_le n) hn)
  by_contra! h
  have : J n + 1 ≤ J n := Nat.le_findGreatest (P := fun i => p i ≤ n) ((hp.id_le _).trans h) h
  omega


end
end Arche.Lessons.Tauberian.Gaps
