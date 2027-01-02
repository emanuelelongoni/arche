import Mathlib

namespace Arche.Lessons.Astra.ClaimsContraction1.Sine

open Real Filter
open scoped Topology

variable {x : ℕ → ℝ}

lemma settles (step : ∀ n, x (n+1) = sin (x n)) (h : 0 < sin (x 0)) :
    Tendsto x atTop (𝓝 0) ∧ ∀ n, 0 < x (n+1) := by
  have pos (n : ℕ) : 0 < x (n+1) := by
    induction n with
    | zero => rwa [step]
    | succ n ih =>
      rw [step (n+1)]
      apply sin_pos_of_pos_of_lt_pi ih
      rw [step]
      linarith [sin_le_one (x n), pi_gt_three]
  let y (n : ℕ) := x (n+1)
  have ant : Antitone y := antitone_nat_of_succ_le fun n =>
    (step (n+1)).le.trans (sin_lt (pos n)).le
  let L := ⨅ n, y n
  have lim : Tendsto y atTop (𝓝 L) :=
    tendsto_atTop_ciInf ant ⟨0, by rintro _ ⟨n,rfl⟩; exact (pos n).le⟩
  have g : 0 ≤ L := ge_of_tendsto lim (.of_forall fun n => (pos n).le)
  have e : L = sin L := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr lim)
    exact (continuous_sin.continuousAt.tendsto.comp lim).congr
      (fun n => (step (n+1)).symm)
  have z : L = 0 := by
    by_contra hn
    exact (sin_lt (lt_of_le_of_ne g (Ne.symm hn))).ne e.symm
  rw [z] at lim
  exact ⟨(tendsto_add_atTop_iff_nat 1).mp lim,pos⟩

lemma growth (lim : Tendsto x atTop (𝓝 0)) (pos : ∀ n, 0 < x (n+1)) :
    Tendsto (fun n => ((sin (x n))^2)⁻¹ - ((x n)^2)⁻¹) atTop (𝓝 (1/3)) := by
  have ep : ∀ᶠ n in atTop, 0 < x n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n => exact pos n
  have a : Tendsto (fun n => (x n - sin (x n)) / (x n)^3) atTop (𝓝 (1/6)) := by
    have low : Tendsto (fun n => 1/6 - (x n)^2 / 120) atTop (𝓝 (1/6)) := by
      simpa using (tendsto_const_nhds (x := (1/6 : ℝ))).sub ((lim.pow 2).div_const 120)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    · filter_upwards [ep] with n hn
      rw [le_div_iff₀ (pow_pos hn _)]
      linarith [sin_le_sub_cube_add_pow_five hn.le]
    · filter_upwards [ep] with n hn
      rw [div_le_iff₀ (pow_pos hn _)]
      linarith [sin_ge_sub_cube hn.le]
  have b : Tendsto (fun n => sinc (x n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp lim
  have c := (a.mul ((tendsto_const_nhds (x := (1:ℝ))).add b)).div (b.pow 2) (by norm_num)
  norm_num at c
  apply c.congr'
  filter_upwards [ep,lim.eventually (gt_mem_nhds pi_pos)] with n hn hp
  have hs := sin_pos_of_pos_of_lt_pi hn hp
  simp only [Pi.div_apply]
  rw [sinc_of_ne_zero hn.ne']
  field_simp
  ring

lemma average {u : ℕ → ℝ} (h : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 (1/3))) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * u n) atTop (𝓝 (1/3)) := by
  have d := h.cesaro
  simp only [Finset.sum_range_sub] at d
  have z := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (u 0)
  rw [zero_mul] at z
  have s := d.add z
  rw [add_zero] at s
  exact s.congr (by intro n; simp only [Pi.inv_apply]; ring)

lemma positive (step : ∀ n, x (n+1) = sin (x n)) (h : 0 < sin (x 0)) :
    Tendsto (fun n => x n * √(n:ℝ)) atTop (𝓝 (√3)) := by
  obtain ⟨lim,pos⟩ := settles step h
  have av : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ((x n)^2)⁻¹) atTop (𝓝 (1/3)) := by
    apply average
    simp only [step]
    exact growth lim pos
  have s := (av.inv₀ (by norm_num)).sqrt
  norm_num at s
  apply s.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < x n := by
    cases n with
    | zero => omega
    | succ n => exact pos n
  rw [Real.sqrt_sq hp.le]

theorem certificate (step : ∀ n, x (n+1) = sin (x n)) :
    (0 < sin (x 0) → Tendsto (fun n => x n * √(n:ℝ)) atTop (𝓝 (√3))) ∧
    (sin (x 0) < 0 → Tendsto (fun n => x n * √(n:ℝ)) atTop (𝓝 (-√3))) := by
  refine ⟨positive step, fun h => ?_⟩
  have a := positive (x := fun n => -x n) (fun n => by simp [step]) (by simpa using h)
  simpa using a.neg

end Arche.Lessons.Astra.ClaimsContraction1.Sine
