import Arche.Lessons.FourierPointwise.Gibbs

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Limits
open FourierPointwise Shared _root_.MeasureTheory Set Filter Topology Real
noncomputable section

def step (x : ℝ) : ℂ := if Int.fract x ≤ 1/4 then 6 else 2

lemma per : Per step := by
  refine ⟨fun x => by simp [step],?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let S := {x : ℝ | Int.fract x ≤ 1/4}
  have hm : MeasurableSet S := measurableSet_le measurable_fract measurable_const
  have h (c : ℂ) : Integrable (fun _ : ℝ => c) (volume.restrict (Ioc (0:ℝ) 1)) :=
    integrable_const c
  exact Integrable.piecewise hm.nullMeasurableSet (h 6).integrableOn (h 2).integrableOn

lemma inside {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1/4) : step x = 6 := by
  rw [step,Int.fract_eq_self.mpr ⟨hx,by linarith⟩,ite_eq_left hl]

lemma outside {x : ℝ} (hx : 1/4 < x) (hl : x < 1) : step x = 2 := by
  rw [step,Int.fract_eq_self.mpr ⟨by linarith,hl⟩,ite_eq_right hx.not_ge]

lemma locally (x : ℝ) (c : ℂ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/16 → step (x+t) + step (x-t) = 2*c) :
    Tendsto (fun N => S step N x) atTop (𝓝 c) := by
  apply Dini.limit per
  apply Dini.special per x c (C := 0) (α := 1) (δ := 1/16) (by norm_num) (by norm_num)
  intro t ht hs
  simp [phi,h t ht hs]

theorem limits_with_jumps :
    Tendsto (fun N => S step N 0) atTop (𝓝 4) ∧
    Tendsto (fun N => S step N (1/8)) atTop (𝓝 6) ∧
    Tendsto (fun N => S step N (1/4)) atTop (𝓝 4) := by
  refine ⟨locally _ _ ?_,locally _ _ ?_,locally _ _ ?_⟩ <;> intro t ht hs
  · rw [← per.periodic (0-t),inside (by linarith) (by linarith),outside (by linarith) (by linarith)]
    norm_num
  · rw [inside (by linarith) (by linarith),inside (by linarith) (by linarith)]
    norm_num
  · rw [outside (by linarith) (by linarith),inside (by linarith) (by linarith)]
    norm_num

def partialSum (N : ℕ) := ∑ k ∈ Finset.range N, (-1:ℝ)^k / (2*k+1)

lemma paired (N : ℕ) : Kernel.sines (2*N) (1/4) = partialSum N := by
  induction N with
  | zero => simp [Kernel.sines,partialSum]
  | succ N ih =>
    unfold Kernel.sines partialSum at *
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    push_cast
    rw [show 2*π*(2*N+1)*(1/4) = π/2+N*π by ring,
      show 2*π*(2*N+1+1)*(1/4) = ((N+1:ℕ):ℝ)*π by push_cast; ring,
      sin_add_nat_mul_pi,sin_pi_div_two,sin_nat_mul_pi]
    ring

theorem series_from_the_saw (c : ℝ) :
    Tendsto partialSum atTop (𝓝 (c*π)) ↔ c = 1/4 := by
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h := ((Gibbs.converge (1/4)).comp even).mul_const π
  have lim : Tendsto partialSum atTop (𝓝 (1/4*π)) := by
    simpa only [div_mul_cancel₀ _ pi_ne_zero,Function.comp_def,Gibbs.s,paired,pi_ne_zero,Gibbs.w_in (by norm_num : (0:ℝ)<1/4)
      (by norm_num),show (1:ℝ)/2-1/4=1/4 by norm_num] using h
  exact ⟨fun hn => mul_right_cancel₀ pi_ne_zero (tendsto_nhds_unique hn lim),fun e => e.symm ▸ lim⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Limits
