import Arche.Lessons.Astra.AnaGridComputation5.Factors
namespace Arche.Lessons.Astra.AnaGridComputation5.Stability
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- Uniform bounds on all powers of every integer mode. By ana.grid.waves-test
(a), taking the supremum gives exactly the L² operator norm. -/
def Stable (T : ℝ) (g : ℝ → ℤ → ℂ) :=
  ∃ K δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc 0 δ, ∀ n : ℕ, n*k ≤ T →
    ∀ j : ℤ, ‖g k j‖^n ≤ K

def fixed (r : ℝ) (f : ℝ → ℝ → ℂ) (k : ℝ) (j : ℤ) := f r (j*(k/r))

lemma contractive (T r : ℝ) (f : ℝ → ℝ → ℂ) (h : ∀ θ, ‖f r θ‖ ≤ 1) :
    Stable T (fixed r f) :=
  ⟨1,1,one_pos,fun _ _ _ _ _ => pow_le_one₀ (norm_nonneg _) (h _)⟩

def mode (h : ℝ) : ℤ := round ((π/2)/h)

lemma nearest (h : ℝ) (hh : 0 < h) : |(mode h : ℝ)*h-π/2| ≤ h/2 := by
  have e := mul_le_mul_of_nonneg_right (abs_sub_round ((π/2)/h)) hh.le
  rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, sub_mul, div_mul_cancel₀ _ hh.ne',
      abs_sub_comm] at e
  exact e.trans (by linarith)

lemma unstable (T r : ℝ) (ht : 0 < T) (hr : 0 < r) (f : ℝ → ℝ → ℂ)
    (sq : ∀ θ, ‖f r θ‖^2 = 1 + r^2*sin θ^2) :
    ¬ Stable T (fixed r f) := by
  rintro ⟨K,δ,hδ,bound⟩
  have factor : 1 < √(1+r^2) := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+r^2), sqrt_nonneg (1+r^2)]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K factor
  have lim : Tendsto (fun k : ℝ => k/r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const r
  have angle : Tendsto (fun k : ℝ => (mode (k/r) : ℝ)*(k/r)) (𝓝[>] 0) (𝓝 (π/2)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [self_mem_nhdsWithin,lim.eventually (gt_mem_nhds (by linarith : (0:ℝ) < 2*ε))]
      with k hk sm
    have kp : 0 < k := hk
    rw [Real.dist_eq]
    exact (nearest _ (div_pos kp hr)).trans_lt (by change k/r < 2*ε at sm; linarith)
  have high : Tendsto (fun k => ‖fixed r f k (mode (k/r))‖^n)
      (𝓝[>] 0) (𝓝 (√(1+r^2)^n)) := by
    have e := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((((Real.continuous_sin.tendsto _).comp angle).pow 2).const_mul (r^2))).sqrt.pow n
    simp only [Function.comp_def, sin_pi_div_two, one_pow, mul_one] at e
    refine e.congr' (Eventually.of_forall fun k => ?_)
    unfold fixed
    rw [← sq, sqrt_sq (norm_nonneg _)]
  have small : Tendsto (fun k => (n:ℝ)*k) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (n:ℝ)
  obtain ⟨k,hk,hsmall,hbig⟩ := ((show ∀ᶠ k in 𝓝[>] 0, k ∈ Ioc 0 δ from Ioc_mem_nhdsGT hδ).and
    ((small.eventually (gt_mem_nhds ht)).and (high.eventually (lt_mem_nhds hn)))).exists
  exact (not_lt_of_ge (bound k hk n (le_of_lt hsmall) _)) hbig

open Factors

lemma short (κ h θ : ℝ) (hk : 0 < κ) :
    ‖B (κ*h) θ‖ ≤ √(1+(κ*h)^2) ∧
    √(1+(κ*h)^2) ≤ 1+κ/2*(κ*h^2) := by
  constructor
  · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [sqB]
    nlinarith [mul_nonneg (sq_nonneg (κ*h)) (sq_nonneg (cos θ)),
      congrArg (fun a => (κ*h)^2*a) (sin_sq_add_cos_sq θ)]
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (κ/2*(κ*h^2))]⟩

theorem certificate (r T : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < T) :
    (∀ θ, Claims r θ) ∧ Stable T (fixed r A) ∧ ¬ Stable T (fixed r B) ∧
    Stable T (fixed r C) ∧ Stable T (fixed r D) ∧
    (∀ κ : ℝ, 0 < κ → ∀ h : ℝ → ℝ, (∀ k > 0, k = κ*(h k)^2) →
      Stable T (fun k j => B (κ*h k) (j*h k))) := by
  refine ⟨fun θ => factors r θ hr hr1, contractive T r A (fun θ => leA r θ hr hr1),
    unstable T r ht hr B (sqB r), contractive T r C (fun θ => leC r θ hr hr1),
    contractive T r D (fun θ => leD r θ hr hr1), ?_⟩
  intro κ hk h he
  refine ⟨exp (κ/2*T), T, ht, ?_⟩
  intro k kp n hn j
  obtain ⟨a,b⟩ := short κ (h k) (j*h k) hk
  rw [← he k kp.1, add_comm 1 (κ/2*k)] at b
  apply (pow_le_pow_left₀ (norm_nonneg _) (a.trans (b.trans (add_one_le_exp _))) n).trans
  rw [← exp_natCast_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ κ/2)]

end
end Arche.Lessons.Astra.AnaGridComputation5.Stability
