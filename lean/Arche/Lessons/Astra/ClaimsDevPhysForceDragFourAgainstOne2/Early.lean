import Mathlib
import Arche.Lessons.Mechanics.Tanh

namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne2.Early

open Arche.Lessons.Mechanics Filter Topology Real
noncomputable section

def v (g W t : ℝ) := W * tanh (g / W * t)
def s (g W t : ℝ) := W^2 / g * log (cosh (g / W * t))

variable {g W : ℝ}

lemma rate (hw : 0 < W) (t : ℝ) :
    HasDerivAt (v g W) (g * (1 - (v g W t / W)^2)) t := by
  have h := ((Tanh.hasDerivAt (g / W * t)).comp t
    ((hasDerivAt_id' t).const_mul (g/W))).const_mul W
  refine h.congr_deriv ?_
  unfold v
  field_simp

lemma velocity (hg : 0 < g) (hw : 0 < W) (t : ℝ) : HasDerivAt (s g W) (v g W t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (g/W)).cosh).log
    (cosh_pos _).ne').const_mul (W^2 / g)
  refine h.congr_deriv ?_
  rw [v, tanh_eq_sinh_div_cosh]
  field_simp

lemma faster {f h : ℝ → ℝ} (h0 : f 0 = 0)
    (df : ∀ t, HasDerivAt f (h t) t) (hp : ∀ t, 0 < t → 0 < h t)
    {t : ℝ} (ht : 0 < t) : 0 < f t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f h ht
    (continuous_iff_continuousAt.mpr fun y => (df y).continuousAt).continuousOn
    (fun y _ => df y)
  have := hp c hc.1
  rwa [he, h0, sub_zero, sub_zero, lt_div_iff₀ ht, zero_mul] at this

lemma bounds (hg : 0 < g) (hw : 0 < W) {t : ℝ} (ht : 0 < t) :
    v g W t < g*t ∧ s g W t < W*t ∧ s g W t < g*t^2/2 := by
  have hv (y : ℝ) (hy : 0 < y) : v g W y < g*y := by
    apply sub_pos.mp
    refine faster (f := fun x => g*x - v g W x)
      (h := fun x => g*1 - g * (1 - (v g W x / W)^2)) (by simp [v])
      (fun z => ((hasDerivAt_id' z).const_mul g).sub (rate hw z)) ?_ hy
    intro z hz
    have vp : 0 < v g W z := by
      rw [v, tanh_eq_sinh_div_cosh]
      exact mul_pos hw (div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _))
    nlinarith [mul_pos hg (sq_pos_of_pos (div_pos vp hw))]
  refine ⟨hv t ht, sub_pos.mp ?_, sub_pos.mp ?_⟩
  · refine faster (f := fun x => W*x - s g W x) (h := fun x => W*1 - v g W x)
      (by simp [s]) (fun z => ((hasDerivAt_id' z).const_mul W).sub (velocity hg hw z)) ?_ ht
    intro z _
    rw [v]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (tanh_lt_one _) hw)
  · refine faster (f := fun x => g*x^2/2 - s g W x) (h := fun x => g*x - v g W x)
      (by simp [s]) ?_ (fun z hz => sub_pos.mpr (hv z hz)) ht
    intro z
    refine HasDerivAt.sub ?_ (velocity hg hw z)
    refine (((((hasDerivAt_id' z).pow 2).const_mul g).div_const 2)).congr_deriv ?_
    norm_num
    ring

lemma lag (hg : 0 < g) (hw : 0 < W) :
    Tendsto (fun t => W*t - s g W t) atTop (𝓝 (W^2 / g * log 2)) := by
  have he (z : ℝ) : log (cosh z) = z + log (1 + exp (-(2*z))) - log 2 := by
    have eq : cosh z = exp z * (1 + exp (-(2*z))) / 2 := by
      rw [cosh_eq,mul_add,mul_one,← exp_add, show z + -(2*z) = -z by ring]
    rw [eq, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp]
  have h : Tendsto (fun t : ℝ => g/W*t) atTop atTop :=
    tendsto_id.const_mul_atTop (div_pos hg hw)
  have he' : Tendsto (fun t : ℝ => exp (-(2*(g/W*t)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hl := ((he'.const_add 1).log (by norm_num)).const_sub (log 2)
  have hh := hl.const_mul (W^2/g)
  rw [add_zero,log_one,sub_zero] at hh
  refine hh.congr' (.of_forall fun t => ?_)
  dsimp only
  rw [s, he]
  field_simp
  ring

/-- All five tests for the explicit fall from rest, with a positive time
attaining half speed and the limiting shortfall in distance. -/
theorem certificate (hg : 0 < g) (hw : 0 < W) :
    v g W 0 = 0 ∧ s g W 0 = 0 ∧
    (∀ t, HasDerivAt (v g W) (g * (1 - (v g W t / W)^2)) t ∧
      HasDerivAt (s g W) (v g W t) t) ∧
    Tendsto (deriv (v g W)) (𝓝[>] 0) (𝓝 g) ∧
    StrictMono (v g W) ∧ Tendsto (v g W) atTop (𝓝 W) ∧
    (∀ t, v g W t < W) ∧
    (∃ t > 0, v g W t = W / 2) ∧
    (∀ t, v g W t = W / 2 → deriv (v g W) t = 3*g/4 ∧ deriv (v g W) t ≠ g/2) ∧
    (∀ t > 0, v g W t < g*t ∧ s g W t < W*t ∧ s g W t < g*t^2/2) ∧
    Tendsto (fun t => W*t - s g W t) atTop (𝓝 (W^2 / g * log 2)) := by
  refine ⟨by simp [v], by simp [s], fun t => ⟨rate hw t, velocity hg hw t⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, fun _ ht => bounds hg hw ht, lag hg hw⟩
  · have hc : Continuous (v g W) :=
      continuous_iff_continuousAt.mpr fun y => (rate hw y).continuousAt
    have h : Continuous (fun t => g * (1 - (v g W t / W)^2)) := by fun_prop
    rw [show deriv (v g W) = _ from funext (fun t => (rate (g := g) hw t).deriv)]
    simpa [v] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · apply strictMono_of_deriv_pos
    intro t
    rw [(rate hw t).deriv,v,mul_div_cancel_left₀ _ hw.ne']
    exact mul_pos hg (sub_pos.mpr (tanh_sq_lt_one _))
  · have h : Tendsto (fun t : ℝ => g/W*t) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos hg hw)
    have hv := (Tanh.tendsto_atTop.comp h).const_mul W
    rw [mul_one] at hv
    exact hv
  · intro t
    exact mul_lt_of_lt_one_right hw (tanh_lt_one _)
  · have hp := artanh_pos (show (1/2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
    refine ⟨artanh (1/2) / (g/W), by positivity, ?_⟩
    rw [v, mul_div_cancel₀ _ (by positivity : g/W ≠ 0),
      tanh_artanh (by constructor <;> norm_num)]
    ring
  · intro t ht
    rw [(rate hw t).deriv,ht,show W/2/W = 1/2 by field_simp]
    constructor <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne2.Early
