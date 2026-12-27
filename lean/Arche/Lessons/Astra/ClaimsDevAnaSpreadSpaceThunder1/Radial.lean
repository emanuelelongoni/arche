import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Radial
open Set Filter Topology
noncomputable section

def twice (f : ℝ → ℝ) (r : ℝ) :=
  DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r

lemma radial (f : ℝ → ℝ) (h : ∀ r > 0, twice f r) (r : ℝ) (hr : 0 < r) :
    deriv (fun s => s^2 * deriv f s) r = r * deriv (deriv fun s => s * f s) r := by
  have e : deriv (fun s => s * f s) =ᶠ[𝓝 r] (fun s => f s + s * deriv f s) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    simpa using! ((hasDerivAt_id' s).mul (h s hs).1.hasDerivAt).deriv
  have h1 := (h r hr).1.hasDerivAt
  have h2 := (h r hr).2.hasDerivAt
  erw [e.deriv_eq, (((hasDerivAt_id' r).pow 2).mul h2).deriv,
    (h1.add ((hasDerivAt_id' r).mul h2)).deriv]
  norm_num
  ring

def w (m : ℝ → ℝ → ℝ) (r t : ℝ) := r * m r t

theorem reduction :
    (∀ f : ℝ → ℝ, (∀ r > 0, twice f r) → ∀ r > 0,
      deriv (fun s => s^2 * deriv f s) r = r * deriv (deriv fun s => s * f s) r) ∧
    ∀ (m : ℝ → ℝ → ℝ) (c : ℝ), 0 < c →
      (∀ r > 0, ∀ t, twice (fun s => m s t) r ∧ twice (m r) t) →
      (∀ r > 0, ∀ t, deriv (fun s => s^2 * deriv (fun a => m a t) s) r =
        r^2/c^2 * deriv (deriv (m r)) t) →
      ∀ r > 0, ∀ t, deriv (deriv (w m r)) t = c^2 * deriv (deriv fun s => w m s t) r := by
  refine ⟨radial,?_⟩
  intro m c hc hm he r hr t
  have e : deriv (w m r) = fun z => r * deriv (m r) z :=
    funext fun z => ((hm r hr z).2.1.hasDerivAt.const_mul r).deriv
  rw [e, ((hm r hr t).2.2.hasDerivAt.const_mul r).deriv]
  have q := (radial (fun s => m s t) (fun s hs => (hm s hs t).1) r hr).symm.trans (he r hr t)
  unfold w
  field_simp at q
  linarith

def response (h : ℝ → ℝ) (c t r : ℝ) := 1/(2*c) * ∫ s in r-c*t..r+c*t, s*h s

set_option maxHeartbeats 1200000 in
theorem wall (h : ℝ → ℝ) (hh : Continuous h) (he : Function.Even h) (c t : ℝ)
    (hc : 0 < c) (_ht : 0 < t) :
    response h c t 0 = 0 ∧ HasDerivAt (response h c t) (t*h (c*t)) 0 := by
  let g := fun s : ℝ => s*h s
  have hg : Continuous g := continuous_id.mul hh
  have neg (s : ℝ) : g (-s) = -g s := by simp [g, he s]
  constructor
  · have e := intervalIntegral.integral_comp_neg (a := -(c*t)) (b := c*t) g
    simp only [neg,neg_neg,intervalIntegral.integral_neg] at e
    unfold response
    rw [zero_sub,zero_add]
    have v : (∫ s in -(c*t)..c*t, g s) = 0 := by linarith
    rw [show (∫ s in -(c*t)..c*t, s*h s) = 0 from v, mul_zero]
  let G := fun x : ℝ => ∫ s in (0:ℝ)..x, g s
  have d (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have e : response h c t = fun r => 1/(2*c) * (G (r+c*t) - G (r-c*t)) := by
    funext r
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    rfl
  rw [e]
  have u := (d (0+c*t)).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const (c*t))
  have v := (d (0-c*t)).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).sub_const (c*t))
  convert! ((u.sub v).const_mul (1/(2*c))) using 1
  simp only [zero_add,zero_sub,neg,mul_one]
  unfold g
  field_simp
  ring
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Radial

