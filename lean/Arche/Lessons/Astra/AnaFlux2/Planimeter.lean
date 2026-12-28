import Arche.Lessons.Astra.AnaFlux2.Green
import Arche.Lessons.Astra.AnaFlux2.Rod
import Arche.Lessons.Astra.AnaFlux2.Potential

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.Astra.AnaFlux2.Planimeter
open Arche.Lessons.PlaneFlows.Shared Green Rod
noncomputable section

variable {a b c s : ℝ} {p q : ℂ} {S D : Set ℂ} {A : Line} {W : ℝ}

def reach (a b : ℝ) (z : ℂ) := |a-b| < ‖z‖ ∧ ‖z‖ < a+b
def wheel (a b c s : ℝ) (z : ℂ) := elbow a b s z + (c:ℂ) * rod a b s z
def rate (a b c s : ℝ) (z v : ℂ) : ℝ :=
  let e := rod a b s z
  let w := fderiv ℝ (wheel a b c s) z v
  (-e.im)*w.re + e.re*w.im

/-- Record both the pin's line integral and the travel of the wheel.
The admissible annulus and the fixed side are imposed in the theorem. -/
inductive Run (a b c s : ℝ) : ℂ → ℂ → Set ℂ → Line → ℝ → Prop
| arc {x v : ℝ → ℂ} {l r : ℝ} (h : Arc x v l r) (cx : Continuous x) (cv : Continuous v) :
    Run a b c s (x l) (x r) (x '' Icc l r) (fun f => ∫ t in l..r, f (x t) * v t)
      (∫ t in l..r, rate a b c s (x t) (v t))
| join {p q r S T A B W V} : Run a b c s p q S A W → Run a b c s q r T B V →
    Run a b c s p r (S ∪ T) (fun f => A f + B f) (W + V)

lemma Run.walk (h : Run a b c s p q S A W) : Walk p q S A := by
  induction h with
  | arc h cx cv => exact .arc h cx cv
  | join _ _ l m => exact .join l m

def k (a b c : ℝ) := a^2/2 + (b^2/2-b*c)

lemma angular (z v : ℂ) : ‖z‖ ^ 2 * (v / z).im = z.re*v.im - z.im*v.re := by
  by_cases h : z = 0
  · simp [h]
  rw [← normSq_eq_norm_sq, div_im]
  have hn : normSq z ≠ 0 := by rw [normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  field_simp

lemma velocities {z : ℂ} (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (hz : reach a b z) (v : ℂ) :
    let j := fderiv ℝ (elbow a b s) z v
    let u := fderiv ℝ (rod a b s) z v
    v = j + (b:ℂ)*u ∧ fderiv ℝ (wheel a b c s) z v = j + (c:ℂ)*u := by
  have hj := ((elbow_smooth ha hb hs hz.1 hz.2).differentiableAt one_ne_zero).hasFDerivAt
  have he := ((rod_smooth ha hb hs hz.1 hz.2).differentiableAt one_ne_zero).hasFDerivAt
  have e : id =ᶠ[𝓝 z] fun x => elbow a b s x + (b:ℂ)*rod a b s x := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz.1),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hz.2)] with x hl hu
    exact pin_eq ha hb hs hl hu
  constructor
  · have h := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id] at h
    exact DFunLike.congr_fun (h.trans (hj.add (he.const_mul (b:ℂ))).fderiv) v
  · exact DFunLike.congr_fun (hj.add (he.const_mul (c:ℂ))).fderiv v


lemma balance {z J e v j u : ℂ} (hp : z = J + (b:ℂ)*e) (hv : v = j + (b:ℂ)*u)
    (hj : ‖J‖ = a) (he : ‖e‖ = 1) (c : ℝ) :
    a^2/2 * (j/J - v/z).im + (b^2/2-b*c) * (u/e - v/z).im -
      b/2 * (Potential.det u J + Potential.det e j) =
    (areaForm z * v).re - b * ((-e.im)*(j+(c:ℂ)*u).re + e.re*(j+(c:ℂ)*u).im) -
      k a b c * (v/z).im := by
  have h₁ := angular J j
  have h₂ := angular e u
  rw [hj] at h₁
  rw [he, one_pow, one_mul] at h₂
  rw [sub_im,sub_im,h₂]
  subst z v
  simp only [Potential.det,areaForm,form,k,mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,sub_re,sub_im,
    I_re,I_im]
  linear_combination h₁ / 2

lemma regular {x v : ℝ → ℂ} {l r : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (h : Arc x v l r) (hr : ∀ t ∈ Icc l r, reach a b (x t)) :
    ContinuousOn (fun t => rate a b c s (x t) (v t)) (Icc l r) := by
  have cw (t) (ht : t ∈ Icc l r) : ContDiffAt ℝ 1 (wheel a b c s) (x t) :=
    (elbow_smooth ha hb hs (hr t ht).1 (hr t ht).2).add
      (contDiffAt_const.mul (rod_smooth ha hb hs (hr t ht).1 (hr t ht).2))
  have cf : ContinuousOn (fun t => fderiv ℝ (wheel a b c s) (x t)) (Icc l r) :=
    fun t ht => ((cw t ht).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
      (h.continuousOn t ht)
  have cr : ContinuousOn (fun t => rod a b s (x t)) (Icc l r) :=
    fun t ht => (rod_smooth ha hb hs (hr t ht).1 (hr t ht).2).continuousAt.comp_continuousWithinAt
      (h.continuousOn t ht)
  have cw' := cf.clm_apply h.cont
  exact (cr.im.neg.mul cw'.re).add (cr.re.mul cw'.im)


def correction (a b c s : ℝ) (z : ℂ) :=
  Potential.H a b c z (elbow a b s z) (rod a b s z)

set_option maxHeartbeats 800000 in
lemma add_up (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (h : Run a b c s p q S A W) (hr : ∀ z ∈ S, reach a b z) :
    (A areaForm).re - b * W - k a b c * (pole A 0).im =
      correction a b c s q - correction a b c s p := by
  induction h with
  | @join p q r S T A B W V _ _ l m =>
    rw [show pole (fun f => A f + B f) 0 = pole A 0 + pole B 0 from rfl, add_re,add_im]
    linear_combination l (fun z hz => hr z (.inl hz)) + m (fun z hz => hr z (.inr hz))
  | @arc x v l r h cx cv =>
    have reach' (t) (ht : t ∈ Icc l r) := hr _ ⟨t,ht,rfl⟩
    let F := fun t => areaForm (x t) * v t
    let G := fun t => rate a b c s (x t) (v t)
    let L := fun t => v t / x t
    let R := fun t => correction a b c s (x t)
    let Y := fun t => (F t).re - b * G t - k a b c * (L t).im
    have nz (t) (ht : t ∈ Icc l r) : x t ≠ 0 :=
      norm_pos_iff.mp ((abs_nonneg _).trans_lt (reach' t ht).1)
    have d (t) (ht : t ∈ Icc l r) : HasDerivWithinAt R (Y t) (Icc l r) t := by
      obtain ⟨hl,hu⟩ := reach' t ht
      have dj := ((elbow_smooth ha hb hs hl hu).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
      have de := ((rod_smooth ha hb hs hl hu).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
      have dh := Potential.slope a b c (h.deriv t ht) dj de (nz t ht)
        (elbow_slit ha hb hs hl hu) (rod_slit ha hb hs hl hu)
      obtain ⟨hv,hw⟩ := velocities (c := c) ha hb hs (reach' t ht) (v t)
      simp only [Function.comp_apply] at dh
      rw [balance (pin_eq ha hb hs hl hu) hv (norm_elbow ha hb hs hl hu)
        (norm_rod ha hb hs hl hu) c, ← hw] at dh
      exact dh
    have cf : ContinuousOn F (Icc l r) := by
      unfold F areaForm form
      fun_prop
    have cg : ContinuousOn G (Icc l r) := regular ha hb hs h reach'
    have cl : ContinuousOn L (Icc l r) := h.cont.div h.continuousOn nz
    have cy : ContinuousOn Y (Icc l r) :=
      (cf.re.sub (continuousOn_const.mul cg)).sub (continuousOn_const.mul cl.im)
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
      (fun t ht => (d t ht).continuousWithinAt)
      (fun t ht => (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (cy.intervalIntegrable_of_Icc h.le)
    have ii {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
        (cf : ContinuousOn f (Icc l r)) : Integrable f (volume.restrict (Ioc l r)) :=
      (cf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le h.le] at ft
    unfold Y at ft
    erw [integral_sub ((ii cf.re).sub ((ii cg).const_mul b)) ((ii cl.im).const_mul (k a b c)),
      integral_sub (ii cf.re) ((ii cg).const_mul b), integral_const_mul, integral_const_mul] at ft
    rw [arcPole,arcInt]
    simp only [sub_zero,intervalIntegral.integral_of_le h.le]
    change (∫ t in Ioc l r, F t).re - b * (∫ t in Ioc l r, G t) -
      k a b c * (∫ t in Ioc l r, L t).im = _
    rw [integral_re (ii cf), integral_im (ii cl)] at ft
    exact ft

theorem certificate (ha : 0 < a) (hb : 0 < b) (hs : s = 1 ∨ s = -1)
    (h : Run a b c s p p S A W) (hr : ∀ z ∈ S, reach a b z) (hd : Border D S A) :
    (0 ∉ D → volume.real D = b * W) ∧
    (0 ∈ D → volume.real D = b * W + Real.pi * (a^2 + b^2 - 2*b*c)) := by
  have hz : (0 : ℂ) ∉ S := by
    intro hn
    have := (hr 0 hn).1
    rw [norm_zero] at this
    exact (abs_nonneg _).not_gt this
  have hp : (pole A 0).im = winding A 0 * (2 * Real.pi) := by
    obtain ⟨n,hn⟩ := h.walk.integer hz
    have hn' : (winding A 0 : ℂ) = n := by simp [winding,hn]
    have e : pole A 0 = (winding A 0 : ℂ) * (2 * Real.pi * I) := by
      rw [hn', ← hn, turns, div_mul_cancel₀]
      exact mul_ne_zero (by exact_mod_cast (show (2:ℝ) * Real.pi ≠ 0 by positivity)) I_ne_zero
    rw [e]
    simp
  have eq := add_up ha hb hs h hr
  rw [area h.walk hd, hp,sub_self] at eq
  constructor
  · intro ho
    rw [hd.outside 0 ho hz] at eq
    linarith
  · intro hi
    rw [hd.once 0 hi] at eq
    unfold k at eq
    linarith

end
end Arche.Lessons.Astra.AnaFlux2.Planimeter
