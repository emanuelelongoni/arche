import Mathlib

open Set MeasureTheory Filter Real Polynomial
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Enough

def Stream (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ ∃ M : ℝ, ∀ t > 0, ‖f t‖ ≤ M

noncomputable def price (p : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), exp (-p*t) * f t

private theorem weighted {p : ℝ} (hp : 0 < p) {f} (hf : Stream f) :
    IntegrableOn (fun t => exp (-p*t) * f t) (Ioi 0) := by
  obtain ⟨hc, M, hM⟩ := hf
  exact Integrable.mul_bdd (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0)
    (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hM t ht)

private theorem moments {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0))
    {x : ℝ → ℝ} (hx : Continuous x) (hm : MapsTo x (Ioi 0) (Icc 0 1))
    (hz : ∀ n : ℕ, (∫ t in Ioi 0, w t * x t ^ n) = 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun t => w t * g (x t)) (Ioi 0) ∧
    (∫ t in Ioi 0, w t * g (x t)) = 0 := by
  have hi (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
      IntegrableOn (fun t => w t * u (x t)) (Ioi 0) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    exact Integrable.mul_bdd hw ((hu.comp hx.continuousOn hm).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hM _ (hm ht))
  have hp (p : ℝ[X]) : (∫ t in Ioi 0, w t * p.eval (x t)) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      simp only [eval_add, mul_add]
      rw [integral_add (hi _ p.continuous.continuousOn) (hi _ q.continuous.continuousOn), a,b,add_zero]
    | monomial n c =>
      simp only [eval_monomial, mul_left_comm (w _) c]
      rw [integral_const_mul, hz, mul_zero]
  refine ⟨hi g hg, ?_⟩
  set A := ∫ t in Ioi 0, w t * g (x t)
  suffices ‖A‖ ≤ 0 by exact norm_le_zero_iff.mp this
  have bound (e : ℝ) (he : 0 < e) : ‖A‖ ≤ (∫ t in Ioi 0, ‖w t‖) * e := by
    obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn _ _ g hg e he
    have hb := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
      (fun t => w t * p.eval (x t) - w t * g (x t))
    rw [integral_sub (hi _ p.continuous.continuousOn) (hi g hg), hp, zero_sub, norm_neg] at hb
    refine hb.trans ?_
    rw [← integral_mul_const]
    refine integral_mono_ae ((hi _ p.continuous.continuousOn).sub (hi g hg)).norm
      (hw.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hp' _ (hm ht)).le (norm_nonneg _)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun e : ℝ => (∫ t in Ioi 0, ‖w t‖) * e) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_const_nhds (x := ∫ t in Ioi 0, ‖w t‖) |>.mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
    (eventually_mem_nhdsWithin.mono fun e he => bound e he)


private theorem unique {f g} (hf : Stream f) (hg : Stream g) {p h : ℝ}
    (hp : 0 < p) (hh : 0 < h) (H : ∀ n : ℕ, price (p + n*h) f = price (p + n*h) g) :
    EqOn f g (Ioi 0) := by
  let u := fun t => f t - g t
  obtain ⟨M,hM⟩ := hf.2
  obtain ⟨N,hN⟩ := hg.2
  have hu : Stream u := ⟨hf.1.sub hg.1, M+N, fun t ht =>
    (norm_sub_le _ _).trans (add_le_add (hM _ ht) (hN _ ht))⟩
  let x := fun t => exp (-h*t)
  have hx (t : ℝ) (ht : t > 0) : x t ∈ Ioo (0 : ℝ) 1 :=
    ⟨exp_pos _, exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) ht)⟩
  let w := fun t => exp (-p*t) * u t
  have hz (n : ℕ) : (∫ t in Ioi 0, w t * x t ^ n) = 0 := by
    have he (t : ℝ) : w t * x t ^ n =
        exp (-(p + n*h)*t) * f t - exp (-(p + n*h)*t) * g t := by
      dsimp [w,x,u]
      rw [← exp_natCast_mul, show -(p + n*h)*t = -p*t + n*(-h*t) by ring, exp_add]
      ring
    have hpn : 0 < p + n*h := by positivity
    simp_rw [he]
    rw [integral_sub (weighted hpn hf) (weighted hpn hg)]
    exact sub_eq_zero.mpr (H n)
  let φ := fun y : ℝ => y * (1-y) * u (-log y / h)
  have hc : ContinuousOn φ (Icc 0 1) := by
    intro y hy
    by_cases hI : y ∈ Ioo (0 : ℝ) 1
    · have ht : 0 < -log y / h := div_pos (neg_pos.mpr (log_neg hI.1 hI.2)) hh
      have ha : ContinuousAt (fun z : ℝ => z * (1-z)) y := by fun_prop
      have hb : ContinuousAt (fun z => -log z / h) y := ((continuousAt_log hI.1.ne').neg).div_const h
      exact (ha.mul ((hu.1.continuousAt (isOpen_Ioi.mem_nhds ht)).comp (f := fun z => -log z / h)
        hb)).continuousWithinAt
    have hy0 : y * (1-y) = 0 := by
      simp only [mem_Ioo] at hI
      rcases hy.1.eq_or_lt with rfl|a
      · ring
      have : y = 1 := le_antisymm hy.2 (le_of_not_gt fun b => hI ⟨a,b⟩)
      rw [this]; ring
    change Tendsto φ _ (𝓝 (y * (1-y) * _))
    rw [hy0, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g :=
      fun z : ℝ => ‖z * (1-z)‖ * (M+N)) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with z hz'
      dsimp only [φ]
      rw [norm_mul]
      rcases hz'.1.eq_or_lt with rfl|a
      · simp
      rcases hz'.2.eq_or_lt with rfl|b
      · simp
      exact mul_le_mul_of_nonneg_left (by
        have ht := div_pos (neg_pos.mpr (log_neg a b)) hh
        exact (norm_sub_le _ _).trans (add_le_add (hM _ ht) (hN _ ht))) (norm_nonneg _)
    · have hcont : Continuous (fun z : ℝ => ‖z * (1-z)‖ * (M+N)) := by fun_prop
      simpa only [ContinuousWithinAt, hy0, norm_zero, zero_mul] using hcont.continuousWithinAt (x := y) (s := Icc 0 1)
  obtain ⟨hi,hi0⟩ := moments (weighted hp hu) (x := x) (by unfold x; fun_prop)
    (fun t ht => Ioo_subset_Icc_self (hx t ht)) hz hc
  have he (t : ℝ) : w t * φ (x t) =
      exp (-p*t) * x t * (1-x t) * u t ^ 2 := by
    have hx' : -log (x t) / h = t := by
      dsimp [x]; rw [log_exp]; field_simp
    unfold w φ
    rw [hx']; ring
  have hpos (t : ℝ) (ht : t > 0) : 0 < exp (-p*t) * x t * (1-x t) :=
    mul_pos (mul_pos (exp_pos _) (hx t ht).1) (sub_pos.mpr (hx t ht).2)
  have hn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ w t * φ (x t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [he]; exact mul_nonneg (hpos t ht).le (sq_nonneg _)
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf.1 hg.1 (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hi0,
    ae_restrict_mem measurableSet_Ioi] with t ht ht'
  change w t * φ (x t) = 0 at ht
  rw [he] at ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (hpos t ht').ne'))


