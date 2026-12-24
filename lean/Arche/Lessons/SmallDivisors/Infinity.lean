import Mathlib
import Arche.Lessons.SmallDivisors.Proper

/-! The passage from the disc to the neighbourhood of infinity. Step 3 of
ana.conformal.boettcher.proof and step 3 of ana.conformal.mandelbrot-connected.proof use it. -/

open Set Metric Filter Topology Function Bornology
noncomputable section
namespace Arche.Lessons.SmallDivisors.Infinity

/-- The set `|w| > e^t`. -/
def Out (t : ℝ) : Set ℂ := {w | Real.exp t < ‖w‖}

lemma openOut (t : ℝ) : IsOpen (Out t) := isOpen_lt continuous_const continuous_norm

lemma mem_out {t : ℝ} {w : ℂ} (h : w ≠ 0) : w ∈ Out t ↔ t < Real.log ‖w‖ :=
  (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr h)).symm

lemma out_ne {t : ℝ} {w : ℂ} (h : w ∈ Out t) : w ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos t).trans h)

lemma connectedOut (t : ℝ) : IsConnected (Out t) := by
  have c : IsConnected (Ioi (Real.exp t) ×ˢ (univ : Set ℝ)) :=
    isConnected_Ioi.prod isConnected_univ
  have k : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by fun_prop
  convert c.image _ k.continuousOn using 1
  ext w
  constructor
  · intro h
    exact ⟨(‖w‖, w.arg), ⟨h, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
  · rintro ⟨⟨s, θ⟩, ⟨h, -⟩, rfl⟩
    have h' : Real.exp t < s := h
    simpa [Out, Complex.norm_exp_ofReal_mul_I, abs_of_pos ((Real.exp_pos t).trans h')] using h'

lemma inv_out {t : ℝ} {w : ℂ} (h : w ≠ 0) : w⁻¹ ∈ Out t ↔ w ∈ ball (0 : ℂ) (Real.exp (-t)) := by
  have := norm_pos_iff.mpr h
  rw [Out, mem_ofPred_eq, norm_inv, mem_ball, dist_zero_right, Real.exp_neg,
    lt_inv_comm₀ (Real.exp_pos t) this]

/-- If `φ(z)/z → 1`, then `φ(z) → ∞`. -/
lemma escapes {φ : ℂ → ℂ} (as : Tendsto (fun z => φ z / z) (cobounded ℂ) (𝓝 1)) :
    Tendsto φ (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have a : Tendsto (fun z => ‖φ z / z‖ * ‖z‖) (cobounded ℂ) atTop := by
    have := as.norm; rw [norm_one] at this
    exact this.pos_mul_atTop one_pos tendsto_norm_cobounded_atTop
  refine a.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with z hz
  rw [norm_div, div_mul_cancel₀ _ hz.ne']

variable {φ : ℂ → ℂ} {g : ℂ → ℝ} {t : ℝ}

/-- Let `|φ| = e^g` on the set `g > t` and `φ(z)/z → 1`. In the coordinates `1/z` and `1/w` this is
a proper map with one simple zero, so `φ` is a bijection to the set `|w| > e^t`. -/
theorem outside (cg : Continuous g) (g0 : g 0 ≤ t) (d : DifferentiableOn ℂ φ {z | t < g z})
    (nz : ∀ z, t < g z → φ z ≠ 0) (lg : ∀ z, t < g z → Real.log ‖φ z‖ = g z)
    (as : Tendsto (fun z => φ z / z) (cobounded ℂ) (𝓝 1))
    (big : ∀ᶠ z in cobounded ℂ, t < g z) :
    BijOn φ {z | t < g z} (Out t) ∧
    DifferentiableOn ℂ (invFunOn φ {z | t < g z}) (Out t) ∧ IsConnected {z | t < g z} := by
  classical
  let V := {z | t < g z}
  let W := {u : ℂ | u = 0 ∨ t < g u⁻¹}
  let Ψ := fun u : ℂ => if u = 0 then 0 else (φ u⁻¹)⁻¹
  have Ψ0 : Ψ 0 = 0 := by simp [Ψ]
  have Ψn {u : ℂ} (h : u ≠ 0) : Ψ u = (φ u⁻¹)⁻¹ := by simp [Ψ, h]
  have oV : IsOpen V := isOpen_lt continuous_const cg
  have ci {u : ℂ} (h : u ≠ 0) : ContinuousAt (fun u => g u⁻¹) u :=
    ContinuousAt.comp (f := fun u : ℂ => u⁻¹) cg.continuousAt (continuousAt_inv₀ h)
  have inv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
  have oW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    by_cases h : u = 0
    · subst h
      have := eventually_nhdsWithin_iff.mp (inv.eventually big)
      filter_upwards [this] with v hv
      by_cases k : v = 0
      · exact Or.inl k
      · exact Or.inr (hv k)
    · filter_upwards [(ci h).eventually (lt_mem_nhds (hu.resolve_left h))] with v hv using Or.inr hv
  have size {u : ℂ} (h : u ≠ 0) (hu : t < g u⁻¹) : ‖Ψ u‖ = Real.exp (-g u⁻¹) := by
    rw [Ψn h, norm_inv, ← lg _ hu, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (nz _ hu))]
  have der : HasDerivAt Ψ 1 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have a := (as.comp inv).inv₀ one_ne_zero
    rw [inv_one] at a
    refine a.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u ≠ 0 := hu
    simp only [comp_apply, slope_def_field, Ψ0, sub_zero, Ψn hu]
    rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have dΨ : DifferentiableOn ℂ Ψ W := by
    intro u hu
    by_cases h : u = 0
    · subst h; exact der.differentiableAt.differentiableWithinAt
    have hu := hu.resolve_left h
    have a : DifferentiableAt ℂ φ u⁻¹ := d.differentiableAt (oV.mem_nhds hu)
    have b : DifferentiableAt ℂ (fun u : ℂ => (φ u⁻¹)⁻¹) u :=
      (a.comp u (differentiableAt_inv h)).inv (nz _ hu)
    refine (b.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h] with v hv using Ψn hv
  have only : ∀ u ∈ W, Ψ u = 0 ↔ u = 0 := by
    intro u hu
    refine ⟨fun e => ?_, fun e => e ▸ Ψ0⟩
    by_contra h
    rw [Ψn h] at e
    exact nz _ (hu.resolve_left h) (inv_eq_zero.mp e)
  have maps : MapsTo Ψ W (ball 0 (Real.exp (-t))) := by
    intro u hu
    rw [mem_ball, dist_zero_right]
    by_cases h : u = 0
    · rw [h, Ψ0, norm_zero]; exact Real.exp_pos _
    · rw [size h (hu.resolve_left h)]
      exact Real.exp_lt_exp.mpr (neg_lt_neg (hu.resolve_left h))
  -- the sets of small values are compact
  have cpt : ∀ s < Real.exp (-t), IsCompact {u ∈ W | ‖Ψ u‖ ≤ s} := by
    intro s hs
    rcases le_or_gt s 0 with s0 | s0
    · refine (Set.Finite.subset (finite_singleton (0 : ℂ)) ?_).isCompact
      rintro u ⟨hu, h⟩
      exact (only u hu).mp (norm_le_zero_iff.mp (h.trans s0))
    let L := -Real.log s
    have tL : t < L := by
      have := (Real.log_lt_iff_lt_exp s0).mpr hs
      simp only [L]; linarith
    have e : {u ∈ W | ‖Ψ u‖ ≤ s} = {u : ℂ | u = 0 ∨ L ≤ g u⁻¹} := by
      ext u
      by_cases h : u = 0
      · simp [h, W, Ψ0, s0.le]
      have key : Real.exp (-g u⁻¹) ≤ s ↔ L ≤ g u⁻¹ := by
        rw [← Real.le_log_iff_exp_le s0]; simp only [L]; constructor <;> intro <;> linarith
      simp only [mem_ofPred_eq, h, false_or, W]
      constructor
      · rintro ⟨a, b⟩; rw [size h a] at b; exact key.mp b
      · intro a
        have : t < g u⁻¹ := tL.trans_le a
        exact ⟨this, by rw [size h this]; exact key.mpr a⟩
    rw [e]
    apply isCompact_of_isClosed_isBounded
    · rw [← isOpen_compl_iff]
      have o := ContinuousOn.isOpen_inter_preimage (f := fun u : ℂ => g u⁻¹) (s := {0}ᶜ)
        (fun u hu => (ci hu).continuousWithinAt) isOpen_compl_singleton (isOpen_Iio (a := L))
      convert o using 1
      ext u
      simp
    · obtain ⟨δ, δ0, H⟩ := Metric.eventually_nhds_iff_ball.mp
        (cg.continuousAt.eventually (gt_mem_nhds (g0.trans_lt tL)))
      refine (isBounded_iff_forall_norm_le).mpr ⟨δ⁻¹, fun u hu => ?_⟩
      by_cases h : u = 0
      · rw [h, norm_zero]; positivity
      by_contra! lt
      have := H u⁻¹ (by
        rw [mem_ball, dist_zero_right, norm_inv]
        exact inv_lt_of_inv_lt₀ δ0 lt)
      exact absurd (hu.resolve_left h) (not_le.mpr this)
  have simple : analyticOrderAt Ψ 0 = 1 := by
    apply (dΨ.analyticOnNhd oW 0 (Or.inl rfl)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero Ψ0
    rw [der.deriv]; exact one_ne_zero
  obtain ⟨b, -, -⟩ := Proper.proper (Real.exp_pos _) oW dΨ maps cpt (Or.inl rfl) only simple
  have mV : MapsTo φ V (Out t) := fun z hz => (mem_out (nz z hz)).mpr (by rw [lg z hz]; exact hz)
  have inj : InjOn φ V := by
    intro x hx y hy e
    have x0 : x ≠ 0 := by rintro rfl; exact g0.not_gt hx
    have y0 : y ≠ 0 := by rintro rfl; exact g0.not_gt hy
    refine inv_injective (b.injOn (Or.inr (by rw [inv_inv]; exact hx))
      (Or.inr (by rw [inv_inv]; exact hy)) ?_)
    rw [Ψn (inv_ne_zero x0), Ψn (inv_ne_zero y0), inv_inv, inv_inv, e]
  have sur : SurjOn φ V (Out t) := by
    intro w hw
    have w0 := out_ne hw
    obtain ⟨u, hu, e⟩ := b.surjOn ((inv_out (inv_ne_zero w0)).mp (by rwa [inv_inv]))
    have u0 : u ≠ 0 := by rintro rfl; rw [Ψ0] at e; exact inv_ne_zero w0 e.symm
    rw [Ψn u0] at e
    exact ⟨u⁻¹, hu.resolve_left u0, inv_injective e⟩
  have bij : BijOn φ V (Out t) := ⟨mV, inj, sur⟩
  have hol := (Arche.Lessons.Conformal.Injective.injective oV d inj).2.2
  rw [bij.image_eq] at hol
  refine ⟨bij, hol, ?_⟩
  have im : invFunOn φ V '' Out t = V := by
    rw [← bij.image_eq]; exact inj.invFunOn_image Subset.rfl
  have := (connectedOut t).image _ hol.continuousOn
  rwa [im] at this

end Arche.Lessons.SmallDivisors.Infinity
