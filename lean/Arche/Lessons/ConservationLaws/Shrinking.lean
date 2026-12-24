import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.Calculus.Deriv.Abs
import Arche.Lessons.ConservationLaws.Doubling

/-!
# The difference of two entropy solutions on a shrinking interval

The second step of `ana.conservation.kruzhkov.proof`. It is stated for a function `w ≥ 0`, which will be
`|u-v|`, and a function `Q` with `|Q| ≤ Lw`, which will be `q(u,v)`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.Shrinking
noncomputable section

/-! ### The cut-off function on the shrinking interval -/

/-- `γ` is smooth and not increasing, `1` for `r ≤ 0` and `0` for `r ≥ r₀`. -/
structure Cut (γ : ℝ → ℝ) (r₀ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  anti : Antitone γ
  one : ∀ r ≤ 0, γ r = 1
  zero : ∀ r, r₀ ≤ r → γ r = 0
  pos : 0 < r₀

namespace Cut
variable {γ : ℝ → ℝ} {r₀ : ℝ}

lemma nonneg (h : Cut γ r₀) (r : ℝ) : 0 ≤ γ r := by
  rw [← h.zero (max r r₀) (le_max_right _ _)]; exact h.anti (le_max_left _ _)

lemma le_one (h : Cut γ r₀) (r : ℝ) : γ r ≤ 1 := by
  rw [← h.one (min r 0) (min_le_right _ _)]; exact h.anti (min_le_left _ _)

lemma hasDeriv (h : Cut γ r₀) (r : ℝ) : HasDerivAt γ (deriv γ r) r :=
  (h.smooth.differentiable (by simp) r).hasDerivAt

end Cut

section Phi
variable {γ h : ℝ → ℝ} {r₀ R L T : ℝ}

/-- `φ(x,t) = h(t) γ(|x| - R - L(T-t))`. -/
def phi (γ h : ℝ → ℝ) (R L T : ℝ) (p : ℝ × ℝ) : ℝ := h p.2 * γ (|p.1| - R - L * (T - p.2))

/-- `φ` is a test function: near `x = 0` it does not depend on `x`. -/
lemma phi_test (hγ : Cut γ r₀) (hh : ContDiff ℝ ∞ h) (ch : HasCompactSupport h) (hT : ∀ t ∈ tsupport h, t < T)
    (hR : 0 < R) (hL : 0 ≤ L) {V : Set (ℝ × ℝ)} (hV : ∀ x, ∀ t ∈ tsupport h, (x, t) ∈ V) :
    Test V (phi γ h R L T) := by
  obtain ⟨m, hm⟩ := ch.isCompact.bddBelow
  let K : Set (ℝ × ℝ) := Icc (-(R + L * (T - m) + r₀)) (R + L * (T - m) + r₀) ×ˢ tsupport h
  have cK : IsCompact K := isCompact_Icc.prod ch.isCompact
  have zK : ∀ p ∉ K, phi γ h R L T p = 0 := by
    intro p hp
    by_cases ht : p.2 ∈ tsupport h
    · have h1 : R + L * (T - m) + r₀ < |p.1| := by
        by_contra! h'
        exact hp ⟨abs_le.mp h', ht⟩
      have h2 : L * (T - p.2) ≤ L * (T - m) := mul_le_mul_of_nonneg_left (by linarith [hm ht]) hL
      rw [phi, hγ.zero _ (by linarith), mul_zero]
    · rw [phi, image_eq_zero_of_notMem_tsupport ht, zero_mul]
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_, HasCompactSupport.intro cK zK, ?_⟩
  · by_cases ht : p.2 ∈ tsupport h
    · by_cases hx : p.1 = 0
      · have near : phi γ h R L T =ᶠ[𝓝 p] fun p => h p.2 := by
          have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 p, |z.1| < R := by
            have c : Continuous fun z : ℝ × ℝ => |z.1| := by fun_prop
            exact (c.tendsto p).eventually (gt_mem_nhds (by simpa [hx] using hR))
          have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.2 < T := (continuous_snd.tendsto p).eventually
            (gt_mem_nhds (hT _ ht))
          filter_upwards [o1, o2] with z h1 h2
          have := mul_nonneg hL (sub_nonneg.mpr h2.le)
          rw [phi, hγ.one _ (by linarith), mul_one]
        exact (hh.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq near
      · have ca : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => |p.1|) p := (contDiffAt_abs hx).comp p contDiffAt_fst
        exact (hh.comp contDiff_snd).contDiffAt.mul (hγ.smooth.contDiffAt.comp p
          ((ca.sub contDiffAt_const).sub (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))))
    · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport h).isOpen_compl.preimage continuous_snd).mem_nhds ht] with z hz
      rw [phi, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · refine (closure_minimal (fun p hp => ?_) cK.isClosed : tsupport _ ⊆ K).trans fun p hp => hV p.1 p.2 hp.2
    by_contra h'; exact hp (zK p h')

/-- `φ_t = h'γ + hLγ'`. -/
lemma phi_dt (hγ : Cut γ r₀) (hh : ContDiff ℝ ∞ h) (hφ : Differentiable ℝ (phi γ h R L T)) (x t : ℝ) :
    dt (phi γ h R L T) (x, t) = deriv h t * γ (|x| - R - L * (T - t))
      + h t * (L * deriv γ (|x| - R - L * (T - t))) := by
  have l : HasDerivAt (fun t : ℝ => (x, t)) ((0:ℝ), (1:ℝ)) t := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have e := ((hφ (x, t)).hasFDerivAt.comp_hasDerivAt t l).deriv
  have i : HasDerivAt (fun t => |x| - R - L * (T - t)) L t := by
    simpa using (((hasDerivAt_id t).const_sub T).const_mul L).const_sub (|x| - R)
  have d := (((hh.differentiable (by simp) t).hasDerivAt).mul ((hγ.hasDeriv _).comp t i)).deriv
  rw [dt, ← e]
  refine d.trans ?_
  simp only [Function.comp_apply]; ring

/-- `φ_x = hγ' sgn(x)`, so that `|φ_x| = -hγ'` for `h ≥ 0`. -/
lemma phi_dx (hγ : Cut γ r₀) (h0 : ∀ t, 0 ≤ h t) (hT : ∀ t ∈ tsupport h, t < T) (hR : 0 < R) (hL : 0 ≤ L)
    (hφ : Differentiable ℝ (phi γ h R L T)) (x t : ℝ) :
    |dx (phi γ h R L T) (x, t)| ≤ -(h t * deriv γ (|x| - R - L * (T - t))) := by
  have l : HasDerivAt (fun x : ℝ => (x, t)) ((1:ℝ), (0:ℝ)) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have e := ((hφ (x, t)).hasFDerivAt.comp_hasDerivAt x l).deriv
  have g0 : deriv γ (|x| - R - L * (T - t)) ≤ 0 := hγ.anti.deriv_nonpos
  have r0 : 0 ≤ -(h t * deriv γ (|x| - R - L * (T - t))) := by
    have := mul_nonneg (h0 t) (neg_nonneg.mpr g0); linarith
  rw [dx, ← e]
  by_cases hx : x = 0
  · -- the function does not depend on `x` near `0`
    have near : (phi γ h R L T ∘ fun x => (x, t)) =ᶠ[𝓝 x] fun _ => h t := by
      have o1 : ∀ᶠ z : ℝ in 𝓝 x, |z| < R := (continuous_abs.tendsto x).eventually
        (gt_mem_nhds (by simpa [hx] using hR))
      filter_upwards [o1] with z h1
      by_cases ht : t ∈ tsupport h
      · have := mul_nonneg hL (sub_nonneg.mpr (hT t ht).le)
        simp only [Function.comp_apply, phi]
        rw [hγ.one _ (by linarith), mul_one]
      · simp [phi, image_eq_zero_of_notMem_tsupport ht]
    rw [near.deriv_eq, deriv_const, abs_zero]; exact r0
  · have i : HasDerivAt (fun x => |x| - R - L * (T - t)) (SignType.sign x : ℝ) x :=
      ((hasDerivAt_abs hx).sub_const R).sub_const _
    have d := (((hγ.hasDeriv _).comp x i).const_mul (h t)).deriv
    have d' : deriv (phi γ h R L T ∘ fun x => (x, t)) x
        = h t * (deriv γ (|x| - R - L * (T - t)) * (SignType.sign x : ℝ)) := d
    have sg : |(SignType.sign x : ℝ)| ≤ 1 := by
      rcases lt_trichotomy x 0 with h | h | h
      · simp [sign_neg h]
      · exact absurd h hx
      · simp [sign_pos h]
    rw [d', abs_mul, abs_mul, abs_of_nonneg (h0 t), abs_of_nonpos g0]
    have := mul_le_mul_of_nonneg_left sg (mul_nonneg (h0 t) (neg_nonneg.mpr g0))
    linarith

end Phi

/-! ### Step 2 -/

section Decay
variable {f : ℝ → ℝ} {M L : ℝ} {w Q : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {r₀ R T : ℝ}

/-- `a(t) = ∫ |u(x,t)-v(x,t)| γ(|x|-R-L(T-t)) dx`, with `w = |u-v|`. -/
def amount (w : ℝ × ℝ → ℝ) (γ : ℝ → ℝ) (R L T t : ℝ) : ℝ := ∫ x, w (x, t) * γ (|x| - R - L * (T - t))

lemma amount_measurable (hw : Measurable w) (hγ : Cut γ r₀) : Measurable (amount w γ R L T) := by
  have c : Continuous fun p : ℝ × ℝ => γ (|p.2| - R - L * (T - p.1)) :=
    hγ.smooth.continuous.comp (by fun_prop)
  have : StronglyMeasurable fun p : ℝ × ℝ => w (p.2, p.1) * γ (|p.2| - R - L * (T - p.1)) :=
    ((hw.comp measurable_swap).mul c.measurable).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- The slices are integrable, and `a` is bounded for `t > 0`. -/
lemma amount_bound (bw : ∀ p, |w p| ≤ M) (hγ : Cut γ r₀) (hR : 0 < R) (hL : 0 ≤ L)
    (hT : 0 < T) {t : ℝ} (ht : 0 < t) :
    |amount w γ R L T t| ≤ M * (2 * (R + L * T + r₀)) := by
  have S0 : 0 ≤ R + L * T + r₀ := by have := hγ.pos; positivity
  have z : ∀ x ∉ Icc (-(R + L * T + r₀)) (R + L * T + r₀),
      w (x, t) * γ (|x| - R - L * (T - t)) = 0 := by
    intro x hx
    have h1 : R + L * T + r₀ < |x| := not_le.mp fun h => hx (abs_le.mp h)
    have h2 := mul_nonneg hL ht.le
    rw [hγ.zero _ (by linarith), mul_zero]
  rw [amount, ← setIntegral_eq_integral_of_forall_compl_eq_zero z]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := M)
    (s := Icc (-(R + L * T + r₀)) (R + L * T + r₀))
    (f := fun x => w (x, t) * γ (|x| - R - L * (T - t))) (by simp) fun x _ => by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (bw _)
      rw [Real.norm_of_nonneg (hγ.nonneg _)]; exact hγ.le_one _
  refine this.trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-- The inequality of the first step with `φ = hγ`: `∫ a h' ≥ 0`. -/
lemma amount_test (hw : Measurable w) (w0 : ∀ p, 0 ≤ w p) (bw : ∀ p, |w p| ≤ M) (hQ : Measurable Q)
    (bQ : ∀ p, |Q p| ≤ L * w p) (hL : 0 ≤ L)
    (hS : ∀ φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper w Q φ)
    (hγ : Cut γ r₀) (hR : 0 < R) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : ∀ t, 0 ≤ h t)
    (ch : HasCompactSupport h) (sh : tsupport h ⊆ Ioo 0 T) :
    0 ≤ ∫ t, amount w γ R L T t * deriv h t := by
  have hT : ∀ t ∈ tsupport h, t < T := fun t ht => (sh ht).2
  have hφ : Test Upper (phi γ h R L T) := phi_test hγ hh ch hT hR hL fun x t ht => (sh ht).1
  have hD : Test univ (phi γ (deriv h) R L T) :=
    phi_test hγ (contDiff_infty_iff_deriv.mp hh).2 ch.deriv
      (fun t ht => hT t (tsupport_deriv_subset (𝕜 := ℝ) ht)) hR hL fun _ _ _ => trivial
  have dφ : Differentiable ℝ (phi γ h R L T) := hφ.smooth.differentiable (by simp)
  have S := hS _ hφ fun p => mul_nonneg (h0 _) (hγ.nonneg _)
  have mU : MeasurableSet Upper := measurableSet_lt measurable_const measurable_snd
  obtain ⟨i1, i2⟩ := pair_integrable (M := M) (C := L * M) mU hw.aestronglyMeasurable
    hQ.aestronglyMeasurable (fun p _ => bw p)
    (fun p _ => (bQ p).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bw p)) hL))
    (hφ.mono (subset_univ _))
  have iD : Integrable fun p => w p * phi γ (deriv h) R L T p :=
    (hD.smooth.continuous.integrable_of_hasCompactSupport hD.compact).bdd_mul hw.aestronglyMeasurable
      (Eventually.of_forall bw)
  -- `|u-v| hLγ' + q(u,v) hγ' sgn(x) ≤ 0`
  have pw : ∀ p : ℝ × ℝ, w p * dt (phi γ h R L T) p + Q p * dx (phi γ h R L T) p
      ≤ w p * phi γ (deriv h) R L T p := by
    rintro ⟨x, t⟩
    have e1 := phi_dt hγ hh dφ x t
    have e2 := phi_dx hγ h0 hT hR hL dφ x t
    have e3 : Q (x, t) * dx (phi γ h R L T) (x, t)
        ≤ L * w (x, t) * -(h t * deriv γ (|x| - R - L * (T - t))) :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (bQ _) e2 (abs_nonneg _) (mul_nonneg hL (w0 _)))
    rw [e1]
    simp only [phi]
    linarith
  have le1 : pair Upper w Q (phi γ h R L T) ≤ ∫ p in Upper, w p * phi γ (deriv h) R L T p :=
    integral_mono (i1.add i2) iD.integrableOn pw
  have e4 : ∫ p in Upper, w p * phi γ (deriv h) R L T p = ∫ p, w p * phi γ (deriv h) R L T p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      have : p.2 ∉ tsupport h := fun h' => hp (sh h').1
      rw [phi, image_eq_zero_of_notMem_tsupport fun h' => this (tsupport_deriv_subset (𝕜 := ℝ) h')]; ring
  refine S.trans (le1.trans_eq (e4.trans ?_))
  rw [Measure.volume_eq_prod] at iD ⊢
  rw [integral_prod_symm _ iD]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [amount, phi]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The rise from `0` to `1` on `[t₁,t₁+δ]`. -/
def rise (t₁ δ t : ℝ) : ℝ := Real.smoothTransition ((t - t₁) / δ)

lemma rise_smooth (t₁ δ : ℝ) : ContDiff ℝ ∞ (rise t₁ δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma rise_zero {t₁ δ t : ℝ} (hδ : 0 < δ) (h : t ≤ t₁) : rise t₁ δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

lemma rise_one {t₁ δ t : ℝ} (hδ : 0 < δ) (h : t₁ + δ ≤ t) : rise t₁ δ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))

lemma smooth_deriv_zero {r : ℝ} (h : r ∉ Icc (0:ℝ) 1) : deriv Real.smoothTransition r = 0 := by
  rcases not_and_or.mp h with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (not_le.mp h)] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
    rw [this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (not_le.mp h)] with x hx using Real.smoothTransition.one_of_one_le hx.le
    rw [this.deriv_eq, deriv_const]

lemma rise_deriv (t₁ δ t : ℝ) : deriv (rise t₁ δ) t = deriv Real.smoothTransition ((t - t₁) / δ) * (1 / δ) := by
  have d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((t - t₁) / δ)) ((t - t₁) / δ) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  exact (d.comp t (((hasDerivAt_id t).sub_const t₁).div_const δ)).deriv

/-- `β_δ` is bounded by a constant times `1/δ` and has the integral `1`; at a point where the averages of
`|a(t)-a(t₁)|` tend to `0` the integrals `∫ a β_δ(t-t₁) dt` tend to `a(t₁)`. -/
lemma rise_limit {a : ℝ → ℝ} (ha : LocallyIntegrable a) {t₁ : ℝ} {ε : ℕ → ℝ} (ε0 : ∀ n, 0 < ε n)
    (hav : Tendsto (fun n => ⨍ y in Metric.closedBall t₁ (ε n), ‖a y - a t₁‖) atTop (𝓝 0)) :
    (∀ n, Integrable fun t => a t * deriv (rise t₁ (ε n)) t) ∧
    Tendsto (fun n => ∫ t, a t * deriv (rise t₁ (ε n)) t) atTop (𝓝 (a t₁)) := by
  have cS : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro isCompact_Icc
    fun r hr => smooth_deriv_zero hr).exists_bound_of_continuous cS
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have z : ∀ n, ∀ t ∉ Metric.closedBall t₁ (ε n), deriv (rise t₁ (ε n)) t = 0 := by
    intro n t ht
    rw [rise_deriv, smooth_deriv_zero, zero_mul]
    intro h
    refine ht (Metric.mem_closedBall.mpr ?_)
    have h1 := (div_nonneg_iff.mp h.1).resolve_right fun h' => (ε0 n).not_ge h'.2
    rw [Real.dist_eq, abs_of_nonneg h1.1]
    exact (div_le_one (ε0 n)).mp h.2
  have cr : ∀ n, Continuous (deriv (rise t₁ (ε n))) := fun n => (rise_smooth t₁ (ε n)).continuous_deriv (by simp)
  have csr : ∀ n, HasCompactSupport (deriv (rise t₁ (ε n))) := fun n =>
    HasCompactSupport.intro (isCompact_closedBall _ _) (z n)
  have one : ∀ n, ∫ t, deriv (rise t₁ (ε n)) t = 1 := by
    intro n
    have hs := z n
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, Real.closedBall_eq_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [ε0 n]),
      intervalIntegral.integral_deriv_eq_sub' _ rfl
        (fun x _ => (rise_smooth t₁ (ε n)).differentiable (by simp) x) (cr n).continuousOn,
      rise_one (ε0 n) le_rfl, rise_zero (ε0 n) (by linarith [ε0 n]), sub_zero]
  have i1 : ∀ n, Integrable fun t => a t * deriv (rise t₁ (ε n)) t := fun n => by
    simpa [mul_comm] using ha.integrable_smul_left_of_hasCompactSupport (cr n) (csr n)
  refine ⟨i1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hav.const_mul (2 * C))
  have i2 : Integrable fun t => a t₁ * deriv (rise t₁ (ε n)) t :=
    ((cr n).integrable_of_hasCompactSupport (csr n)).const_mul _
  have e : (∫ t, a t * deriv (rise t₁ (ε n)) t) - a t₁
      = ∫ t in Metric.closedBall t₁ (ε n), (a t - a t₁) * deriv (rise t₁ (ε n)) t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [z n t ht, mul_zero]]
    simp only [sub_mul]
    rw [integral_sub (i1 n) i2, integral_const_mul, one n, mul_one]
  rw [e]
  have iB : IntegrableOn (fun t => ‖a t - a t₁‖) (Metric.closedBall t₁ (ε n)) :=
    ((ha.integrableOn_isCompact (isCompact_closedBall _ _)).sub
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).norm
  calc ‖∫ t in Metric.closedBall t₁ (ε n), (a t - a t₁) * deriv (rise t₁ (ε n)) t‖
      ≤ ∫ t in Metric.closedBall t₁ (ε n), ‖a t - a t₁‖ * (C * (1 / ε n)) := by
        refine norm_integral_le_of_norm_le (iB.mul_const _) (Eventually.of_forall fun t => ?_)
        rw [norm_mul, rise_deriv, norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr (ε0 n).le)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC _)
          (one_div_nonneg.mpr (ε0 n).le)) (norm_nonneg _)
    _ = 2 * C * ⨍ y in Metric.closedBall t₁ (ε n), ‖a y - a t₁‖ := by
        rw [integral_mul_const, setAverage_eq, Real.volume_real_closedBall (ε0 n).le, smul_eq_mul]
        have := (ε0 n).ne'
        field_simp

/-- Step 2. Outside a null set `a` does not increase. -/
theorem step2 (hw : Measurable w) (w0 : ∀ p, 0 ≤ w p) (bw : ∀ p, |w p| ≤ M) (hQ : Measurable Q)
    (bQ : ∀ p, |Q p| ≤ L * w p) (hL : 0 ≤ L)
    (hS : ∀ φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper w Q φ)
    (hγ : Cut γ r₀) (hR : 0 < R) (hT : 0 < T) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ t₁ ∈ Ioo 0 T \ N, ∀ t₂ ∈ Ioo 0 T \ N, t₁ < t₂ →
      amount w γ R L T t₂ ≤ amount w γ R L T t₁ := by
  let a := (Ioi 0).indicator (amount w γ R L T)
  have ea : ∀ t > 0, a t = amount w γ R L T t := fun t ht => indicator_of_mem (show t ∈ Ioi 0 from ht) _
  have ma : Measurable a := (amount_measurable hw hγ).indicator measurableSet_Ioi
  have ba : ∀ t, ‖a t‖ ≤ |M * (2 * (R + L * T + r₀))| := fun t => by
    by_cases ht : 0 < t
    · rw [ea t ht]; exact (amount_bound bw hγ hR hL hT ht).trans (le_abs_self _)
    · rw [show a t = 0 from indicator_of_notMem (show t ∉ Ioi 0 from ht) _, norm_zero]
      exact abs_nonneg _
  have la : LocallyIntegrable a := (locallyIntegrable_const (|M * (2 * (R + L * T + r₀))|)).mono
    ma.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs (|_|), abs_abs]; exact ba t)
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have εl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have εl' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨εl, Eventually.of_forall ε0⟩
  have good : ∀ᵐ t : ℝ, Tendsto (fun n => ⨍ y in Metric.closedBall t (ε n), ‖a y - a t‖) atTop (𝓝 0) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume la 1] with t ht
    exact ht (fun _ => t) ε εl' (Eventually.of_forall fun n =>
      Metric.mem_closedBall_self (by rw [one_mul]; exact (ε0 n).le))
  refine ⟨_, ae_iff.mp good, fun t₁ h1 t₂ h2 h12 => ?_⟩
  obtain ⟨i1, l1⟩ := rise_limit la ε0 (not_not.mp h1.2)
  obtain ⟨i2, l2⟩ := rise_limit la ε0 (not_not.mp h2.2)
  rw [← ea t₁ h1.1.1, ← ea t₂ h2.1.1, ← sub_nonneg]
  refine ge_of_tendsto (l1.sub l2) ?_
  filter_upwards [εl.eventually (gt_mem_nhds (sub_pos.mpr h2.1.2))] with n hn
  -- `h` rises on `[t₁,t₁+δ]` and falls on `[t₂,t₂+δ]`
  let h : ℝ → ℝ := fun t => rise t₁ (ε n) t - rise t₂ (ε n) t
  have hh : ContDiff ℝ ∞ h := (rise_smooth _ _).sub (rise_smooth _ _)
  have zh : ∀ t ∉ Icc t₁ (t₂ + ε n), h t = 0 := by
    intro t ht
    rcases not_and_or.mp ht with h' | h'
    · have := not_le.mp h'
      simp only [h]
      rw [rise_zero (ε0 n) this.le, rise_zero (ε0 n) (this.trans h12).le, sub_zero]
    · have := not_le.mp h'
      simp only [h]
      rw [rise_one (ε0 n) this.le, rise_one (ε0 n) (by linarith), sub_self]
  have sh : tsupport h ⊆ Icc t₁ (t₂ + ε n) := closure_minimal (fun t ht => by
    by_contra h'; exact ht (zh t h')) isClosed_Icc
  have h0 : ∀ t, 0 ≤ h t := fun t => sub_nonneg.mpr (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (ε0 n).le))
  have key := amount_test (T := T) hw w0 bw hQ bQ hL hS hγ hR hh h0 (HasCompactSupport.intro isCompact_Icc zh)
    (sh.trans fun t ht => ⟨h1.1.1.trans_le ht.1, by linarith [ht.2]⟩)
  have dh : ∀ t, deriv h t = deriv (rise t₁ (ε n)) t - deriv (rise t₂ (ε n)) t := fun t =>
    deriv_fun_sub ((rise_smooth _ _).differentiable (by simp) t) ((rise_smooth _ _).differentiable (by simp) t)
  rw [← integral_sub (i1 n) (i2 n)]
  refine key.trans_eq (integral_congr_ae (Eventually.of_forall fun t => ?_))
  by_cases ht : 0 < t
  · simp only [ea t ht, dh]; ring
  · have e1 : deriv h t = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h' =>
        ht (h1.1.1.trans_le (sh (tsupport_deriv_subset (𝕜 := ℝ) h')).1)]
    have : a t = 0 := indicator_of_notMem (show t ∉ Ioi 0 from ht) _
    simp [this, e1]

end Decay

end
end Arche.Lessons.ConservationLaws.Shrinking
