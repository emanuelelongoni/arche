import Arche.Lessons.SobolevSpaces.Shared
import Arche.Lessons.SobolevSpaces.Weak
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
Boundary values of the functions in `W^{1,p}(H)` for the half-space `H = {x_n > 0}`.
The dimension is `n = m + 1`, and the last coordinate has the number `Fin.last m`.
-/

namespace Arche.Lessons.SobolevSpaces.Trace
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Shared
open Arche.Lessons.SobolevSpaces.Weak
open scoped ENNReal ContDiff Gradient

variable {m : ℕ} {p : ℝ≥0∞}

/-- The half-space. -/
def H (m : ℕ) : Set (E (m + 1)) := {x | 0 < x (Fin.last m)}

lemma isOpen_H : IsOpen (H m) :=
  isOpen_lt continuous_const (by fun_prop : Continuous fun x : E (m + 1) => x (Fin.last m))

/-- The point `(x', t)`. -/
noncomputable def up (y : E m) (t : ℝ) : E (m + 1) := place (Fin.last m) y.ofLp t

lemma up_last (y : E m) (t : ℝ) : up y t (Fin.last m) = t := place_same _ _ _

lemma continuous_up : Continuous fun z : E m × ℝ => up z.1 z.2 :=
  (continuous_place (Fin.last m)).comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_fst).prodMk continuous_snd)

lemma continuous_up_left (t : ℝ) : Continuous fun y : E m => up y t :=
  continuous_up.comp (by fun_prop : Continuous fun y : E m => (y, t))

lemma continuous_up_right (y : E m) : Continuous fun t : ℝ => up y t :=
  continuous_up.comp (by fun_prop : Continuous fun t : ℝ => (y, t))

lemma up_preserving :
    MeasurePreserving (fun z : E m × ℝ => up z.1 z.2) (volume.prod volume) volume :=
  (place_preserving (Fin.last m)).comp
    ((PiLp.volume_preserving_ofLp (Fin m)).prod (MeasurePreserving.id volume))

lemma up_embedding : MeasurableEmbedding (fun z : E m × ℝ => up z.1 z.2) :=
  (place_embedding (Fin.last m)).comp
    ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding

/-! ### Step 1: smooth functions are dense -/

/-- The unit vector `e_n`. -/
noncomputable abbrev en (m : ℕ) : E (m + 1) := unit (Fin.last m)

/-- After a shift by `s` the function has weak derivatives for `x_n > -s`. -/
lemma shift {f : E (m + 1) → ℝ} {g : E (m + 1) → E (m + 1)} (h : HasGrad (H m) p f g) (s : ℝ)
    (i : Fin (m + 1)) :
    WeakDeriv {x : E (m + 1) | -s < x (Fin.last m)} i
      (fun x => (H m).indicator f (x + s • en m)) (fun x => (H m).indicator g (x + s • en m) i) := by
  intro φ hφ
  let ψ : E (m + 1) → ℝ := fun x => φ (x - s • en m)
  have hψ : IsTest (H m) ψ := by
    refine ⟨hφ.smooth.comp (contDiff_id.sub contDiff_const),
      hφ.compact.comp_homeomorph (Homeomorph.subRight (s • en m)), ?_⟩
    intro x hx
    have : x - s • en m ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (f := fun x => x - s • en m) (by fun_prop) hx
    have := hφ.supp this
    have e : (en m) (Fin.last m) = 1 := by simp
    have : -s < x (Fin.last m) - s * (en m) (Fin.last m) := this
    rw [e, mul_one] at this
    change 0 < x (Fin.last m)
    linarith
  have dψ (x) : partial' i ψ x = partial' i φ (x - s • en m) := by
    rw [partial', partial']
    congr 1
    simpa only [ψ, sub_eq_add_neg] using fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) (-(s • en m))
  have w := h.weak i ψ hψ
  rw [(hφ.pderiv i).setIntegral, hφ.setIntegral]
  rw [← integral_indicator isOpen_H.measurableSet, ← integral_indicator isOpen_H.measurableSet,
    ← integral_add_right_eq_self _ (s • en m),
    ← integral_add_right_eq_self (fun x => (H m).indicator (fun x => g x i * ψ x) x) (s • en m)] at w
  convert w using 3
  · rename_i x
    by_cases k : x + s • en m ∈ H m <;> simp [k, dψ]
  · ext x
    by_cases k : x + s • en m ∈ H m <;> simp [k, ψ]

/-- Part (a): the restrictions of test functions are dense in `W^{1,p}(H)`. -/
theorem dense [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E (m + 1) → ℝ} {g : E (m + 1) → E (m + 1)}
    (h : HasGrad (H m) p f g) :
    ∃ φ : ℕ → E (m + 1) → ℝ, (∀ j, IsTest univ (φ j)) ∧
      SobTendsto (H m) p φ (fun j => ∇ (φ j)) f g := by
  have p1 : 1 ≤ p := Fact.out
  have mH := isOpen_H (m := m) |>.measurableSet
  refine seq_of_eps fun ε hε => ?_
  let F := (H m).indicator f
  let G := (H m).indicator g
  have mF : MemLp F p volume := (memLp_indicator_iff_restrict mH.nullMeasurableSet).mpr h.fun_mem
  have mG : MemLp G p volume := (memLp_indicator_iff_restrict mH.nullMeasurableSet).mpr h.grad_mem
  let η := min (ε / 8) 1
  have η0 : η ≠ 0 := by simp [η, hε]
  have ηt : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  -- a small shift
  have t1 := translate hp' mF
  have t2 := translate hp' mG
  have ts : Tendsto (fun s : ℝ => s • en m) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s • en m) (𝓝 0) (𝓝 ((0 : ℝ) • en m)) :=
      tendsto_id.smul_const _
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, s0, e1, e2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (((t1.comp ts).eventually_le_const (pos_iff_ne_zero.mpr η0)).and
      ((t2.comp ts).eventually_le_const (pos_iff_ne_zero.mpr η0)))).exists
  replace s0 : 0 < s := s0
  let Fs := fun x => F (x + s • en m)
  let Gs := fun x => G (x + s • en m)
  have mp : MeasurePreserving (fun x : E (m + 1) => x + s • en m) := measurePreserving_add_right _ _
  have mFs : MemLp Fs p volume := mF.comp_measurePreserving mp
  have mGs : MemLp Gs p volume := mG.comp_measurePreserving mp
  -- local means with a radius of at most `s / 2`
  obtain ⟨d, d0, hd⟩ := mean_near hp' mFs η0
  obtain ⟨d', d0', hd'⟩ := mean_near hp' mGs η0
  let r := min (min d d') (s / 2)
  have r0 : 0 < r := lt_min (lt_min d0 d0') (by linarith)
  let φ := bump (m + 1) r r0
  have a := hd φ ((min_le_left _ _).trans (min_le_left _ _))
  have b := hd' φ ((min_le_left _ _).trans (min_le_right _ _))
  let u := mean φ Fs
  have su : ContDiff ℝ ∞ u := mean_smooth φ (mFs.locallyIntegrable p1)
  have gu {x} (hx : x ∈ H m) : ∇ u x = mean φ Gs x := by
    refine grad_mean φ mFs mGs (U := {x | -s < x (Fin.last m)}) (shift h s) fun z hz => ?_
    have h1 : |(z - x) (Fin.last m)| ≤ ‖z - x‖ := PiLp.norm_apply_le (z - x) _
    have h2 : ‖z - x‖ ≤ r := by rw [← dist_eq_norm]; exact hz
    have h3 : r ≤ s / 2 := min_le_right _ _
    have h4 := (abs_le.mp ((h1.trans h2).trans h3)).1
    rw [PiLp.sub_apply] at h4
    have h5 : 0 < x (Fin.last m) := hx
    change -s < z (Fin.last m)
    linarith
  have aeH : ∀ᵐ x ∂volume.restrict (H m), x ∈ H m := ae_restrict_mem mH
  have eg : ∇ u =ᵐ[volume.restrict (H m)] mean φ Gs := aeH.mono fun x hx => gu hx
  have mu : MemLp u p volume := mean_memLp mFs (ne_top_of_le_ne_top ηt a)
  have mgu : MemLp (∇ u) p (volume.restrict (H m)) :=
    ((mean_memLp mGs (ne_top_of_le_ne_top ηt b)).restrict _).ae_eq eg.symm
  -- `u` is near to `f` in `W^{1,p}(H)`
  have n1 : eLpNorm (u - f) p (volume.restrict (H m)) ≤ η + η := by
    have e : u - f =ᵐ[volume.restrict (H m)] (u - Fs) + (Fs - F) := aeH.mono fun x hx => by
      simp [F, hx]
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_add_le p1).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans a
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans e1
  have n2 : eLpNorm (∇ u - g) p (volume.restrict (H m)) ≤ η + η := by
    have e : ∇ u - g =ᵐ[volume.restrict (H m)] (mean φ Gs - Gs) + (Gs - G) := aeH.mono fun x hx => by
      simp [G, hx, gu hx]
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_add_le p1).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans b
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans e2
  -- cutting off
  obtain ⟨ψ, tψ, lψ⟩ := cutoff hp' su (mu.restrict (H m)) mgu
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp lψ (ε / 2) (ENNReal.half_pos hε)).exists
  refine ⟨ψ j, tψ j, ?_⟩
  calc _ ≤ _ := sobNorm_triangle (f' := u) (g' := ∇ u) p1
    _ ≤ ε / 2 + ((η + η) + (η + η)) := add_le_add hj (add_le_add n1 n2)
    _ ≤ ε / 2 + ((ε / 8 + ε / 8) + (ε / 8 + ε / 8)) := by gcongr <;> exact min_le_left _ _
    _ = ε := by
        have : (ε / 8 + ε / 8) + (ε / 8 + ε / 8) = ε / 2 := by
          rw [← ENNReal.add_div, ← ENNReal.add_div, ← two_mul, ← two_mul, ← mul_assoc,
            show (8 : ℝ≥0∞) = 2 * 2 * 2 by norm_num]
          exact ENNReal.mul_div_mul_left _ _ (by simp) (by finiteness)
        rw [this, ENNReal.add_halves]

/-! ### Step 2: a bound for boundary values -/

/-- `|u(0)|^q` is at most the integral of the derivative of `|u|^q`. -/
lemma point {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (cu : HasCompactSupport u) {q : ℝ} (hq : 1 ≤ q) :
    ‖u 0‖ₑ ^ q ≤ ENNReal.ofReal q * ∫⁻ t in Ioi 0, ‖u t‖ₑ ^ (q - 1) * ‖deriv u t‖ₑ := by
  rcases hq.eq_or_lt with rfl | q1
  · rw [ENNReal.rpow_one, ← eNorm_neg, ← cu.integral_Ioi_deriv_eq hu 0]
    simpa using eNorm_integral_le_lintegral_eNorm _
  · have q0 : 0 < q := by linarith
    let v : ℝ → ℝ := fun t => ‖u t‖ ^ q
    have hv : ContDiff ℝ 1 v := hu.norm_rpow q1
    have cv : HasCompactSupport v := cu.comp_left (g := fun t : ℝ => ‖t‖ ^ q)
      (by simp [Real.zero_rpow q0.ne'])
    have pw {s : ℝ} (s0 : 0 ≤ s) (t : ℝ) : ENNReal.ofReal (‖u t‖ ^ s) = ‖u t‖ₑ ^ s := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) s0, ofReal_norm]
    have a : ‖u 0‖ₑ ^ q = ‖- v 0‖ₑ := by
      have v0 : 0 ≤ v 0 := Real.rpow_nonneg (norm_nonneg _) _
      rw [eNorm_neg, Real.eNorm_of_nonneg v0]
      exact (pw q0.le 0).symm
    rw [a, ← cv.integral_Ioi_deriv_eq hv 0, ← lintegral_const_mul' _ _ (by simp)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    have b := norm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) (x := t) q1
    rw [norm_deriv_eq_norm_fderiv.symm, norm_deriv_eq_norm_fderiv.symm] at b
    have := ENNReal.ofReal_le_ofReal b
    rwa [ofReal_norm, mul_assoc, ENNReal.ofReal_mul q0.le, ENNReal.ofReal_mul (by positivity),
      pw (by linarith), ofReal_norm] at this

/-- An integral over the half-space, first over `x_n > 0`. -/
lemma lintegral_H {Ψ : E (m + 1) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ x in H m, Ψ x = ∫⁻ y : E m, ∫⁻ t in Ioi 0, Ψ (up y t) := by
  rw [← lintegral_indicator isOpen_H.measurableSet, ← up_preserving.lintegral_comp_emb up_embedding,
    lintegral_prod (fun z : E m × ℝ => (H m).indicator Ψ (up z.1 z.2))
      ((hΨ.indicator isOpen_H.measurableSet).comp continuous_up.measurable).aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  have : up y t ∈ H m ↔ t ∈ Ioi (0 : ℝ) := by
    change 0 < up y t (Fin.last m) ↔ _; rw [up_last]; rfl
  by_cases k : t ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem k, indicator_of_mem (this.mpr k)]
  · simp only [indicator_of_notMem k, indicator_of_notMem (mt this.mp k)]

/-- `∫|f(x',0)|^p dx' ≤ p ‖f‖_{1,p}^p` for test functions. -/
lemma bound [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E (m + 1) → ℝ} (hf : IsTest univ f) :
    eLpNorm (fun y : E m => f (up y 0)) p volume ≤
      ENNReal.ofReal p.toReal ^ (1 / p.toReal) * sobNorm (H m) p f (∇ f) := by
  have p1 : 1 ≤ p := Fact.out
  have p0 : p ≠ 0 := (zero_lt_one.trans_le p1).ne'
  have q1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' p1
  have q0 : 0 < p.toReal := by linarith
  set q := p.toReal
  have hf1 : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have cf := hf1.continuous
  have cd := continuous_partial hf1 (Fin.last m)
  let N := sobNorm (H m) p f (∇ f)
  let μ := volume.restrict (H m)
  have key : ∫⁻ y : E m, ‖f (up y 0)‖ₑ ^ q ≤ ENNReal.ofReal q * N ^ q := by
    calc _ ≤ ∫⁻ y : E m, ENNReal.ofReal q * ∫⁻ t in Ioi 0,
            ‖f (up y t)‖ₑ ^ (q - 1) * ‖partial' (Fin.last m) f (up y t)‖ₑ := by
          refine lintegral_mono fun y => ?_
          have := point (line_smooth (Fin.last m) hf1 y.ofLp)
            (line_compact (Fin.last m) hf.compact y.ofLp) q1
          simp only [(line_hasDerivAt (Fin.last m) hf1 y.ofLp _).deriv] at this
          exact this
      _ = ENNReal.ofReal q * ∫⁻ x in H m, ‖f x‖ₑ ^ (q - 1) * ‖partial' (Fin.last m) f x‖ₑ := by
          rw [lintegral_const_mul' _ _ (by simp)]
          congr 1
          exact (lintegral_H (Ψ := fun x => ‖f x‖ₑ ^ (q - 1) * ‖partial' (Fin.last m) f x‖ₑ)
            ((cf.measurable.eNorm.pow_const _).mul cd.measurable.eNorm)).symm
      _ ≤ ENNReal.ofReal q * (eLpNorm f p μ ^ (q - 1) * eLpNorm (∇ f) p μ) := by
          gcongr
          have dn : eLpNorm (partial' (Fin.last m) f) p μ ≤ eLpNorm (∇ f) p μ :=
            eLpNorm_mono cd.aestronglyMeasurable fun x => abs_partial_le f _ x
          refine le_trans ?_ (mul_le_mul_right dn _)
          rcases q1.eq_or_lt with e | q1
          · have : p = 1 := by
              rw [← ENNReal.ofReal_toReal hp', show p.toReal = 1 from e.symm, ENNReal.ofReal_one]
            rw [this, eLpNorm_one_eq_lintegral_eNorm cd.aestronglyMeasurable, ← e]
            simp [μ]
          · have conj := (Real.HolderConjugate.conjExponent q1).symm
            have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ conj
              (cf.measurable.eNorm.pow_const (q - 1)).aemeasurable cd.measurable.eNorm.aemeasurable
            refine h.trans (le_of_eq ?_)
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' cf.aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' cd.aestronglyMeasurable,
              ← ENNReal.rpow_mul]
            have q2 : q - 1 ≠ 0 := by linarith
            simp only [← ENNReal.rpow_mul]
            rw [show (q - 1) * q.conjExponent = q by rw [Real.conjExponent]; field_simp,
              show 1 / q.conjExponent = 1 / q * (q - 1) by rw [Real.conjExponent]; field_simp]
      _ ≤ ENNReal.ofReal q * (N ^ (q - 1) * N) := by
          have a : eLpNorm f p μ ≤ N := le_self_add
          have b : eLpNorm (∇ f) p μ ≤ N := le_add_self
          exact mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow a (by linarith)) b) _
      _ = _ := by
          congr 1
          nth_rw 2 [← ENNReal.rpow_one N]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
  have cb : Continuous fun y : E m => f (up y 0) := cf.comp (continuous_up_left 0)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' cb.aestronglyMeasurable]
  calc _ ≤ _ := ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel q0.ne', ENNReal.rpow_one]

/-- The space `𝒟(ℝⁿ)`. -/
noncomputable def TestSpace (n : ℕ) : Submodule ℝ (E n → ℝ) where
  carrier := {φ | IsTest univ φ}
  zero_mem' := isTest_zero.1
  add_mem' {φ ψ} h k := by simpa using (Shared.IsTest.add_smul h k 1).1
  smul_mem' c φ h := by
    simpa using (Shared.IsTest.add_smul (isTest_zero (U := univ)).1 h c).1

/-- A test function as an element of `W^{1,p}(H)`. -/
noncomputable def restr [Fact (1 ≤ p)] : TestSpace (m + 1) →ₗ[ℝ] Sob (H m) p where
  toFun φ := (IsTest.hasGrad φ.2).toSob
  map_add' φ ψ := by
    have g : ∇ (φ.1 + ψ.1) = ∇ φ.1 + ∇ ψ.1 := by
      simpa using (Shared.IsTest.add_smul φ.2 ψ.2 1).2
    exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext rfl
      (MemLp.toLp_congr (IsTest.hasGrad (U := H m) (φ + ψ).2).grad_mem
        (((IsTest.hasGrad (U := H m) φ.2).grad_mem).add
        (IsTest.hasGrad (U := H m) ψ.2).grad_mem) (.of_eq g))))
  map_smul' c φ := by
    have g : ∇ (c • φ.1) = c • ∇ φ.1 := by
      have := (Shared.IsTest.add_smul (isTest_zero (U := univ)).1 φ.2 c).2
      rwa [(isTest_zero (U := (univ : Set (E (m + 1))))).2, zero_add, zero_add] at this
    exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext rfl
      (MemLp.toLp_congr (IsTest.hasGrad (U := H m) (c • φ).2).grad_mem
        (((IsTest.hasGrad (U := H m) φ.2).grad_mem).const_smul c) (.of_eq g))))

/-- The values of a test function on the boundary are again a test function. -/
lemma edge {φ : E (m + 1) → ℝ} (h : IsTest univ φ) : IsTest univ fun y : E m => φ (up y 0) := by
  have s : ContDiff ℝ ∞ fun y : E m => up y 0 := by
    rw [contDiff_piLp]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [up_last] using contDiff_const
    · have (y : E m) : up y 0 j.castSucc = y j := by
        rw [← Fin.succAbove_last_apply]; exact place_succAbove _ _ _ _
      simp only [this]
      fun_prop
  refine ⟨h.smooth.comp s, ?_, subset_univ _⟩
  let π : E (m + 1) → E m := fun x => WithLp.toLp 2 fun j => x ((Fin.last m).succAbove j)
  have cπ : Continuous π := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  refine HasCompactSupport.intro (h.compact.isCompact.image cπ) fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport fun k => hy ⟨_, k, by ext j; simp [π, up]⟩

/-- The values on the boundary, for test functions. -/
noncomputable def values [Fact (1 ≤ p)] :
    TestSpace (m + 1) →ₗ[ℝ] Lp ℝ p (volume : Measure (E m)) where
  toFun φ := ((edge φ.2).memLp volume).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dense_restr [Fact (1 ≤ p)] (hp' : p ≠ ⊤) : DenseRange (restr (m := m) (p := p)) := by
  intro u
  obtain ⟨φ, tφ, l⟩ := dense hp' (Sob.hasGrad u)
  refine mem_closure_of_tendsto (f := fun j => restr ⟨φ j, tφ j⟩) (b := atTop) ?_
    (.of_forall fun j => ⟨_, rfl⟩)
  rw [tendsto_subtype_rng]
  have l1 : Tendsto (fun j => ((IsTest.hasGrad (U := H m) (tφ j)).fun_mem (p := p)).toLp _) atTop
      (𝓝 u.1.fst) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact l.fst.congr fun j => eLpNorm_congr_ae ((MemLp.coeFn_toLp _).symm.sub .rfl)
  have l2 : Tendsto (fun j => ((IsTest.hasGrad (U := H m) (tφ j)).grad_mem (p := p)).toLp _) atTop
      (𝓝 u.1.snd) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact l.snd.congr fun j => eLpNorm_congr_ae ((MemLp.coeFn_toLp _).symm.sub .rfl)
  exact ((WithLp.prod_continuous_toLp 1 _ _).tendsto (u.1.fst, u.1.snd)).comp (l1.prodMk_nhds l2)

lemma values_le [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (φ : TestSpace (m + 1)) :
    ‖values (p := p) φ‖ ≤ (ENNReal.ofReal p.toReal ^ (1 / p.toReal)).toReal * ‖restr (p := p) φ‖ := by
  have h := IsTest.hasGrad (U := H m) (p := p) φ.2
  have b := bound (p := p) hp' φ.2
  have ct : ENNReal.ofReal p.toReal ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  have t := ENNReal.toReal_mono (ENNReal.mul_ne_top ct
    (ENNReal.add_ne_top.mpr ⟨h.fun_mem.eLpNorm_ne_top, h.grad_mem.eLpNorm_ne_top⟩)) b
  change _ ≤ ENNReal.toReal (_ * (_ + _)) at t
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_add h.fun_mem.eLpNorm_ne_top h.grad_mem.eLpNorm_ne_top] at t
  rw [Sob.norm_eq]
  change ‖((edge φ.2).memLp volume).toLp _‖ ≤ _ * (‖h.fun_mem.toLp _‖ + ‖h.grad_mem.toLp _‖)
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp]
  exact t

/-- The boundary values `τ`: the continuous extension from the dense space of test functions. -/
noncomputable def τ [Fact (1 ≤ p)] : Sob (H m) p →L[ℝ] Lp ℝ p (volume : Measure (E m)) :=
  (values (m := m) (p := p)).extendOfNorm (restr (m := m) (p := p))

lemma τ_restr [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (φ : TestSpace (m + 1)) :
    τ (restr (p := p) φ) = values φ :=
  LinearMap.extendOfNorm_eq (f := values (m := m) (p := p)) (e := restr (m := m) (p := p))
    (dense_restr hp') ⟨_, values_le hp'⟩ φ

/-- Part (b): the map `τ` exists and is unique. -/
theorem boundary [Fact (1 ≤ p)] (hp' : p ≠ ⊤) :
    (∀ φ (h : IsTest univ φ), (τ (IsTest.hasGrad (U := H m) (p := p) h).toSob : E m → ℝ)
      =ᵐ[volume] fun y => φ (up y 0)) ∧
    ∀ σ : Sob (H m) p →L[ℝ] Lp ℝ p (volume : Measure (E m)),
      (∀ φ (h : IsTest univ φ), (σ (IsTest.hasGrad (U := H m) (p := p) h).toSob : E m → ℝ)
        =ᵐ[volume] fun y => φ (up y 0)) → σ = τ := by
  have a (φ) (h : IsTest univ φ) : (τ (IsTest.hasGrad (U := H m) (p := p) h).toSob : E m → ℝ)
      =ᵐ[volume] fun y => φ (up y 0) := by
    have := τ_restr (p := p) hp' ⟨φ, h⟩
    change τ (IsTest.hasGrad (U := H m) (p := p) h).toSob = _ at this
    rw [this]
    exact ((edge h).memLp volume).coeFn_toLp
  refine ⟨a, fun σ hσ => ?_⟩
  have := (dense_restr (m := m) hp').equalizer σ.continuous (τ (p := p)).continuous
    (funext fun φ => Lp.ext ((hσ φ.1 φ.2).trans (a φ.1 φ.2).symm))
  exact ContinuousLinearMap.coeFn_injective this

/-! ### Step 3: extension by zero -/

lemma integral_place (i : Fin (m + 1)) {F : E (m + 1) → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ y, ∫ t, F (place i y t) := by
  rw [← (place_preserving i).integral_comp (place_embedding i)]
  exact integral_prod _ (((place_preserving i).integrable_comp_emb (place_embedding i)).mpr hF)

/-- Integration by parts on the half-space, for a function with compact support. -/
lemma divergence {v : E (m + 1) → ℝ} (hv : ContDiff ℝ 1 v) (cv : HasCompactSupport v)
    (i : Fin (m + 1)) :
    ∫ x in H m, partial' i v x = if i = Fin.last m then - ∫ y : E m, v (up y 0) else 0 := by
  have cd := continuous_partial hv i
  have kd : HasCompactSupport (partial' i v) :=
    cv.of_isClosed_subset (isClosed_tsupport _) (tsupport_partial v i)
  have int : Integrable ((H m).indicator (partial' i v)) :=
    (cd.integrable_of_hasCompactSupport kd).indicator isOpen_H.measurableSet
  have der (y) : deriv (fun t => v (place i y t)) = fun t => partial' i v (place i y t) :=
    funext fun t => (line_hasDerivAt i hv y t).deriv
  rw [← integral_indicator isOpen_H.measurableSet, integral_place i int]
  split_ifs with hi
  · subst hi
    have a (y : Fin m → ℝ) : ∫ t, (H m).indicator (partial' (Fin.last m) v) (place (Fin.last m) y t) =
        - v (place (Fin.last m) y 0) := by
      rw [← (line_compact (Fin.last m) cv y).integral_Ioi_deriv_eq (line_smooth _ hv y) 0, der,
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have : place (Fin.last m) y t ∈ H m ↔ t ∈ Ioi (0 : ℝ) := by
        change 0 < place (Fin.last m) y t (Fin.last m) ↔ _; rw [place_same]; rfl
      by_cases k : t ∈ Ioi (0 : ℝ)
      · simp only [indicator_of_mem k, indicator_of_mem (this.mpr k)]
      · simp only [indicator_of_notMem k, indicator_of_notMem (mt this.mp k)]
    simp only [a]
    rw [integral_neg]
    congr 1
    exact ((PiLp.volume_preserving_ofLp (Fin m)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding
      fun y => v (place (Fin.last m) y 0)).symm
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    have mem (t : ℝ) : place i y t ∈ H m ↔ 0 < y k := by
      change 0 < place i y t (Fin.last m) ↔ _; rw [← hk, place_succAbove]
    have z : ∫ t, partial' i v (place i y t) = 0 := by
      have c := (line_compact i cv y)
      have s := line_smooth i hv y
      refine integral_eq_zero_of_hasDerivAt_of_integrable (fun t => line_hasDerivAt i hv y t)
        ?_ (s.continuous.integrable_of_hasCompactSupport c)
      rw [← der]
      exact (s.continuous_deriv le_rfl).integrable_of_hasCompactSupport c.deriv
    by_cases h : 0 < y k
    · simpa [indicator_of_mem ((mem _).mpr h)] using z
    · simp [indicator_of_notMem (mt (mem _).mp h)]

/-- The formula of step 3 for all `f` in `W^{1,p}(H)` and all test functions `φ`. -/
lemma formula [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E (m + 1) → ℝ} {g : E (m + 1) → E (m + 1)}
    (h : HasGrad (H m) p f g) {φ : E (m + 1) → ℝ} (hφ : IsTest univ φ) (i : Fin (m + 1)) :
    ∫ x in H m, f x * partial' i φ x = - (∫ x in H m, g x i * φ x) -
      if i = Fin.last m then ∫ y : E m, τ h.toSob y * φ (up y 0) else 0 := by
  obtain ⟨ψ, tψ, l⟩ := dense hp' h
  let G (j) := IsTest.hasGrad (U := H m) (p := p) (tψ j)
  have bv := (boundary (m := m) hp').1
  -- for test functions
  have test (j) : ∫ x in H m, ψ j x * partial' i φ x = - (∫ x in H m, ∇ (ψ j) x i * φ x) -
      if i = Fin.last m then ∫ y : E m, τ (G j).toSob y * φ (up y 0) else 0 := by
    have sψ : ContDiff ℝ 1 (ψ j) := (tψ j).smooth.of_le (by simp)
    have sφ : ContDiff ℝ 1 φ := hφ.smooth.of_le (by simp)
    have e (x) : partial' i (ψ j * φ) x = ψ j x * partial' i φ x + ∇ (ψ j) x i * φ x := by
      rw [grad_apply, partial', fderiv_mul (sψ.differentiable one_ne_zero x)
        (sφ.differentiable one_ne_zero x)]
      simp [partial', mul_comm]
    have d : ∫ x in H m, partial' i (ψ j * φ) x =
        if i = Fin.last m then - ∫ y : E m, (ψ j * φ) (up y 0) else 0 :=
      divergence (sψ.mul sφ) hφ.compact.mul_left i
    have i1 : Integrable (fun x => ψ j x * partial' i φ x) (volume.restrict (H m)) :=
      (((tψ j).smooth.continuous.mul (hφ.pderiv i).smooth.continuous).integrable_of_hasCompactSupport
        (hφ.pderiv i).compact.mul_left).restrict
    have i2 : Integrable (fun x => ∇ (ψ j) x i * φ x) (volume.restrict (H m)) := by
      simp only [grad_apply]
      exact ((((tψ j).pderiv i).smooth.continuous.mul hφ.smooth.continuous).integrable_of_hasCompactSupport
        hφ.compact.mul_left).restrict
    simp only [e] at d
    rw [integral_add i1 i2] at d
    have b : ∫ y : E m, τ (G j).toSob y * φ (up y 0) = ∫ y : E m, (ψ j * φ) (up y 0) :=
      integral_congr_ae ((bv _ (tψ j)).mono fun y hy => by simp only [hy]; rfl)
    rw [b]
    split_ifs at d ⊢ <;> linarith
  -- both sides are continuous
  have l1 := tendsto_integral_mul (fun j => (G j).fun_mem) h.fun_mem
    (fun q => (hφ.pderiv i).memLp (volume.restrict (H m))) l.fst
  have l2 := tendsto_integral_mul (fun j => memLp_apply (G j).grad_mem i) (memLp_apply h.grad_mem i)
    (fun q => hφ.memLp (volume.restrict (H m))) (ψ := φ) <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l.snd (fun _ => zero_le)
        fun j => eLpNorm_apply_le ((G j).grad_mem.sub h.grad_mem).aestronglyMeasurable i
  have ls : Tendsto (fun j => (G j).toSob) atTop (𝓝 h.toSob) := by
    rw [tendsto_subtype_rng]
    have a1 : Tendsto (fun j => (G j).fun_mem.toLp _) atTop (𝓝 (h.fun_mem.toLp f)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact l.fst.congr fun j => eLpNorm_congr_ae
        ((MemLp.coeFn_toLp _).symm.sub (MemLp.coeFn_toLp _).symm)
    have a2 : Tendsto (fun j => (G j).grad_mem.toLp _) atTop (𝓝 (h.grad_mem.toLp g)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact l.snd.congr fun j => eLpNorm_congr_ae
        ((MemLp.coeFn_toLp _).symm.sub (MemLp.coeFn_toLp _).symm)
    exact ((WithLp.prod_continuous_toLp 1 _ _).tendsto (h.fun_mem.toLp f, h.grad_mem.toLp g)).comp
      (a1.prodMk_nhds a2)
  have lτ := ((τ (p := p)).continuous.tendsto h.toSob).comp ls
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at lτ
  have l3 := tendsto_integral_mul (fun j => Lp.memLp (τ (G j).toSob)) (Lp.memLp (τ h.toSob))
    (fun q => (edge hφ).memLp (volume : Measure (E m))) lτ
  have r : Tendsto (fun j => - (∫ x in H m, ∇ (ψ j) x i * φ x) -
      if i = Fin.last m then ∫ y : E m, τ (G j).toSob y * φ (up y 0) else 0) atTop
      (𝓝 (- (∫ x in H m, g x i * φ x) -
        if i = Fin.last m then ∫ y : E m, τ h.toSob y * φ (up y 0) else 0)) := by
    split_ifs
    · exact l2.neg.sub l3
    · exact l2.neg.sub tendsto_const_nhds
  exact tendsto_nhds_unique l1 (r.congr fun j => (test j).symm)

lemma mono {V W : Set (E (m + 1))} (hVW : V ⊆ W) {f : E (m + 1) → ℝ} {g : E (m + 1) → E (m + 1)}
    (h : HasGrad W p f g) : HasGrad V p f g := by
  refine ⟨h.fun_mem.mono_measure (Measure.restrict_mono hVW le_rfl),
    h.grad_mem.mono_measure (Measure.restrict_mono hVW le_rfl), fun i φ hφ => ?_⟩
  have := h.weak i φ (hφ.mono hVW)
  rwa [((hφ.mono hVW).pderiv i).setIntegral, (hφ.mono hVW).setIntegral, ← (hφ.pderiv i).setIntegral,
    ← hφ.setIntegral] at this

/-- The boundary hyperplane has measure zero. -/
lemma null : volume {x : E (m + 1) | x (Fin.last m) = 0} = 0 := by
  have ms : MeasurableSet {x : E (m + 1) | x (Fin.last m) = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [← lintegral_indicator_one ms, lintegral_place (Fin.last m) (measurable_one.indicator ms).aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y => ?_)
  have e : (fun t => {x : E (m + 1) | x (Fin.last m) = 0}.indicator (1 : E (m + 1) → ℝ≥0∞)
      (place (Fin.last m) y t)) = ({0} : Set ℝ).indicator 1 := by
    ext t
    by_cases h : t = 0 <;> simp [indicator, h]
  simp only [e]
  rw [lintegral_indicator_one (measurableSet_singleton 0)]
  simp

/-- Every test function on `ℝ^{n-1}` has the form `φ(·,0)`. -/
lemma lift {χ : E m → ℝ} (hχ : IsTest univ χ) :
    ∃ φ : E (m + 1) → ℝ, IsTest univ φ ∧ ∀ y, φ (up y 0) = χ y := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let π : E (m + 1) → E m := fun x => WithLp.toLp 2 fun j => x ((Fin.last m).succAbove j)
  have sπ : ContDiff ℝ ∞ π := by
    rw [contDiff_piLp]; intro j
    simp only [π]; fun_prop
  have πu (y : E m) (t : ℝ) : π (up y t) = y := by ext j; simp [π, up]
  refine ⟨fun x => χ (π x) * b (x (Fin.last m)), ⟨(hχ.smooth.comp sπ).mul
    (b.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun x : E (m + 1) => x (Fin.last m))), ?_,
    subset_univ _⟩, fun y => ?_⟩
  · refine HasCompactSupport.intro ((hχ.compact.isCompact.prod b.hasCompactSupport.isCompact).image
      (continuous_up (m := m))) fun x hx => ?_
    have e : up (π x) (x (Fin.last m)) = x := place_remove (Fin.last m) x
    by_cases h1 : π x ∈ tsupport χ
    · have : x (Fin.last m) ∉ tsupport b := fun h2 => hx ⟨(π x, x (Fin.last m)), ⟨h1, h2⟩, e⟩
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  · change χ (π (up y 0)) * b (up y 0 (Fin.last m)) = _
    rw [πu, up_last, b.one_of_mem_closedBall (by simp [b]), mul_one]

/-- Part (c): the extension by `0` belongs to `W^{1,p}(ℝⁿ)` exactly if the boundary values are `0`. -/
theorem extension [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {f : E (m + 1) → ℝ} {g : E (m + 1) → E (m + 1)}
    (h : HasGrad (H m) p f g) :
    (∃ g', HasGrad univ p ((H m).indicator f) g') ↔ τ h.toSob = 0 := by
  have mH := isOpen_H (m := m) |>.measurableSet
  have p1 : 1 ≤ p := Fact.out
  have left (φ : E (m + 1) → ℝ) (i) : ∫ x in univ, (H m).indicator f x * partial' i φ x =
      ∫ x in H m, f x * partial' i φ x := by
    rw [Measure.restrict_univ, ← integral_indicator mH]
    exact integral_congr_ae (.of_forall fun x => by by_cases k : x ∈ H m <;> simp [k])
  have right (φ : E (m + 1) → ℝ) (i) : ∫ x in univ, (H m).indicator g x i * φ x =
      ∫ x in H m, g x i * φ x := by
    rw [Measure.restrict_univ, ← integral_indicator mH]
    exact integral_congr_ae (.of_forall fun x => by by_cases k : x ∈ H m <;> simp [k])
  constructor
  · rintro ⟨g', h'⟩
    -- `g'` is `g` on the half-space and `0` below
    let L : Set (E (m + 1)) := {x | x (Fin.last m) < 0}
    have oL : IsOpen L := isOpen_lt (by fun_prop) continuous_const
    have aeH : (H m).indicator f =ᵐ[volume.restrict (H m)] f :=
      (ae_restrict_mem mH).mono fun x hx => indicator_of_mem hx f
    have aeL : (H m).indicator f =ᵐ[volume.restrict L] 0 :=
      (ae_restrict_mem oL.measurableSet).mono fun x hx =>
        indicator_of_notMem (fun k => lt_asymm (show 0 < x (Fin.last m) from k) hx) f
    have up : g' =ᵐ[volume.restrict (H m)] g :=
      ((mono (subset_univ _) h').congr aeH .rfl).unique isOpen_H h
    have low : g' =ᵐ[volume.restrict L] 0 :=
      ((mono (subset_univ _) h').congr aeL .rfl).unique oL
        ⟨.zero, .zero, fun i φ _ => by simp⟩
    have e : g' =ᵐ[volume] (H m).indicator g := by
      have n0 : ∀ᵐ x : E (m + 1), x (Fin.last m) ≠ 0 := by
        rw [ae_iff]; simpa using null (m := m)
      filter_upwards [(ae_restrict_iff' mH).mp up, (ae_restrict_iff' oL.measurableSet).mp low, n0]
        with x a b c
      by_cases k : x ∈ H m
      · rw [a k, indicator_of_mem k]
      · rw [b (lt_of_le_of_ne (not_lt.mp k) c), indicator_of_notMem k]; rfl
    -- so the boundary term vanishes for all test functions
    have z (φ) (hφ : IsTest univ φ) : ∫ y : E m, τ h.toSob y * φ (Trace.up y 0) = 0 := by
      have a := h'.weak (Fin.last m) φ hφ
      have b : ∫ x in univ, g' x (Fin.last m) * φ x = ∫ x in H m, g x (Fin.last m) * φ x := by
        rw [← right, Measure.restrict_univ]
        exact integral_congr_ae (e.mono fun x hx => by simp only [hx])
      rw [left, b, formula hp' h hφ, ite_eq_left rfl] at a
      linarith
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp (τ h.toSob)).locallyIntegrable p1) fun χ s k => ?_
    obtain ⟨φ, hφ, r⟩ := lift ⟨s, k, subset_univ _⟩
    have := z φ hφ
    simp only [r] at this
    simpa [mul_comm] using this
  · intro t
    refine ⟨(H m).indicator g, ?_, ?_, fun i φ hφ => ?_⟩
    · rw [Measure.restrict_univ]
      exact (memLp_indicator_iff_restrict mH.nullMeasurableSet).mpr h.fun_mem
    · rw [Measure.restrict_univ]
      exact (memLp_indicator_iff_restrict mH.nullMeasurableSet).mpr h.grad_mem
    · rw [left, right, formula hp' h hφ, t]
      have : ∫ y : E m, (0 : Lp ℝ p (volume : Measure (E m))) y * φ (up y 0) = 0 :=
        integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ p (volume : Measure (E m))).mono fun y hy => by
          simp only [hy, Pi.zero_apply, zero_mul])
      rw [this]
      simp

/-- ana.sobolev.trace.proof. Let `1 ≤ p < ∞` and `H = {x ∈ ℝⁿ : x_n > 0}` with `n = m + 1 ≥ 2`.
(a) The restrictions of the test functions are dense in `W^{1,p}(H)`. (b) and (c) There is exactly
one continuous linear map `τ : W^{1,p}(H) → L^p(ℝ^{n-1})` with `(τφ)(x') = φ(x',0)` for all test
functions `φ`, and for `f ∈ W^{1,p}(H)` the extension by `0` belongs to `W^{1,p}(ℝⁿ)` if and only
if `τf = 0`. -/
theorem trace (m : ℕ) (_ : 1 ≤ m) [Fact (1 ≤ p)] (hp' : p ≠ ⊤) :
    (∀ f g, HasGrad (H m) p f g → ∃ φ : ℕ → E (m + 1) → ℝ, (∀ j, IsTest univ (φ j)) ∧
      SobTendsto (H m) p φ (fun j => ∇ (φ j)) f g) ∧
    ∃ T : Sob (H m) p →L[ℝ] Lp ℝ p (volume : Measure (E m)),
      (∀ φ (h : IsTest univ φ), (T (IsTest.hasGrad (U := H m) (p := p) h).toSob : E m → ℝ)
        =ᵐ[volume] fun y => φ (up y 0)) ∧
      (∀ σ : Sob (H m) p →L[ℝ] Lp ℝ p (volume : Measure (E m)),
        (∀ φ (h : IsTest univ φ), (σ (IsTest.hasGrad (U := H m) (p := p) h).toSob : E m → ℝ)
          =ᵐ[volume] fun y => φ (up y 0)) → σ = T) ∧
      ∀ f g (h : HasGrad (H m) p f g),
        (∃ g', HasGrad univ p ((H m).indicator f) g') ↔ T h.toSob = 0 :=
  ⟨fun _ _ h => dense hp' h, τ, (boundary hp').1, (boundary hp').2, fun _ _ h => extension hp' h⟩

end Arche.Lessons.SobolevSpaces.Trace
