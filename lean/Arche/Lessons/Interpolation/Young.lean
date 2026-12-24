import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

open MeasureTheory Measure Filter
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.Young

variable {n : ℕ}

/-- Real space of dimension `n` with the Lebesgue measure. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The convolution of the text. -/
def conv (f g : Space n → ℂ) (x : Space n) : ℂ := ∫ y, f y * g (x - y)

/-- The integral of the absolute values. -/
def size (f g : Space n → ℂ) (x : Space n) : ℝ≥0∞ := ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ

variable {f g : Space n → ℂ}

lemma conv_le (x : Space n) : ‖conv f g x‖ₑ ≤ size f g x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp only [size, eNorm_mul]

lemma shifted (hg : AEStronglyMeasurable g volume) (x : Space n) :
    AEStronglyMeasurable (fun y => g (x - y)) volume :=
  hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)

lemma integrand (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun z : Space n × Space n => f z.2 * g (z.1 - z.2))
      (volume.prod volume) :=
  (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant _ _))

lemma absolutely (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {x : Space n} (h : size f g x < ∞) : Integrable (fun y => f y * g (x - y)) volume := by
  refine ⟨hf.mul (shifted hg x), ?_⟩
  simpa only [HasFiniteIntegral, eNorm_mul, size] using h

/-- Step 1. The bound for `r = ∞` at every point. -/
lemma bounded {p q : ℝ≥0∞} (h : p⁻¹ + q⁻¹ = 1) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (x : Space n) :
    size f g x ≤ eLpNorm f p volume * eLpNorm g q volume := by
  have : p.HolderConjugate q := ⟨by simpa using h⟩
  have hn : eLpNorm (fun y => g (x - y)) q volume = eLpNorm g q volume :=
    eLpNorm_comp_measurePreserving hg (measurePreserving_sub_left volume x)
  rw [← hn]
  have := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hf (shifted hg x)
  simpa only [size, eLpNorm_one_eq_lintegral_eNorm (hf.smul (shifted hg x)), Pi.smul_apply', eNorm_smul] using this

/-- Step 2. Hölder's inequality with three factors, for `r < ∞`. -/
lemma three {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (h : 1 / p + 1 / q = 1 + 1 / r)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) (x : Space n) :
    size f g x ^ r ≤ (∫⁻ y, ‖f y‖ₑ ^ p) ^ (r / p - 1) * (∫⁻ y, ‖g y‖ₑ ^ q) ^ (r / q - 1) *
      ∫⁻ y, ‖f y‖ₑ ^ p * ‖g (x - y)‖ₑ ^ q := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have r0 : 0 < r := by linarith
  have pr : 0 ≤ 1 / p - 1 / r := by
    have : 1 / q ≤ 1 := by rw [div_le_one q0]; exact hq
    linarith
  have qr : 0 ≤ 1 / q - 1 / r := by
    have : 1 / p ≤ 1 := by rw [div_le_one p0]; exact hp
    linarith
  let F : Fin 3 → Space n → ℝ≥0∞ :=
    ![fun y => ‖f y‖ₑ ^ p * ‖g (x - y)‖ₑ ^ q, fun y => ‖f y‖ₑ ^ p, fun y => ‖g (x - y)‖ₑ ^ q]
  let a : Fin 3 → ℝ := ![1 / r, 1 / p - 1 / r, 1 / q - 1 / r]
  have split (y : Space n) : ‖f y‖ₑ * ‖g (x - y)‖ₑ = ∏ i, F i y ^ a i := by
    have part (u : ℝ≥0∞) {s : ℝ} (s0 : 0 < s) (hs : 0 ≤ 1 / s - 1 / r) :
        u = (u ^ s) ^ (1 / r) * (u ^ s) ^ (1 / s - 1 / r) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hs, ← ENNReal.rpow_mul]
      rw [show s * (1 / r + (1 / s - 1 / r)) = 1 by field_simp; ring, ENNReal.rpow_one]
    simp only [Fin.prod_univ_three, F, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / r)]
    conv_lhs => rw [part ‖f y‖ₑ p0 pr, part ‖g (x - y)‖ₑ q0 qr]
    ring
  have holder := ENNReal.lintegral_prod_norm_pow_le (μ := (volume : Measure (Space n)))
    Finset.univ (f := F) (p := a)
    (by
      intro i _
      have m1 := hf.eNorm.pow_const p
      have m2 := (shifted hg x).eNorm.pow_const q
      fin_cases i
      · exact m1.mul m2
      · exact m1
      · exact m2)
    (by simp only [Fin.sum_univ_three, a, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; linarith)
    (by
      intro i _
      fin_cases i
      · exact (by positivity : 0 ≤ 1 / r)
      · exact pr
      · exact qr)
  simp only [← split] at holder
  have move : ∫⁻ y, ‖g (x - y)‖ₑ ^ q = ∫⁻ y, ‖g y‖ₑ ^ q :=
    lintegral_sub_left_eq_self (fun y => ‖g y‖ₑ ^ q) x
  simp only [Fin.prod_univ_three, F, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, move] at holder
  refine (ENNReal.rpow_le_rpow holder r0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ r0.le, ENNReal.mul_rpow_of_nonneg _ _ r0.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / r * r = 1 by field_simp, show (1 / p - 1 / r) * r = r / p - 1 by field_simp,
    show (1 / q - 1 / r) * r = r / q - 1 by field_simp, ENNReal.rpow_one]
  ring

/-- The double integral in Step 3, by Tonelli's theorem. -/
lemma double (p q : ℝ) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ p * ‖g (x - y)‖ₑ ^ q =
      (∫⁻ y, ‖f y‖ₑ ^ p) * ∫⁻ y, ‖g y‖ₑ ^ q := by
  have hm : AEMeasurable (fun z : Space n × Space n => ‖f z.2‖ₑ ^ p * ‖g (z.1 - z.2)‖ₑ ^ q)
      (volume.prod volume) :=
    ((hf.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).eNorm.pow_const p).mul
      ((hg.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant _ _)).eNorm.pow_const q)
  rw [lintegral_lintegral_swap hm, ← lintegral_mul_const'' _ (hf.eNorm.pow_const p)]
  refine lintegral_congr fun y => ?_
  have hy : AEMeasurable (fun x => ‖g (x - y)‖ₑ ^ q) volume :=
    (hg.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume y).quasiMeasurePreserving).eNorm.pow_const q
  rw [lintegral_const_mul'' _ hy]
  congr 1
  exact lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ q) y

/-- Step 3. The bound for the integral of the absolute values, for `r < ∞`. -/
lemma finite {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (h : 1 / p + 1 / q = 1 + 1 / r)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (Hf : ∫⁻ y, ‖f y‖ₑ ^ p ≠ ∞) (Hg : ∫⁻ y, ‖g y‖ₑ ^ q ≠ ∞) :
    ∫⁻ x, size f g x ^ r ≤ (∫⁻ y, ‖f y‖ₑ ^ p) ^ (r / p) * (∫⁻ y, ‖g y‖ₑ ^ q) ^ (r / q) := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have r0 : 0 < r := by linarith
  have e1 : 0 ≤ r / p - 1 := by
    have : 1 / q ≤ 1 := by rw [div_le_one q0]; exact hq
    have := mul_le_mul_of_nonneg_left (show 1 / r ≤ 1 / p by linarith) r0.le
    rw [show r * (1 / r) = 1 by field_simp] at this
    rw [show r / p = r * (1 / p) by ring]; linarith
  have e2 : 0 ≤ r / q - 1 := by
    have : 1 / p ≤ 1 := by rw [div_le_one p0]; exact hp
    have := mul_le_mul_of_nonneg_left (show 1 / r ≤ 1 / q by linarith) r0.le
    rw [show r * (1 / r) = 1 by field_simp] at this
    rw [show r / q = r * (1 / q) by ring]; linarith
  have join (u : ℝ≥0∞) {e : ℝ} (he : 0 ≤ e - 1) : u ^ (e - 1) * u = u ^ e := by
    conv_lhs => rw [← ENNReal.rpow_one u, ← ENNReal.rpow_mul, one_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ he zero_le_one]
    simp
  refine (lintegral_mono fun x => three hp hq hr h hf hg x).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg e1 Hf)
    (ENNReal.rpow_ne_top_of_nonneg e2 Hg)), double p q hf hg, ← join _ e1, ← join _ e2]
  ring

lemma norm_pow {p : ℝ≥0∞} (h0 : p ≠ 0) (ht : p ≠ ∞) {f : Space n → ℂ}
    (hf : AEStronglyMeasurable f volume) (s : ℝ) :
    (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (s / p.toReal) = eLpNorm f p volume ^ s := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht hf, ← ENNReal.rpow_mul]
  congr 1; ring

/-- ana.interpolation.young.proof. Young's inequality for all exponents from one to infinity,
with convergence almost everywhere, and at every point if `r = ∞`. -/
theorem certificate {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : p⁻¹ + q⁻¹ = 1 + r⁻¹) (Hf : MemLp f p volume) (Hg : MemLp g q volume) :
    (∀ᵐ x, Integrable (fun y => f y * g (x - y)) volume) ∧
    MemLp (conv f g) r volume ∧
    eLpNorm (conv f g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume ∧
    (r = ∞ → ∀ x, Integrable (fun y => f y * g (x - y)) volume ∧
      ‖conv f g x‖ₑ ≤ eLpNorm f p volume * eLpNorm g q volume) := by
  have hf := And.intro Hf.aestronglyMeasurable Hf.eLpNorm_lt_top
  have hg := And.intro Hg.aestronglyMeasurable Hg.eLpNorm_lt_top
  have r0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have fin : eLpNorm f p volume * eLpNorm g q volume < ∞ := ENNReal.mul_lt_top hf.2 hg.2
  have meas : AEStronglyMeasurable (conv f g) volume := (integrand hf.1 hg.1).integral_prod_right'
  suffices H : (∀ᵐ x, Integrable (fun y => f y * g (x - y)) volume) ∧
      eLpNorm (conv f g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume ∧
      (r = ∞ → ∀ x, Integrable (fun y => f y * g (x - y)) volume ∧
        ‖conv f g x‖ₑ ≤ eLpNorm f p volume * eLpNorm g q volume) from
    ⟨H.1, (memLp_iff_eLpNorm_of_ne_zero r0).mpr (H.2.1.trans_lt fin), H.2⟩
  by_cases rt : r = ∞
  · subst rt
    have b := bounded (by simpa using h) hf.1 hg.1
    have all (x : Space n) : Integrable (fun y => f y * g (x - y)) volume ∧
        ‖conv f g x‖ₑ ≤ eLpNorm f p volume * eLpNorm g q volume :=
      ⟨absolutely hf.1 hg.1 ((b x).trans_lt fin), (conv_le x).trans (b x)⟩
    refine ⟨.of_forall fun x => (all x).1, ?_, fun _ => all⟩
    rw [eLpNorm_exponent_top meas]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x => (all x).2)
  · have p0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have q0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have ri : 0 < r⁻¹ := ENNReal.inv_pos.mpr rt
    have big : 1 < 1 + r⁻¹ := ENNReal.lt_add_right ENNReal.one_ne_top ri.ne'
    have pt : p ≠ ∞ := by
      rintro rfl
      rw [ENNReal.inv_top, zero_add] at h
      exact absurd (h ▸ ENNReal.inv_le_one.mpr hq) big.not_ge
    have qt : q ≠ ∞ := by
      rintro rfl
      rw [ENNReal.inv_top, add_zero] at h
      exact absurd (h ▸ ENNReal.inv_le_one.mpr hp) big.not_ge
    have h' : 1 / p.toReal + 1 / q.toReal = 1 + 1 / r.toReal := by
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (by simpa) (by simpa), ENNReal.toReal_add (by simp) (by simpa)] at this
      simpa [one_div] using this
    have one {s : ℝ≥0∞} (hs : 1 ≤ s) (st : s ≠ ∞) : 1 ≤ s.toReal := by
      simpa using ENNReal.toReal_mono st hs
    have rp : 0 < r.toReal := by linarith [one hr rt]
    have Hf := (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top p0 pt hf.2).ne
    have Hg := (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top q0 qt hg.2).ne
    have key := finite (one hp pt) (one hq qt) (one hr rt) h' hf.1 hg.1 Hf Hg
    rw [norm_pow p0 pt hf.1, norm_pow q0 qt hg.1, ← ENNReal.mul_rpow_of_nonneg _ _ rp.le] at key
    have ms : AEMeasurable (size f g) volume := by
      have := (integrand hf.1 hg.1).eNorm.lintegral_prod_right'
      simp only [eNorm_mul] at this
      exact this
    refine ⟨?_, ?_, fun e => absurd e rt⟩
    · have := ae_lt_top' (ms.pow_const r.toReal)
        (key.trans_lt (ENNReal.rpow_lt_top_of_nonneg rp.le fin.ne)).ne
      filter_upwards [this] with x hx
      exact absolutely hf.1 hg.1 ((ENNReal.rpow_lt_top_iff_of_pos rp).mp hx)
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal r0 rt meas, one_div,
        ENNReal.rpow_inv_le_iff rp]
      exact (lintegral_mono fun x => ENNReal.rpow_le_rpow (conv_le x) rp.le).trans key

end Arche.Lessons.Interpolation.Young

