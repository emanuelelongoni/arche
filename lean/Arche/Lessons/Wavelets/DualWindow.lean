import Arche.Lessons.Wavelets.BalianLow
import Arche.Lessons.Wavelets.DualSection

/-! Steps 1 and 2 of `ana.wavelets.balian-low-frames.proof`: the dual window is as well
concentrated as the window, in time and in frequency. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate ENNReal

namespace Arche.Lessons.Wavelets.DualWindow

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.Uncertainty
open Arche.Lessons.Wavelets.BalianLowBox Arche.Lessons.Wavelets.Frames
open Arche.Lessons.Wavelets.ZakIsometry Arche.Lessons.Wavelets.Zak Arche.Lessons.Wavelets.ZakFrames

/-! ### Step 1 -/

/-- `∫_0^1 Σ_k k²|f(x+k)|² dx`. -/
def disc (f : ℝ → ℂ) : ℝ≥0∞ := ∑' k : ℤ, ∫⁻ x, ‖(k:ℂ) * f (x + k)‖ₑ^2 ∂J

lemma shift_meas {f : ℝ → ℂ} (hf : MemLp f 2 volume) (k : ℤ) :
    AEStronglyMeasurable (fun x => f (x + k)) J :=
  hf.aestronglyMeasurable.comp_quasiMeasurePreserving (ac_add k)

lemma disc_eq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    disc f = ∫⁻ x, ∑' k : ℤ, ‖(k:ℂ) * f (x + k)‖ₑ^2 ∂J :=
  (lintegral_tsum fun k => ((shift_meas hf k).const_mul _).eNorm.pow_const 2).symm

/-- `k²` is at most a multiple of `(x+k)²+1` for `0 ≤ x ≤ 1`, and conversely. -/
lemma compare {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (k : ℤ) (c : ℂ) :
    ‖(k:ℂ) * c‖ₑ^2 ≤ 4 * (‖((x + k : ℝ) : ℂ) * c‖ₑ^2 + ‖c‖ₑ^2) ∧
    ‖((x + k : ℝ) : ℂ) * c‖ₑ^2 ≤ 4 * (‖(k:ℂ) * c‖ₑ^2 + ‖c‖ₑ^2) := by
  have b : ‖(x:ℂ) * c‖ₑ^2 ≤ ‖c‖ₑ^2 := by
    gcongr
    rw [eNorm_le_iff_norm_le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  constructor
  · have h := enorm_two (((x + k : ℝ) : ℂ) * c) ((x:ℂ) * c)
    rw [show ((x + k : ℝ) : ℂ) * c - x * c = k * c by push_cast; ring] at h
    exact h.trans (by gcongr)
  · have h := enorm_two ((k:ℂ) * c) (-((x:ℂ) * c))
    rw [show (k:ℂ) * c - -(x * c) = ((x + k : ℝ) : ℂ) * c by push_cast; ring, eNorm_neg] at h
    exact h.trans (by gcongr)

lemma sum_const (u : ℤ → ℝ → ℝ≥0∞) (v : ℤ → ℝ → ℝ≥0∞) (hv : ∀ k, AEMeasurable (v k) J) :
    ∑' k, ∫⁻ x, 4 * (u k x + v k x) ∂J = 4 * ((∑' k, ∫⁻ x, u k x ∂J) + ∑' k, ∫⁻ x, v k x ∂J) := by
  rw [← tsum_add, ← ENNReal.tsum_mul_left]
  congr 1; funext k
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right' _ (hv k)]

lemma disc_finite {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hx : MemLp (fun x : ℝ => (x:ℂ) * f x) 2 volume) : disc f ≠ ⊤ := by
  have le : disc f ≤ 4 * ((∫⁻ y : ℝ, ‖(y:ℂ) * f y‖ₑ^2) + ∫⁻ y, ‖f y‖ₑ^2) := by
    rw [tile (φ := fun y : ℝ => ‖(y:ℂ) * f y‖ₑ^2), tile (φ := fun y => ‖f y‖ₑ^2),
      ← sum_const _ _ fun k => (shift_meas hf k).eNorm.pow_const 2]
    refine tsum_le_tsum fun k => lintegral_mono_ae ?_
    filter_upwards [DualSection.mem_Ioc_J] with x h using (compare h k _).1
  refine ne_top_of_le_ne_top ?_ le
  rw [← enorm_sq hx, ← enorm_sq hf]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top eNorm_ne_top, ENNReal.pow_ne_top eNorm_ne_top⟩)

lemma memLp_of_disc {f : ℝ → ℂ} (hf : MemLp f 2 volume) (h : disc f ≠ ⊤) :
    MemLp (fun x : ℝ => (x:ℂ) * f x) 2 volume := by
  refine memLp_of_lintegral (Complex.continuous_ofReal.aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  have le : ∫⁻ y : ℝ, ‖(y:ℂ) * f y‖ₑ^2 ≤ 4 * (disc f + ∫⁻ y, ‖f y‖ₑ^2) := by
    rw [tile (φ := fun y : ℝ => ‖(y:ℂ) * f y‖ₑ^2), tile (φ := fun y => ‖f y‖ₑ^2), disc,
      ← sum_const _ _ fun k => (shift_meas hf k).eNorm.pow_const 2]
    refine tsum_le_tsum fun k => lintegral_mono_ae ?_
    filter_upwards [DualSection.mem_Ioc_J] with x h using (compare h k _).2
  refine ne_top_of_le_ne_top ?_ le
  rw [← enorm_sq hf]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨h, ENNReal.pow_ne_top eNorm_ne_top⟩)

lemma ae_sections {P : ℝ × ℝ → Prop} (h : ∀ᵐ r ∂Q, P r) : ∀ᵐ x ∂J, ∀ᵐ ξ ∂J, P (x, ξ) := by
  rw [Q_prod] at h; exact Measure.ae_ae_of_ae_prod h

/-- Step 1. The estimate holds for almost every `x`; integrate it. -/
theorem time {g : ℝ → ℂ} (hg : MemLp g 2 volume) {A B : ℝ} (h : IsFrame ℂ (vec hg) A B)
    {t : ℝ → ℂ} (ht : MemLp t 2 volume) (e : Z (ht.toLp t) =ᵐ[Q] fun r => 1 / conj (G hg r))
    (hx : MemLp (fun x : ℝ => (x:ℂ) * g x) 2 volume) :
    MemLp (fun x : ℝ => (x:ℂ) * t x) 2 volume := by
  refine memLp_of_disc ht ?_
  have fin := disc_finite hg hx
  have m (k : ℤ) : AEMeasurable (fun x => ‖(k:ℂ) * g (x + k)‖ₑ^2) J :=
    ((shift_meas hg k).const_mul _).eNorm.pow_const 2
  have low : ∀ᵐ x ∂J, ∀ᵐ ξ ∂J, A ≤ ‖G hg (x, ξ)‖^2 :=
    ae_sections ((bounds_of hg h).mono fun _ h => h.1)
  have inv : ∀ᵐ x ∂J, ∀ᵐ ξ ∂J, Z (ht.toLp t) (x, ξ) = 1 / conj (G hg (x, ξ)) :=
    ae_sections (P := fun r => Z (ht.toLp t) r = 1 / conj (G hg r)) e
  have key : disc t ≤ ENNReal.ofReal (A⁻¹^2) * disc g := by
    rw [disc_eq ht, disc_eq hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have f := fin
    rw [disc_eq hg] at f
    have mt : AEMeasurable (fun x => ∑' k : ℤ, ‖(k:ℂ) * g (x + k)‖ₑ^2) J := by fun_prop
    apply lintegral_mono_ae
    filter_upwards [low, inv, sections (G hg), values hg, values ht,
      ae_lt_top' mt f] with x h1 h2 h3 h4 h5 h6
    have r := DualSection.estimate h3 h.pos h1 h2
    simp only [h4, h5] at r
    exact r h6.ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) key

/-! ### Step 2 -/

/-- `(m,n) ↦ (-n,m)`. -/
def turn : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (-q.2, q.1)
  invFun q := (q.2, -q.1)
  left_inv q := by simp
  right_inv q := by simp

/-- The transform of `g_{m,n}` is `(ĝ)_{-n,m}`. -/
lemma F_vec {g : ℝ → ℂ} (hg : MemLp g 2 volume) (q : ℤ × ℤ) :
    F (vec hg q) = vec (hat_memLp hg) (turn q) := by
  have e1 : vec hg q = W (wave (-(-q.1 : ℝ))) (wave_cont _) (wave_norm _) (-q.2 : ℝ) (hg.toLp g) := by
    apply Lp.ext
    filter_upwards [(gab_memLp hg q).coeFn_toLp,
      W_ae (wave (-(-q.1 : ℝ))) (wave_cont _) (wave_norm _) (-q.2 : ℝ) (hg.toLp g),
      (measurePreserving_add_right volume (-q.2 : ℝ)).quasiMeasurePreserving.ae hg.coeFn_toLp]
      with x h1 h2 h3
    rw [show vec hg q x = _ from h1, h2, h3, gab, wave, Real.fourierChar_apply, ← sub_eq_add_neg]
    congr 2; push_cast; ring
  rw [e1, F_W]
  apply Lp.ext
  filter_upwards [(gab_memLp (hat_memLp hg) (turn q)).coeFn_toLp,
    W_ae (fun ξ => wave (-q.2 : ℝ) (ξ + (-q.1 : ℝ))) ((wave_cont _).comp (by fun_prop))
      (fun _ => wave_norm _ _) (-q.1 : ℝ) (F (hg.toLp g))] with ξ h1 h2
  rw [show vec (hat_memLp hg) (turn q) ξ = _ from h1, h2, gab, wave, Real.fourierChar_apply,
    ← sub_eq_add_neg, hat_def]
  congr 1
  have e := w_int (-q.2) (-q.1) ξ
  rw [w, w] at e
  simp only [turn, Equiv.coe_fn_mk]
  rw [← e]
  congr 1; push_cast; ring

lemma F_surj (y : L2) : ∃ x, F x = y := F_bij.2 y

/-- The shifts of `ĝ` are a frame with the same bounds. -/
lemma hat_frame {g : ℝ → ℂ} (hg : MemLp g 2 volume) {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) :
    IsFrame ℂ (vec (hat_memLp hg)) A B := by
  have e (x : L2) (q : ℤ × ℤ) : ‖inner ℂ (vec (hat_memLp hg) (turn q)) (F x)‖^2 =
      ‖inner ℂ (vec hg q) x‖^2 := by rw [← F_vec, F_inner]
  have t (x : L2) : ∑' q, ‖inner ℂ (vec (hat_memLp hg) q) (F x)‖^2 =
      ∑' q, ‖inner ℂ (vec hg q) x‖^2 := by
    rw [← turn.tsum_eq]; exact tsum_congr (e x)
  refine ⟨h.pos, h.le, fun y => ?_, fun y => ?_, fun y => ?_⟩ <;> obtain ⟨x, rfl⟩ := F_surj y
  · rw [← turn.summable_iff]; exact (h.summable x).congr fun q => (e x q).symm
  · rw [t, F_norm]; exact h.lower x
  · rw [t, F_norm]; exact h.upper x

/-- The frame operator of the `(ĝ)_{m,n}` is `F S F⁻¹`. -/
lemma hat_S {g : ℝ → ℂ} (hg : MemLp g 2 volume) {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) (x : L2) :
    S (hat_frame hg h) (F x) = F (S h x) := by
  have s1 := turn.hasSum_iff.mpr (S_sum (hat_frame hg h) (F x))
  have s2 := (S_sum h x).mapL F
  refine s1.unique (s2.congr_fun fun q => ?_)
  simp only [Function.comp_apply]
  rw [← F_vec, F_inner, map_smul]

lemma vec_zero {g : ℝ → ℂ} (hg : MemLp g 2 volume) : vec hg 0 = hg.toLp g := by
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x => by simp [gab]

lemma hat_toLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) : (hat_memLp hf).toLp _ = F (hf.toLp f) := by
  simp only [hat_def]; exact Lp.toLp_coeFn _ _

/-- Step 2. The transform of the dual window is the dual window of the transform. -/
theorem frequency {g : ℝ → ℂ} (hg : MemLp g 2 volume) {A B : ℝ} (h : IsFrame ℂ (vec hg) A B)
    {t : ℝ → ℂ} (ht : MemLp t 2 volume) (e : Z (ht.toLp t) =ᵐ[Q] fun r => 1 / conj (G hg r))
    (hx : MemLp (fun ξ : ℝ => (ξ:ℂ) * hat hg ξ) 2 volume) :
    MemLp (fun ξ : ℝ => (ξ:ℂ) * hat ht ξ) 2 volume := by
  have h' := hat_frame hg h
  -- `S⁻¹` sends `ĝ` to the transform of the dual window
  have s1 : S h' ((hat_memLp ht).toLp _) = (hat_memLp hg).toLp _ := by
    rw [hat_toLp, hat_S hg h, hat_toLp, ← vec_zero ht, dual_window hg h ht e, vec_zero]
  -- it is the window of the dual frame
  let u : L2 := Z.symm ((inv_mem (hat_memLp hg) h').toLp _)
  have eu : Z ((Lp.memLp u).toLp u) =ᵐ[Q] fun r => 1 / conj (G (hat_memLp hg) r) := by
    rw [Lp.toLp_coeFn, LinearIsometryEquiv.apply_symm_apply]
    exact (inv_mem (hat_memLp hg) h').coeFn_toLp
  have s2 : S h' u = (hat_memLp hg).toLp _ := by
    have := dual_window (hat_memLp hg) h' (Lp.memLp u) eu 0
    rwa [vec_zero, vec_zero, Lp.toLp_coeFn] at this
  have same : (hat_memLp ht).toLp _ = u := (S_bij h').1 (s1.trans s2.symm)
  refine time (hat_memLp hg) h' (hat_memLp ht) ?_ hx
  rw [same]
  rwa [Lp.toLp_coeFn] at eu

end
end Arche.Lessons.Wavelets.DualWindow
