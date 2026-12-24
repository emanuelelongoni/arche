import Arche.Lessons.Transform.Rules
import Arche.Lessons.Wavelets.Derivative

open MeasureTheory Filter Real Set
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.Uncertainty

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative

/-! ### Step 1. Shifts of the function and of the transform -/

lemma unit_mul {c : ℝ → ℂ} (hc : Continuous c) (h1 : ∀ x, ‖c x‖ = 1) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) : MemLp (fun x => c x * f x) 2 volume :=
  hf.of_le (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, h1, one_mul])

/-- Multiplication by a continuous function of absolute value one. -/
def M (c : ℝ → ℂ) (hc : Continuous c) (h1 : ∀ x, ‖c x‖ = 1) : L2 →ₗᵢ[ℂ] L2 where
  toFun u := (unit_mul hc h1 (Lp.memLp u)).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(unit_mul hc h1 (Lp.memLp (u+v))).coeFn_toLp,
      (unit_mul hc h1 (Lp.memLp u)).coeFn_toLp, (unit_mul hc h1 (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((unit_mul hc h1 (Lp.memLp u)).toLp _)
        ((unit_mul hc h1 (Lp.memLp v)).toLp _)] with x e1 e2 e3 e4 e5
    rw [e1, e5, Pi.add_apply, e2, e3, e4, Pi.add_apply, mul_add]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [(unit_mul hc h1 (Lp.memLp (r • u))).coeFn_toLp,
      (unit_mul hc h1 (Lp.memLp u)).coeFn_toLp, Lp.coeFn_smul r u,
      Lp.coeFn_smul r ((unit_mul hc h1 (Lp.memLp u)).toLp _)] with x e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e4, Pi.smul_apply, e2, e3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' u := by
    change ‖(unit_mul hc h1 (Lp.memLp u)).toLp _‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_toLp, sq_norm]
    simp only [norm_mul, h1, one_mul]

/-- `u(x)` becomes `c(x) u(x+a)`. -/
def W (c : ℝ → ℂ) (hc : Continuous c) (h1 : ∀ x, ‖c x‖ = 1) (a : ℝ) : L2 →ₗᵢ[ℂ] L2 :=
  (M c hc h1).comp (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume a))

lemma W_ae (c : ℝ → ℂ) (hc : Continuous c) (h1 : ∀ x, ‖c x‖ = 1) (a : ℝ) (u : L2) :
    ⇑(W c hc h1 a u) =ᵐ[volume] fun x => c x * u (x+a) := by
  have e1 := (unit_mul hc h1 (Lp.memLp (Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_add_right volume a) u))).coeFn_toLp
  have e2 := Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)
  filter_upwards [e1, e2] with x h1 h2
  exact h1.trans (congrArg (c x * ·) h2)

def wave (b x : ℝ) : ℂ := (𝐞 (b * x) : ℂ)

lemma wave_cont (b : ℝ) : Continuous (wave b) := by unfold wave; fun_prop
lemma wave_norm (b x : ℝ) : ‖wave b x‖ = 1 := by simp [wave]

/-- On `L¹ ∩ L²` this is the rule for shifts; the general case follows by continuity. -/
lemma F_W (a b : ℝ) (u : L2) :
    F (W (wave (-b)) (wave_cont _) (wave_norm _) a u) =
      W (fun ξ => wave a (ξ+b)) ((wave_cont a).comp (by fun_prop)) (fun _ => wave_norm _ _) b (F u) := by
  refine congrFun (schwartz_dense.equalizer (F.continuous.comp (LinearIsometry.continuous _))
    ((LinearIsometry.continuous _).comp F.continuous) (funext fun g => ?_)) u
  simp only [Function.comp_apply, F_schwartz]
  have g2 : MemLp g 2 volume := g.memLp 2 (by norm_num) volume
  have gs : MemLp (fun x => g (x+a)) 2 volume :=
    g2.comp_measurePreserving (measurePreserving_add_right volume a)
  have i : Integrable (fun x => wave (-b) x * g (x+a)) := by
    refine (g.integrable.comp_add_right a).norm.mono' ((wave_cont _).aestronglyMeasurable.mul
      gs.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, wave_norm, one_mul]
  have e : W (wave (-b)) (wave_cont _) (wave_norm _) a (g.toLp 2 volume) =
      (unit_mul (wave_cont (-b)) (wave_norm _) gs).toLp _ := by
    apply Lp.ext
    filter_upwards [W_ae (wave (-b)) (wave_cont _) (wave_norm _) a (g.toLp 2 volume),
      (unit_mul (wave_cont (-b)) (wave_norm _) gs).coeFn_toLp,
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae
        (g.coeFn_toLp (p := 2) (by norm_num) volume)] with x h1 h2 h3
    rw [h1, h2, h3]
  apply Lp.ext
  rw [e]
  filter_upwards [F_int i (unit_mul (wave_cont (-b)) (wave_norm _) gs),
    W_ae (fun ξ => wave a (ξ+b)) ((wave_cont a).comp (by fun_prop)) (fun _ => wave_norm _ _) b
      ((𝓕 g).toLp 2 volume),
    (measurePreserving_add_right volume b).quasiMeasurePreserving.ae
      ((𝓕 g).coeFn_toLp (p := 2) (by norm_num) volume)] with ξ h1 h2 h3
  rw [h1, h2, h3]
  have r1 := (Transform.Rules.changes (fun x => g (x+a)) (-b) 1 ξ one_pos).2.1
  have r2 := (Transform.Rules.changes g (-a) 1 (ξ+b) one_pos).1
  simp only [Circle.smul_def, smul_eq_mul, sub_neg_eq_add, neg_mul, neg_neg] at r1 r2
  simp only [wave, neg_mul]
  rw [r1, r2]
  rfl

/-- The function `h` of step 1. -/
def move (a b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := wave (-b) x * f (x+a)

lemma move_memLp (a b : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp (move a b f) 2 volume :=
  unit_mul (wave_cont _) (wave_norm _)
    (hf.comp_measurePreserving (measurePreserving_add_right volume a))

lemma move_norm (a b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ‖move a b f x‖ = ‖f (x+a)‖ := by
  rw [move, norm_mul, wave_norm, one_mul]

lemma move_hat (a b : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ ξ, ‖hat (move_memLp a b hf) ξ‖ = ‖hat hf (ξ+b)‖ := by
  have e : (move_memLp a b hf).toLp _ = W (wave (-b)) (wave_cont _) (wave_norm _) a (hf.toLp f) := by
    apply Lp.ext
    filter_upwards [W_ae (wave (-b)) (wave_cont _) (wave_norm _) a (hf.toLp f),
      (move_memLp a b hf).coeFn_toLp,
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hf.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, move]
  simp only [hat_def]
  rw [e, F_W]
  filter_upwards [W_ae (fun ξ => wave a (ξ+b)) ((wave_cont a).comp (by fun_prop))
    (fun _ => wave_norm _ _) b (F (hf.toLp f))] with ξ h
  rw [h, norm_mul, wave_norm, one_mul]

/-! ### Step 2. Integration by parts -/

/-- `r(|f(r)|²+|f(-r)|²)` is small for arbitrarily large `r`, since `1/r` is not integrable. -/
lemma boundary {f : ℝ → ℂ} (h : Integrable fun x => ‖f x‖^2) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ r in atTop, r * (‖f r‖^2 + ‖f (-r)‖^2) ≤ ε := by
  intro hn
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hn.and (eventually_gt_atTop (0:ℝ)))
  apply not_integrableOn_Ioi_inv (a := R)
  have i : Integrable fun r => ε⁻¹ * (‖f r‖^2 + ‖f (-r)‖^2) := (h.add h.comp_neg).const_mul _
  refine i.integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  obtain ⟨h1, h2⟩ := hR r hr.le
  rw [not_le] at h1
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2), inv_le_iff_one_le_mul₀ h2]
  rw [show ε⁻¹ * (‖f r‖^2 + ‖f (-r)‖^2) * r = ε⁻¹ * (r * (‖f r‖^2 + ‖f (-r)‖^2)) by ring]
  calc (1:ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ he.ne').symm
    _ ≤ _ := by gcongr

/-- Integration by parts for `x|f(x)|²`: the integral of `|f|²` is `-2 Re ∫ x f k̄`. -/
lemma parts {f k : ℝ → ℂ} (p : Primitive f k) (hf : MemLp f 2 volume)
    (hx : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 volume) (hk : MemLp k 2 volume) :
    (∫ x, ‖f x‖^2) = -2 * (∫ x : ℝ, (x : ℂ) * f x * conj (k x)).re := by
  have i0 : Integrable fun x => ‖f x‖^2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have i1 : Integrable fun x : ℝ => (x : ℂ) * f x * conj (k x) := hx.integrable_mul hk.star
  have i2 : Integrable fun x : ℝ => ((x : ℂ) * f x * conj (k x)).re :=
    Complex.reCLM.integrable_comp i1
  let D : ℝ → ℝ := fun x => ‖f x‖^2 + 2 * ((x : ℂ) * f x * conj (k x)).re
  have iD : Integrable D := i0.add (i2.const_mul 2)
  let B : ℝ → ℝ := fun r => r * (‖f r‖^2 + ‖f (-r)‖^2)
  have id : Primitive (fun x : ℝ => (x : ℂ)) (fun _ => 1) :=
    primitive_of_deriv (fun x => Complex.ofRealCLM.hasDerivAt) continuous_const
  have cross (x : ℝ) : (1 : ℂ) * (f x * conj (f x)) +
      (x : ℂ) * (k x * conj (f x) + f x * conj (k x)) = (D x : ℂ) := by
    have h := Complex.add_conj ((x : ℂ) * f x * conj (k x))
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj] at h
    simp only [D, Complex.ofReal_add]
    rw [← h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    ring
  have ibp (r : ℝ) (hr : 0 ≤ r) : B r = ∫ x in (-r)..r, D x := by
    have h := (id.mul (p.mul p.star)).2 (-r) r (by linarith)
    simp only [cross] at h
    rw [intervalIntegral.integral_ofReal] at h
    apply Complex.ofReal_injective
    rw [← h]
    simp only [B, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have lim : Tendsto B atTop (𝓝 (∫ x, D x)) := by
    refine (intervalIntegral_tendsto_integral iD tendsto_neg_atTop_atBot tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr using (ibp r hr).symm
  have zero : (∫ x, D x) = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε he => ?_
      rw [zero_add]
      exact le_of_tendsto_of_frequently lim (boundary i0 he)
    · refine ge_of_tendsto lim ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
      positivity
  have e : (∫ x, D x) = (∫ x, ‖f x‖^2) + 2 * (∫ x : ℝ, (x : ℂ) * f x * conj (k x)).re := by
    simp only [D]
    rw [integral_add i0 (i2.const_mul 2), integral_const_mul]
    congr 2
    exact integral_re i1
  linarith

/-- The inequality of Cauchy and Schwarz. -/
lemma cauchy {p k : ℝ → ℂ} (hp : MemLp p 2 volume) (hk : MemLp k 2 volume) :
    ‖∫ x, p x * conj (k x)‖ ≤ √(∫ x, ‖p x‖^2) * √(∫ x, ‖k x‖^2) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (hk.toLp k) (hp.toLp p)
  rw [L2.inner_def, mul_comm] at h
  rw [← sq_norm_toLp hp, ← sq_norm_toLp hk, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  refine le_of_eq_of_le (congrArg norm (integral_congr_ae ?_)) h
  filter_upwards [hp.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]

lemma centred {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hx : (∫⁻ x : ℝ, ENNReal.ofReal (x^2 * ‖f x‖^2)) < ⊤)
    (hy : (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ^2 * ‖hat hf ξ‖^2)) < ⊤) :
    (∫ x, ‖f x‖^2) ≤ 4 * π * √(∫ x : ℝ, x^2 * ‖f x‖^2) * √(∫ ξ : ℝ, ξ^2 * ‖hat hf ξ‖^2) := by
  obtain ⟨f₀, k, _, ae, k2, inc, nk, _⟩ := derivative f hf hy
  have p : Primitive f₀ k := ⟨k2.locallyIntegrable (by norm_num), inc⟩
  have x2 : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 volume := by
    simpa using (memLp_mul_iff hf.aestronglyMeasurable 0).mpr (by simpa using hx)
  have x2' : MemLp (fun x : ℝ => (x : ℂ) * f₀ x) 2 volume :=
    x2.ae_eq (by filter_upwards [ae] with x h; rw [h])
  have h1 := parts p (hf.ae_eq ae.symm) x2' k2
  have h2 := cauchy x2' k2
  have e1 : (∫ x, ‖f₀ x‖^2) = ∫ x, ‖f x‖^2 :=
    integral_congr_ae (by filter_upwards [ae] with x h; rw [h])
  have e2 : (∫ x : ℝ, ‖(x : ℂ) * f₀ x‖^2) = ∫ x : ℝ, x^2 * ‖f x‖^2 :=
    integral_congr_ae (by
      filter_upwards [ae] with x h
      rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  rw [e2, nk, Real.sqrt_mul (by positivity), show 4 * π^2 = (2*π)^2 by ring,
    Real.sqrt_sq (by positivity)] at h2
  have h3 := neg_le_of_abs_le (Complex.abs_re_le_norm (∫ x : ℝ, (x : ℂ) * f₀ x * conj (k x)))
  rw [← e1, h1]
  linarith

theorem inequality {f : ℝ → ℂ} (hf : MemLp f 2 volume) (a b : ℝ)
    (hx : (∫⁻ x : ℝ, ENNReal.ofReal ((x-a)^2 * ‖f x‖^2)) < ⊤)
    (hy : (∫⁻ ξ : ℝ, ENNReal.ofReal ((ξ-b)^2 * ‖hat hf ξ‖^2)) < ⊤) :
    (∫ x, ‖f x‖^2) ≤
      4 * π * √(∫ x : ℝ, (x-a)^2 * ‖f x‖^2) * √(∫ ξ : ℝ, (ξ-b)^2 * ‖hat hf ξ‖^2) := by
  have h2 := move_memLp a b hf
  have ae := move_hat a b hf
  have m1 (x : ℝ) : x^2 * ‖move a b f x‖^2 = ((x+a)-a)^2 * ‖f (x+a)‖^2 := by
    rw [move_norm, add_sub_cancel_right]
  have m2 : ∀ᵐ ξ : ℝ, ξ^2 * ‖hat h2 ξ‖^2 = ((ξ+b)-b)^2 * ‖hat hf (ξ+b)‖^2 := by
    filter_upwards [ae] with ξ h
    rw [h, add_sub_cancel_right]
  have h := centred h2 (by
    simp only [m1]
    rwa [lintegral_add_right_eq_self (fun x => ENNReal.ofReal ((x-a)^2 * ‖f x‖^2)) a]) (by
    rw [lintegral_congr_ae (by filter_upwards [m2] with ξ h; rw [h])]
    rwa [lintegral_add_right_eq_self (fun x => ENNReal.ofReal ((x-b)^2 * ‖hat hf x‖^2)) b])
  rw [integral_congr_ae (Eventually.of_forall m1), integral_congr_ae m2] at h
  simp only [move_norm] at h
  rwa [ integral_add_right_eq_self (fun x => ‖f x‖^2) a,
    integral_add_right_eq_self (fun x => (x-a)^2 * ‖f x‖^2) a,
    integral_add_right_eq_self (fun x => (x-b)^2 * ‖hat hf x‖^2) b] at h

/-! ### Step 3. The Gauss function -/

/-- The Gauss function `e^{-πx²}`. -/
def gauss (x : ℝ) : ℂ := Complex.exp (-π * (x : ℂ)^2)

lemma gauss_int : Integrable gauss := integrable_cexp_neg_mul_sq (by simpa using Real.pi_pos)

lemma gauss_sq (x : ℝ) : ‖gauss x‖^2 = Real.exp (-(2*π) * x^2) := by
  rw [gauss, Complex.norm_exp, ← Real.exp_natCast_mul]
  congr 1
  rw [show (-(π:ℂ) * (x:ℂ)^2) = ((-π * x^2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  push_cast; ring

lemma gauss_cont : Continuous gauss := by unfold gauss; fun_prop

lemma gauss2 : MemLp gauss 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm gauss_cont.aestronglyMeasurable]
  simp only [gauss_sq]
  exact integrable_exp_neg_mul_sq (by positivity)

lemma gauss_moment : MemLp (fun x : ℝ => (x : ℂ) * gauss x) 2 volume := by
  have c : Continuous fun x : ℝ => (x : ℂ) * gauss x := Complex.continuous_ofReal.mul gauss_cont
  rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
  simp only [norm_mul, mul_pow, gauss_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq (b := 2*π) (by positivity)
    (by norm_num : (-1:ℝ) < 2)

theorem equality :
    (∫ x, ‖gauss x‖^2) =
      4 * π * √(∫ x : ℝ, (x-0)^2 * ‖gauss x‖^2) * √(∫ ξ : ℝ, (ξ-0)^2 * ‖hat gauss2 ξ‖^2) := by
  have ae : hat gauss2 =ᵐ[volume] gauss := by
    have h := F_int gauss_int gauss2
    rw [hat_def]
    rwa [show 𝓕 gauss = gauss from Transform.Rules.gaussian] at h
  have p : Primitive gauss (fun x => (-(2*π) : ℂ) * ((x : ℂ) * gauss x)) := by
    refine primitive_of_deriv (fun x => ?_) (by unfold gauss; fun_prop)
    have h : HasDerivAt gauss (-2 * π * x * gauss x) x := Transform.Rules.bellDiff x
    convert h using 1
    ring
  have h := parts p gauss2 gauss_moment (gauss_moment.const_mul _)
  have e (x : ℝ) : (x : ℂ) * gauss x * conj ((-(2*π) : ℂ) * ((x : ℂ) * gauss x)) =
      ((-(2*π) * (x^2 * ‖gauss x‖^2) : ℝ) : ℂ) := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofNat]
    rw [show (x:ℂ) * gauss x * (-(2*π) * (x * conj (gauss x))) =
      -(2*π) * (x^2 * (gauss x * conj (gauss x))) by ring, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  simp only [e] at h
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul] at h
  have e2 : (∫ ξ : ℝ, (ξ-0)^2 * ‖hat gauss2 ξ‖^2) = ∫ x : ℝ, (x-0)^2 * ‖gauss x‖^2 :=
    integral_congr_ae (by filter_upwards [ae] with x h; rw [h])
  rw [e2, mul_assoc, Real.mul_self_sqrt (integral_nonneg fun x => by positivity)]
  simp only [sub_zero]
  linarith

/-- ana.wavelets.uncertainty.proof. The inequality for all `a` and `b` and the equality for the
Gauss function. -/
theorem heisenberg :
    (∀ (f : ℝ → ℂ) (hf : MemLp f 2 volume) (a b : ℝ),
      (∫⁻ x : ℝ, ENNReal.ofReal ((x-a)^2 * ‖f x‖^2)) < ⊤ →
      (∫⁻ ξ : ℝ, ENNReal.ofReal ((ξ-b)^2 * ‖hat hf ξ‖^2)) < ⊤ →
      (∫ x, ‖f x‖^2) ≤
        4 * π * √(∫ x : ℝ, (x-a)^2 * ‖f x‖^2) * √(∫ ξ : ℝ, (ξ-b)^2 * ‖hat hf ξ‖^2)) ∧
    (∫ x, ‖gauss x‖^2) =
      4 * π * √(∫ x : ℝ, (x-0)^2 * ‖gauss x‖^2) * √(∫ ξ : ℝ, (ξ-0)^2 * ‖hat gauss2 ξ‖^2) :=
  ⟨fun _ hf a b => inequality hf a b, equality⟩

end
end Arche.Lessons.Wavelets.Uncertainty
