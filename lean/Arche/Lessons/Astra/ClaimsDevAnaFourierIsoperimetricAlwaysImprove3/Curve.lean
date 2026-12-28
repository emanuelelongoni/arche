import Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Formulas
import Arche.Lessons.FourierPointwise.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove3.Curve

/-! An isoperimetric estimate with variable speed. The positive perturbation of
the clock keeps its inverse differentiable at stationary points. Uniform
Fourier control, followed by compactness of the first two coefficients,
recovers the equality case without differentiating the limiting clock. -/

section
open MeasureTheory Filter Topology ComplexConjugate Set
open scoped Real
open Arche.Lessons.FourierSeries.Smooth
open Arche.Lessons.FourierSeries.Wirtinger
open Arche.Lessons.FourierSeries.Isoperimetric
open Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Formulas

noncomputable section

def cost (n : ℤ) := 4 * π^2 * ((n : ℝ)^2 - n)
def budget := ∑' n : ℤ, 1 / (n : ℝ)^2

lemma cost_big (n : ℤ) (h : n ≠ 1) : (n : ℝ)^2 ≤ cost n := by
  have he : (n : ℝ)^2 ≤ 2 * ((n : ℝ)^2 - n) := by
    exact_mod_cast (show n^2 ≤ 2*(n^2-n) by
      rcases (show n ≤ 0 ∨ 2 ≤ n by omega) with hh|hh <;> nlinarith)
  have hp := Real.pi_gt_three
  exact he.trans (mul_le_mul_of_nonneg_right (by nlinarith : (2 : ℝ) ≤ 4*π^2)
    (by nlinarith))

lemma penalty (n : ℤ) (hn : n ≠ 0) (ho : n ≠ 1) (d u : ℝ) :
    2*d*u ≤ cost n * u^2 + d^2*(1/(n : ℝ)^2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have id : ((n : ℝ)*u - d/n)^2 =
      (n : ℝ)^2 * u^2 + d^2*(1/(n : ℝ)^2) - 2*d*u := by field_simp; ring
  have nn := sq_nonneg ((n : ℝ)*u - d/n)
  rw [id] at nn
  linarith [mul_le_mul_of_nonneg_right (cost_big n ho) (sq_nonneg u)]

/-- A weighted square estimate controls the uniform error outside modes 0 and 1. -/
lemma near {f g : F} (h : D f g) (d : ℝ) (hd : 0 < d) :
    0 ≤ energy g - 4*π*area f g ∧
    2*d*‖f - a f 0 • e 0 - a f 1 • e 1‖ ≤ energy g - 4*π*area f g + d^2*budget := by
  have hs : HasSum (fun n => cost n * ‖a f n‖^2) (energy g - 4*π*area f g) := by
    convert (weighted h).sub ((areaSeries h).mul_left (4*π)) using 1
    funext n
    unfold cost
    ring
  have hb : HasSum (fun n : ℤ => 1 / (n : ℝ)^2) budget :=
    ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).hasSum
  have hn (n : ℤ) : 0 ≤ cost n * ‖a f n‖^2 := by
    by_cases h1 : n = 1
    · simp [cost, h1]
    exact mul_nonneg ((sq_nonneg _).trans (cost_big n h1)) (sq_nonneg _)
  refine ⟨(gap hs hn).1, ?_⟩
  have ht := (((absolute h).2.sub (hasSum_ite_eq (0:ℤ) (a f 0 • e 0))).sub
    (hasSum_ite_eq (1:ℤ) (a f 1 • e 1))).const_smul (2*d)
  rw [← Real.norm_of_nonneg (show 0 ≤ 2*d by positivity), ← norm_smul]
  apply ht.norm_le_of_bounded (hs.add (hb.mul_left (d^2)))
  intro n
  by_cases h0 : n = 0
  · simp [h0, cost]
  by_cases h1 : n = 1
  · simp [h1, cost]; positivity
  simp only [ite_eq_right h0, ite_eq_right h1, sub_zero, norm_smul, Real.norm_of_nonneg
    (show 0 ≤ 2*d by positivity), e, AddCircle.fourier_norm, mul_one]
  exact penalty n h0 h1 d ‖a f n‖


lemma estimate {z : ℝ → ℂ} (hz : ContDiff ℝ 1 z) (hp : Function.Periodic z 1)
    (B K : ℝ) (hb : ∀ x, ‖z x‖ ≤ B) (speed : ∀ t, ‖deriv z t‖ ≤ K)
    (d : ℝ) (hd : 0 < d) :
    4 * π * signed z ≤ K^2 ∧
    ∃ c r : ℂ, ‖c‖ ≤ B ∧ ‖r‖ ≤ B ∧
      ∀ x, 2*d*|‖z x - c‖ - ‖r‖| ≤ K^2 - 4*π*signed z + d^2*budget := by
  have hc := hz.continuous_deriv le_rfl
  have hp' : Function.Periodic (deriv z) 1 := by
    intro x
    have eq := deriv_comp_add_const z 1 x
    rw [show (fun y => z (y+1)) = z from funext hp] at eq
    exact eq.symm
  obtain ⟨f,hf⟩ := lift z hp hz.continuous
  obtain ⟨g,hg⟩ := lift (deriv z) hp' hc
  have h : D f g := by
    intro x
    rw [show (fun y : ℝ => f (y : T)) = z from funext hf,hg]
    exact (hz.differentiable (by norm_num) x).hasDerivAt
  have bound (n : ℤ) : ‖a f n‖ ≤ B := by
    simp only [a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, one_div, inv_one, one_smul, zero_add, hf]
    have hh : ∀ x ∈ uIoc (0:ℝ) 1, ‖AddCircle.fourier (-n) (x : T) • z x‖ ≤ B := by
      intro x _
      rw [norm_smul]
      have hle := (e (-n)).norm_coe_le_norm (x : T)
      rw [e, AddCircle.fourier_norm] at hle
      exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hb x)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh
  have ha : area f g = signed z := by
    rw [area,μ,AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage 1 0]
    simp [hg,hf,signed,mul_comm]
  have he : energy g ≤ K^2 := by
    rw [energy,μ,AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage 1 0]
    have le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hc.norm.pow 2).intervalIntegrable (0:ℝ) 1) (continuous_const.intervalIntegrable _ _)
      (g := fun _ => K^2) (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (speed x) 2)
    simpa [hg] using le
  obtain ⟨h1,h2⟩ := near h d hd
  rw [ha] at h1 h2
  refine ⟨by linarith, a f 0, a f 1, bound 0, bound 1, ?_⟩
  intro x
  have hh := (f - a f 0 • e 0 - a f 1 • e 1).norm_coe_le_norm (x : T)
  have hn := abs_norm_sub_norm_le (z x - a f 0) (a f 1 • e 1 (x : T))
  have he1 : ‖e 1 (x : T)‖ = 1 := by simp [e,AddCircle.fourier_apply]
  rw [norm_smul, he1, mul_one] at hn
  simp only [sub_apply, smul_apply, hf,
    show e 0 (x : T) = 1 by simp [e], smul_eq_mul, mul_one] at hh
  rw [smul_eq_mul] at hn
  exact (mul_le_mul_of_nonneg_left (hn.trans hh) (by positivity : 0 ≤ 2*d)).trans
    (h2.trans (by linarith))

end

end

section
open scoped ComplexConjugate
open MeasureTheory

/-- A continuous positive periodic density with mass one induces a global
change of parameter. Its inverse also commutes with translation by one. -/
private lemma clock (d : ℝ → ℝ) (cd : Continuous d) (pd : Function.Periodic d 1)
    (pos : ∀ x, 0 < d x) (mass : (∫ x in (0:ℝ)..1, d x) = 1) :
    ∃ g : ℝ ≃o ℝ, g 0 = 0 ∧ g 1 = 1 ∧ (∀ x, g (x+1) = g x + 1) ∧
      ∀ x, HasDerivAt g (d (g x))⁻¹ x := by
  let f (t : ℝ) := ∫ x in (0:ℝ)..t, d x
  have df (t : ℝ) : HasDerivAt f (d t) t :=
    intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable _ _)
      cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt
  have mono : StrictMono f := strictMono_of_deriv_pos fun x => by
    rw [(df x).deriv]; exact pos x
  have shift (x : ℝ) : f (x+1) = f x + 1 := by
    simpa only [f, zero_add, mass] using
      pd.intervalIntegral_add_eq_add 0 x (fun a b => cd.intervalIntegrable a b)
  let lift : CircleDeg1Lift := ⟨⟨f, mono.monotone⟩, shift⟩
  have onto : Function.Surjective f :=
    lift.continuous_iff_surjective.mp (continuous_iff_continuousAt.mpr fun x =>
      (df x).continuousAt)
  let e := mono.orderIsoOfSurjective f onto
  have cancel (x : ℝ) : f (e.symm x) = x := e.apply_symm_apply x
  refine ⟨e.symm, mono.injective ?_, mono.injective ?_, ?_, ?_⟩
  · rw [cancel]; simp [f]
  · rw [cancel]; exact mass.symm
  · intro x
    apply mono.injective
    rw [cancel, shift, cancel]
  · intro x
    exact (df (e.symm x)).of_local_left_inverse e.symm.continuous.continuousAt
      (pos _).ne' (Filter.Eventually.of_forall cancel)

/-- Add a positive constant to the speed before normalizing, so even a
stationary point gives a positive clock derivative. -/
theorem reparam (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z) (hp : Function.Periodic z 1)
    (L : ℝ) (hL : L = ∫ x in (0:ℝ)..1, ‖deriv z x‖) (ε : ℝ) (he : 0 < ε) :
    ∃ w : ℝ → ℂ, ContDiff ℝ 1 w ∧ Function.Periodic w 1 ∧
      (∀ t, ‖deriv w t‖ ≤ L+ε) ∧
      (∫ t in (0:ℝ)..1, (conj (w t) * deriv w t).im) =
      (∫ t in (0:ℝ)..1, (conj (z t) * deriv z t).im) ∧ Set.range w = Set.range z := by
  obtain ⟨dz, cz⟩ := contDiff_one_iff_deriv.mp hz
  have hl : 0 ≤ L := by
    rw [hL]
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _
  have total : 0 < L + ε := by linarith
  let d := fun x => (‖deriv z x‖ + ε) / (L + ε)
  have cd : Continuous d := (cz.norm.add continuous_const).div_const _
  have pd : Function.Periodic d 1 := by
    intro x
    have eq : (fun y => z (y+1)) = z := funext hp
    dsimp only [d]
    rw [← deriv_comp_add_const, eq]
  have pos (x : ℝ) : 0 < d x := div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) he) total
  have mass : (∫ x in (0:ℝ)..1, d x) = 1 := by
    unfold d
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (cz.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, ← hL]
    simpa using div_self total.ne'
  obtain ⟨g, g0, g1, shift, dg⟩ := clock d cd pd pos mass
  have cg : Continuous (fun x => (d (g x))⁻¹) :=
    (cd.comp g.continuous).inv₀ (fun x => (pos _).ne')
  have dw (x : ℝ) : HasDerivAt (z ∘ g) ((d (g x))⁻¹ • deriv z (g x)) x :=
    (dz (g x)).hasDerivAt.scomp x (dg x)
  have dw' : deriv (z ∘ g) = fun x => (d (g x))⁻¹ • deriv z (g x) :=
    funext fun x => (dw x).deriv
  refine ⟨z ∘ g, contDiff_one_iff_deriv.mpr ⟨fun x => (dw x).differentiableAt, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [dw']
    exact cg.smul (cz.comp g.continuous)
  · intro x
    simp only [Function.comp_apply, shift, hp (g x)]
  · intro x
    rw [dw', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos _)),
      inv_mul_le_iff₀ (pos _)]
    unfold d
    rw [div_mul_cancel₀ _ total.ne']
    linarith
  · let A := fun x => (conj (z x) * deriv z x).im
    have ca : Continuous A := (dz.continuous.star.mul cz).im
    have sub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (fun x _ => dg x) cg.continuousOn ca
    rw [g0, g1] at sub
    refine Eq.trans ?_ sub
    apply intervalIntegral.integral_congr
    intro x _
    simp only [dw', Function.comp_apply, A, Complex.real_smul, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
    ring
  · rw [Set.range_comp, Set.range_eq_univ.mpr g.surjective, Set.image_univ]

end

section
open Arche.Lessons.FourierPointwise.Shared
open scoped ComplexConjugate
open Finset

private lemma edge (T : Finset ℤ) (c : ℤ → ℂ) (R : ℝ)
    (h : ∀ x : ℝ, ‖∑ n ∈ T, c n * wave n x‖ = R)
    (a b : ℤ) (ha : a ∈ T) (hb : b ∈ T)
    (lo : ∀ i ∈ T, a ≤ i) (hi : ∀ i ∈ T, i ≤ b) (hne : a ≠ b) :
    c b * conj (c a) = 0 := by
  let D (ij : ℤ × ℤ) := ij.1 - ij.2 + (a - b)
  have e (x : ℝ) :
      (∑ ij ∈ T ×ˢ T, c ij.1 * conj (c ij.2) * wave (D ij) x) =
      (R : ℂ)^2 * wave (a - b) x := by
    have cw (m : ℤ) : conj (wave m x) = wave (-m) x := by
      rw [← wave_fourier, ← wave_fourier, AddCircle.fourier_neg]
    rw [← h x, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_mul]
    rw [Finset.sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [D, sub_eq_add_neg, ← wave_mul, map_mul, cw]
    ring
  have eq := congrArg (fun F : ℝ → ℂ => ∫ x in (0:ℝ)..1, F x) (funext e)
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, wave_mean, ite_eq_right (sub_ne_zero.mpr hne), mul_zero] at eq
  rw [sum_eq_single_of_mem (b,a) (mem_product.mpr ⟨hb,ha⟩)] at eq
  · simpa [intervalIntegral.integral_const_mul, wave_mean, D] using eq
  · rintro ⟨i,j⟩ hij ne
    obtain ⟨h1,h2⟩ := mem_product.mp hij
    have hi' := hi i h1
    have lo' := lo j h2
    have nd : D (i,j) ≠ 0 := by
      intro hz
      simp only [D] at hz
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [intervalIntegral.integral_const_mul, wave_mean, ite_eq_right nd, mul_zero]

theorem mono (S : Finset ℤ) (c : ℤ → ℂ) (R : ℝ)
    (h : ∀ x : ℝ, ‖∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * x)‖ = R) :
    ∃ k : ℤ, ∃ b : ℂ, ∀ x : ℝ, (∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * x)) =
      b * Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  classical
  let T := S.filter fun i => c i ≠ 0
  have e (x : ℝ) : (∑ n ∈ S, c n * wave n x) = ∑ n ∈ T, c n * wave n x := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi hni
    have z : c i = 0 := by simpa [T, hi] using hni
    simp [z]
  change ∀ x, ‖∑ n ∈ S, c n * wave n x‖ = R at h
  simp_rw [e] at h
  change ∃ k : ℤ, ∃ b : ℂ, ∀ x, (∑ n ∈ S, c n * wave n x) = b * wave k x
  simp_rw [e]
  by_cases ne : T.Nonempty
  · let a := T.min' ne
    let b := T.max' ne
    have ha : a ∈ T := min'_mem _ _
    have hb : b ∈ T := max'_mem _ _
    have lo : ∀ i ∈ T, a ≤ i := fun i hi => min'_le _ i hi
    have hi : ∀ i ∈ T, i ≤ b := fun i ht => le_max' _ i ht
    have ab : a = b := by
      by_contra hne
      exact mul_ne_zero (mem_filter.mp hb).2 (by simpa using (mem_filter.mp ha).2 :
        conj (c a) ≠ 0) (edge T c R h a b ha hb lo hi hne)
    refine ⟨a, c a, fun x => ?_⟩
    exact sum_eq_single_of_mem a ha fun i h₁ h₂ =>
      (h₂ (le_antisymm ((hi i h₁).trans_eq ab.symm) (lo i h₁))).elim
  · exact ⟨0, 0, fun x => by simp [not_nonempty_iff_eq_empty.mp ne]⟩

theorem shifted (S : Finset ℤ) (c : ℤ → ℂ) (C : ℂ) (R : ℝ)
    (h : ∀ x : ℝ, ‖(∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * x)) - C‖ = R) :
    ∃ k : ℤ, ∃ b : ℂ, ∀ x : ℝ, (∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * x)) =
      C + b * Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  let d := fun n : ℤ => (if n ∈ S then c n else 0) - (if n = 0 then C else 0)
  have e (x : ℝ) : (∑ n ∈ insert 0 S, d n * wave n x) = (∑ n ∈ S, c n * wave n x) - C := by
    simp only [d, sub_mul, sum_sub_distrib, ite_mul, zero_mul]
    rw [← sum_filter]
    have he : (insert 0 S).filter (· ∈ S) = S := by ext; simp
    simp [he]
  obtain ⟨k,b,hb⟩ := mono (insert 0 S) d R (fun x => by rw [← h x]; exact congrArg norm (e x))
  refine ⟨k,b,fun x => ?_⟩
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp ((e x).symm.trans (hb x))

theorem regular (S : Finset ℤ) (c : ℤ → ℂ) (z : ℝ → ℂ)
    (h : ∀ x : ℝ, z x = ∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * x)) :
    ContDiff ℝ 1 z ∧ Function.Periodic z 1 := by
  constructor
  · rw [funext h]
    have hr : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  · intro x
    rw [h, h]
    exact sum_congr rfl fun n _ => congrArg (c n * ·) (wave_per n x)


end

section
open Complex
open scoped ComplexConjugate Real

theorem round_iff (C b : ℂ) (k : ℤ) (z : ℝ → ℂ)
    (hz : ∀ x : ℝ, z x = C + b * Complex.exp (2 * Real.pi * Complex.I * k * x)) :
    let L := ∫ t in (0:ℝ)..1, ‖deriv z t‖
    let A := (1/2 : ℝ) * ∫ t in (0:ℝ)..1, (conj (z t) * deriv z t).im
    0 < L → (4*Real.pi*A = L^2 ↔ k = 1) := by
  let r : ℝ := 2 * π * k
  let u (x : ℝ) := b * exp (((r * x : ℝ) : ℂ) * I)
  have eq (x : ℝ) : z x = C + u x := by
    rw [hz]
    unfold u r
    push_cast
    ring_nf
  have du (x : ℝ) : HasDerivAt u (u x * r * I) x := by
    refine (((((hasDerivAt_id' x).const_mul r).ofReal_comp.mul_const I).cexp).const_mul
      b).congr_deriv ?_
    simp only [u, mul_one]
    ring
  have dz (x : ℝ) : deriv z x = u x * r * I := by
    rw [show z = fun x => C + u x from funext eq]
    exact ((du x).const_add C).deriv
  have rad (x : ℝ) : ‖u x‖ = ‖b‖ := by
    simp [u, norm_exp]
  have speed (x : ℝ) : ‖deriv z x‖ = ‖b‖ * |r| := by
    rw [dz, norm_mul, norm_mul, rad, norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
  have closed : u 1 = u 0 := by
    unfold u r
    push_cast
    rw [show 2 * (π : ℂ) * k * 1 * I = k * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I]
    simp
  let F := fun x : ℝ => (conj C * u x).im + (‖b‖^2 * r) * x
  have df (x : ℝ) : HasDerivAt F (conj (z x) * deriv z x).im x := by
    have h : HasDerivAt (fun t => (conj C * u t).im) (conj C * (u x * r * I)).im x :=
      imCLM.hasFDerivAt.comp_hasDerivAt x ((du x).const_mul (conj C))
    refine (h.add ((hasDerivAt_id' x).const_mul (‖b‖^2 * r))).congr_deriv ?_
    rw [dz, eq, map_add, add_mul, add_im, ← mul_assoc (conj (u x)),
      ← mul_assoc (conj (u x)), Complex.conj_mul', rad]
    simp [sq]
  have area : (∫ t in (0:ℝ)..1, (conj (z t) * deriv z t).im) = ‖b‖^2 * r := by
    have hc : Continuous (fun x => (conj (z x) * deriv z x).im) := by
      simp_rw [dz, eq]
      unfold u
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x)
      (hc.intervalIntegrable _ _)]
    simp [F, closed]
  dsimp only
  simp_rw [area, speed]
  rw [intervalIntegral.integral_const, sub_zero, one_smul, mul_pow, sq_abs]
  intro h
  have nb : ‖b‖ ≠ 0 := left_ne_zero_of_mul h.ne'
  have nr : |r| ≠ 0 := right_ne_zero_of_mul h.ne'
  constructor
  · intro hA
    have e : (2 * π - r) * (‖b‖^2 * r) = 0 := by linarith
    have hr : r ≠ 0 := fun h0 => nr (by simp [h0])
    have hl := (mul_eq_zero.mp e).resolve_right (mul_ne_zero (pow_ne_zero _ nb) hr)
    have hk : (k : ℝ) = 1 := mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
      (by rw [mul_one]; exact (sub_eq_zero.mp hl).symm)
    exact_mod_cast hk
  · intro hk
    simp only [r, hk, Int.cast_one, mul_one]
    ring

end

open Filter Topology Set ComplexConjugate
open scoped Real
open Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Formulas

/-- No condition on the zeros of the velocity. In the equality case
only the range is recovered here, before using finite Fourier support. -/
theorem circle (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z) (hp : Function.Periodic z 1)
    (L : ℝ) (hL : L = ∫ x in (0:ℝ)..1, ‖deriv z x‖) :
    4*π*signed z ≤ L^2 ∧ (4*π*signed z = L^2 → ∃ C : ℂ, ∃ R : ℝ, ∀ x, ‖z x - C‖ = R) := by
  obtain ⟨B,hB⟩ := (hp.isBounded_of_continuous one_ne_zero hz.continuous).exists_norm_le
  let d (n : ℕ) := 1 / ((n:ℝ)+1)
  have dp (n) : 0 < d n := by unfold d; positivity
  have dz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have each (n : ℕ) :
      4*π*signed z ≤ (L+(d n)^2)^2 ∧
      ∃ p ∈ Metric.closedBall (0 : ℂ × ℂ) B, ∀ x : ℝ,
        2*d n*|‖z x - p.1‖ - ‖p.2‖| ≤ (L+(d n)^2)^2 - 4*π*signed z + (d n)^2*budget := by
    obtain ⟨w,hw,pw,sp,ar,rwz⟩ := reparam z hz hp L hL _ (pow_pos (dp n) 2)
    have hb (x) := hB (w x) (rwz ▸ (mem_range_self x : w x ∈ range w))
    have e := estimate hw pw B _ hb sp _ (dp n)
    rw [show signed w = signed z by unfold signed; rw [ar]] at e
    obtain ⟨le,c,r,hc,hr,hcr⟩ := e
    refine ⟨le, (c,r), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hc hr
    · intro x
      obtain ⟨t,ht⟩ := (show z x ∈ range w by rw [rwz]; exact mem_range_self _)
      rw [← ht]
      exact hcr t
  have lim : Tendsto (fun n => (L+(d n)^2)^2) atTop (𝓝 (L^2)) := by
    simpa using ((dz.pow 2).const_add L).pow 2
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun n => (each n).1), ?_⟩
  intro eq
  choose p bp err using fun n => (each n).2
  obtain ⟨q,_,φ,inc,tq⟩ := (isCompact_closedBall (0 : ℂ × ℂ) B).tendsto_subseq bp
  refine ⟨q.1, ‖q.2‖, ?_⟩
  intro x
  have tz := dz.comp inc.tendsto_atTop
  have hlim : Tendsto (fun n => d (φ n)*(2*L+(d (φ n))^2+budget)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tz.mul (((tz.pow 2).const_add (2*L)).add_const budget)
  have a := (((tq.fst_nhds.const_sub (z x)).norm.sub tq.snd_nhds.norm).abs).const_mul 2
  have he := le_of_tendsto_of_tendsto' a hlim (by
    intro n
    apply le_of_mul_le_mul_left _ (dp (φ n))
    have h := err (φ n) x
    rw [eq] at h
    simp only [Function.comp_apply]
    linarith)
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (‖z x - q.1‖ - ‖q.2‖)]))

open Arche.Lessons.FourierPointwise.Shared

private lemma identify (S : Finset ℤ) (c : ℤ → ℂ) (z : ℝ → ℂ)
    (hz : ∀ x : ℝ, z x = ∑ n ∈ S, c n * wave n x) (j : ℤ) :
    (∫ x in (0:ℝ)..1, z x * wave (-j) x) = (if j ∈ S then c j else 0) := by
  simp_rw [hz, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by fun_prop) _ _)]
  simp_rw [mul_assoc, wave_mul, intervalIntegral.integral_const_mul, wave_mean]
  simp [← sub_eq_add_neg, sub_eq_zero, mul_ite]

/-- The coefficients of indices absent from the finite sum are zero. -/
theorem certificate (S : Finset ℤ) (c : ℤ → ℂ) (z : ℝ → ℂ)
    (hz : ∀ x : ℝ, z x = ∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n * x)) :
    let L := ∫ x in (0:ℝ)..1, ‖deriv z x‖
    let A := (1/2 : ℝ) * ∫ x in (0:ℝ)..1, (conj (z x) * deriv z x).im
    let c₀ := if (0:ℤ) ∈ S then c 0 else 0
    let c₁ := if (1:ℤ) ∈ S then c 1 else 0
    4 * π * A ≤ L^2 ∧ (0 < L → (4 * π * A = L^2 ↔
      ∀ x : ℝ, z x = c₀ + c₁ * Complex.exp (2 * π * Complex.I * x))) := by
  intro L A c₀ c₁
  obtain ⟨hd,hp⟩ := regular S c z hz
  obtain ⟨ineq,rigid⟩ := circle z hd hp L rfl
  refine ⟨ineq, fun pos => ⟨?_, ?_⟩⟩
  · intro eq
    obtain ⟨C,R,hR⟩ := rigid eq
    obtain ⟨k,b,hb⟩ := shifted S c C R (by intro x; rw [← hz]; exact hR x)
    have hk (x) := (hz x).trans (hb x)
    have hk1 := (round_iff C b k z hk pos).mp eq
    subst k
    have form (x : ℝ) : z x = C + b * wave 1 x := hk x
    have integ (j : ℤ) :
        (∫ x in (0:ℝ)..1, z x * wave (-j) x) =
        C * (if -j = 0 then 1 else 0) + b * (if 1 + -j = 0 then 1 else 0) := by
      simp_rw [form, add_mul, mul_assoc, wave_mul]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        wave_mean, wave_mean]
    have h0 : c₀ = C := by simpa [c₀] using (identify S c z hz 0).symm.trans (integ 0)
    have h1 : c₁ = b := by simpa [c₁] using (identify S c z hz 1).symm.trans (integ 1)
    intro x
    simp [h0, h1, form, wave]
  · intro h
    apply (round_iff c₀ c₁ 1 z (by simpa using h) pos).mpr
    rfl

end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove3.Curve
