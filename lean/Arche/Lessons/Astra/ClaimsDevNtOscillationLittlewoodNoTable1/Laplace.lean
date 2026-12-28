import Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Shared
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
open Filter MeasureTheory Complex TauCeti TauCeti.LFunctions
open Arche.Lessons.ExplicitFormula Arche.Lessons.ExplicitFormula.Zeros
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Laplace
open Shared

def weight (b v : ℝ) := b * Real.exp (-b * v)
def F (b : ℝ) (z : ℂ) := (b : ℂ) / (z * (↑(b + 1/2) - z))

variable (rh : ∀ z ∈ strip, z.re = 1/2)
include rh

lemma integral {b : ℝ} (hb : 0 < b) (T : ℝ) :
    IntegrableOn (fun v => weight b v * S T v) (Set.Ioi 0) ∧
    ((∫ v in Set.Ioi (0:ℝ), weight b v * S T v : ℝ) : ℂ) =
    ∑ z ∈ box T, (ord z : ℂ) * F b z := by
  let a (z : ℂ) := z - (↑(b + 1/2) : ℂ)
  let f (z : ℂ) (v : ℝ) := (ord z : ℂ) * (b / z) * exp (a z * v)
  have ha (z) (hz : z ∈ box T) : (a z).re < 0 := by
    simp only [a, sub_re, ofReal_re, rh z (memBox.mp hz).1]
    linarith
  have hi (z) (hz : z ∈ box T) : IntegrableOn (f z) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (ha z hz) 0).const_mul _
  have e : (fun v => ((weight b v * S T v : ℝ) : ℂ)) = fun v => ∑ z ∈ box T, f z v := by
    funext v
    rw [ofReal_mul, ← series, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have E : a z * v = (↑(-b * v) : ℂ) + ↑(z.im * v) * I := by
      have Z : z = (↑(1/2:ℝ) : ℂ) + z.im * I := by
        rw [← rh z (memBox.mp hz).1, re_add_im]
      unfold a
      push_cast at Z ⊢
      linear_combination (v : ℂ) * Z
    simp only [weight, f, E, exp_add, phase, ofReal_mul, ofReal_exp]
    ring
  constructor
  · have h : IntegrableOn (fun v => ((weight b v * S T v : ℝ) : ℂ)) (Set.Ioi 0) := by
      rw [e]
      exact integrable_finsetSum _ hi
    simpa using h.re
  · rw [← integral_complex_ofReal, e, integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [f, integral_const_mul, integral_exp_mul_complex_Ioi (ha z hz),
      ofReal_zero, mul_zero, exp_zero, F, a]
    rw [← neg_sub (↑(b + 1/2) : ℂ) z, neg_div_neg_eq]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Exactly the strip zeros by `root`, each counted with `ord` in `term`. -/
abbrev roots := (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support

omit rh in
lemma root {z : ℂ} : z ∈ roots ↔ z ∈ strip := by
  rw [← mult, zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero]
  refine ⟨fun h => by
    by_contra hn
    exact (differentiable_zetaEntireCompletion.analyticAt z).notMem_divisor_support_of_ne_zero hn h,
    fun h => ?_⟩
  have e := zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr h
  rw [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion] at e
  exact Function.mem_support.mpr fun d => e (by rw [d]; rfl)

def term (s : ℝ) (z : ℂ) := (ord z : ℂ) * (↑s / (z * (↑s - z)))

omit rh in
lemma conv (s : ℝ) : Summable (fun z : roots => term s z) ∧
    (∑' z : roots, term s z) =
      logDeriv zetaEntireCompletion s - logDeriv zetaEntireCompletion 0 := by
  have E : (fun z : roots => term s z) = (fun z : roots =>
      ((MeromorphicOn.divisor zetaEntireCompletion Set.univ z).toNat : ℂ) *
        (1 / ((s:ℂ) - z.val) + 1 / z.val)) := by
    funext z
    have hz := root.mp z.property
    have h := nz hz
    have n : (s:ℂ) - z.val ≠ 0 := sub_ne_zero.mpr fun e =>
      zetaEntireCompletion_ofReal_ne_zero s (e.symm ▸
        (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mp (mult.mpr hz)))
    rw [term, order hz, zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion]
    congr 1
    field_simp
    ring
  rw [E]
  refine ⟨(orderLE_zetaEntireCompletion.summable_norm_divisor_mul_one_div_sub_add_one_div
    differentiable_zetaEntireCompletion (by norm_num) (s:ℂ)).of_norm, ?_⟩
  exact eq_sub_iff_add_eq'.mpr (orderLE_zetaEntireCompletion.logDeriv_eq_add_tsum
    differentiable_zetaEntireCompletion (by simp) (zetaEntireCompletion_ofReal_ne_zero s)).symm

lemma limit {b : ℝ} (hb : 0 < b) :
    let s := b + 1/2
    Tendsto (fun T => ((∫ v in Set.Ioi (0:ℝ), weight b v * S T v : ℝ) : ℂ))
      atTop (𝓝 (((b / s : ℝ) : ℂ) * ∑' z : roots, term s z)) := by
  classical
  intro s
  let boxes (T : ℝ) := (box T).subtype (· ∈ roots)
  have top : Tendsto boxes atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro u v huv z hz
      simp only [boxes, Finset.mem_subtype, memBox] at hz ⊢
      exact ⟨hz.1,hz.2.trans huv⟩
    · intro z
      exact ⟨|z.val.im|, Finset.mem_subtype.mpr (memBox.mpr ⟨root.mp z.property,le_rfl⟩)⟩
  have h := (conv s).1.hasSum
  apply (tendsto_const_nhds.mul (h.comp top)).congr'
  filter_upwards with T
  rw [(integral rh hb T).2]
  change _ * (∑ z ∈ boxes T, term s z.val) = _
  rw [show (∑ z ∈ boxes T, term s z.val) = ∑ z ∈ box T, term s z from
    Finset.sum_subtype_of_mem (term s) (fun z hz => root.mpr (memBox.mp hz).1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hs : 0 < s := by unfold s; positivity
  unfold term F
  rw [ofReal_div]
  change _ = _ * ((b:ℂ) / (z * (↑s - z)))
  simp only [div_eq_mul_inv]
  linear_combination (norm := ring) ((b:ℂ) * ord z * (z * (↑s - z))⁻¹) *
    (inv_mul_cancel₀ (ofReal_ne_zero.mpr hs.ne'))

omit rh in
/-- On even integers the gamma contribution grows by a harmonic sum,
while the logarithmic derivative of zeta remains bounded. -/
lemma growth (M : ℝ) : ∃ s : ℝ, 2 ≤ s ∧
    M < (logDeriv zetaEntireCompletion s - logDeriv zetaEntireCompletion 0).re := by
  let G (x : ℝ) := (logDeriv Gammaℝ x).re
  let B := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ)^2
  have recG (x : ℝ) (hx : 0 < x) : G (x + 2) = G x + x⁻¹ := by
    unfold G
    rw [ofReal_add, ofReal_ofNat, logDeriv_Gammaℝ_add_two
      (Gammaℝ_ne_zero_of_re_pos (by exact hx)), add_re, ← ofReal_inv, ofReal_re]
  have grow (n : ℕ) : G (2 * (n + 1)) =
      G 2 + (∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ)) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add 2 ((n:ℝ)+1), mul_one, recG _ (by positivity), ih,
        Finset.sum_range_succ]
      rw [mul_inv_rev]
      ring
  obtain ⟨n,hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (2 * (M + B + (logDeriv zetaEntireCompletion 0).re - G 2)))).exists
  let s : ℝ := 2 * (n + 1)
  have hs : 2 ≤ s := by unfold s; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨s,hs,?_⟩
  have h1 : (s:ℂ) ≠ 1 := by exact_mod_cast (show s ≠ 1 by linarith)
  have h2 : 2 ≤ (s:ℂ).re := hs
  have h3 : -B ≤ (logDeriv riemannZeta s).re :=
    (abs_le.mp ((abs_re_le_norm _).trans (rightBound h2))).1
  have h4 : 0 ≤ (((s:ℂ) - 1)⁻¹).re := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_re]
    exact inv_nonneg.mpr (by linarith)
  rw [logDeriv_zetaEntireCompletion_eq_add_logDeriv_Gammaℝ
    (zetaEntireCompletion_ofReal_ne_zero _) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith)),
    ← logDeriv_riemannZeta_add_inv_sub_one h1 (Symmetry.right (by linarith) h1),
    sub_re, add_re, add_re, ← ofReal_ofNat (n := 2), ← ofReal_add]
  have r : G s = _ := grow n
  change M < _ + G (s + 2) - _
  rw [recG s (by linarith), r]
  linarith [inv_nonneg.mpr (show 0 ≤ s by linarith)]

/-- The exponential weights have mass one. Any uniform bound on positive
arguments would bound the limit as well. -/
lemma high (K : ℝ) : ∃ T : ℝ, 0 < T ∧ ∃ v : ℝ, 0 < v ∧ K < S T v := by
  by_contra! bad
  obtain ⟨s,hs,hm⟩ := growth (2 * |K| + 1)
  let b := s - 1/2
  have hb : 0 < b := by unfold b; linarith
  have bs : b + 1/2 = s := by unfold b; ring
  have hl := limit rh hb
  dsimp only at hl
  rw [bs, (conv s).2] at hl
  have hle : (((b / s : ℝ) : ℂ) *
      (logDeriv zetaEntireCompletion s - logDeriv zetaEntireCompletion 0)).re ≤ K := by
    apply le_of_tendsto ((continuous_re.tendsto _).comp hl)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [Function.comp_apply, ofReal_re]
    calc
      _ ≤ ∫ v in Set.Ioi (0:ℝ), weight b v * K := by
        apply setIntegral_mono_on (integral rh hb T).1
          (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).const_mul b).mul_const K)
          measurableSet_Ioi
        exact fun v hv => mul_le_mul_of_nonneg_left (bad T ht v hv)
          (by unfold weight; positivity)
      _ = K := by
        simp only [weight, integral_mul_const, integral_const_mul,
          integral_exp_mul_Ioi (neg_neg_of_pos hb), mul_zero, Real.exp_zero]
        field_simp
  rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hle
  have hh : 1/2 ≤ b/s := (le_div_iff₀ (by linarith : 0 < s)).mpr (by unfold b; linarith)
  nlinarith [le_abs_self K, abs_nonneg K]

lemma mirror (T v : ℝ) : S T v + S T (-v) =
    ∑ z ∈ upper T, (ord z : ℝ) * (2 * Real.cos (z.im * v) / ‖z‖^2) := by
  rw [S, S, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h := (memBox.mp (Finset.mem_filter.mp hz).1).1
  rw [mul_neg, Real.cos_sub, Real.cos_sub, Real.cos_neg, Real.sin_neg, cos_arg (nz h), rh z h]
  ring

theorem certificate :
    (∀ b : ℝ, 0 < b →
      let s := b + 1/2
      Summable (fun z : roots => term s z) ∧
      (∀ T : ℝ, IntegrableOn (fun v => weight b v * S T v) (Set.Ioi 0)) ∧
      Tendsto (fun T => ((∫ v in Set.Ioi (0:ℝ), weight b v * S T v : ℝ) : ℂ))
        atTop (𝓝 (((b / s : ℝ) : ℂ) * ∑' z : roots, term s z))) ∧
    (∀ K : ℝ, ∃ T : ℝ, 0 < T ∧ ∃ v : ℝ, 0 < v ∧ K < S T v ∧ S T (-v) < -K) ∧
    ∀ T v : ℝ, S T v + S T (-v) =
      ∑ z ∈ upper T, (ord z : ℝ) * (2 * Real.cos (z.im * v) / ‖z‖^2) := by
  refine ⟨fun b hb => ⟨(conv _).1, fun T => (integral rh hb T).1, limit rh hb⟩,
    fun K => ?_, mirror rh⟩
  let f (z : ℂ) := 2 * ((zetaZeroMult z : ℝ) * ‖z‖⁻¹ ^ 2)
  have hf : Summable f := by
    simpa only [Real.rpow_two, f] using
      (summable_zetaZeroMult_mul_norm_inv_rpow (by norm_num : (1:ℝ) < 2)).mul_left 2
  have hp (z) : 0 ≤ f z := by unfold f; positivity
  obtain ⟨T,ht,v,hv,h⟩ := high rh (K + ∑' z, f z)
  refine ⟨T,ht,v,hv,by linarith [show 0 ≤ ∑' z, f z from tsum_nonneg hp],?_⟩
  have e : S T v + S T (-v) ≤ ∑' z, f z := by
    rw [mirror rh]
    refine le_trans ?_ (hf.sum_le_tsum (upper T) (fun z _ => hp z))
    refine Finset.sum_le_sum fun z hz => ?_
    rw [order (memBox.mp (Finset.mem_filter.mp hz).1).1]
    calc
      _ ≤ (zetaZeroMult z : ℝ) * (2 * 1 / ‖z‖^2) := by gcongr; exact Real.cos_le_one _
      _ = f z := by unfold f; simp only [div_eq_mul_inv, inv_pow]; ring
  linarith

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Laplace
