import Arche.Lessons.TateThesis.RationalField

/-!
# The measure of `K_∞^1` for fields with one infinite place

For nt.tate.eg-volumes: for `ℚ` the group `K_∞^1` consists of two points of the measure `1`, and
for an imaginary quadratic field it is the unit circle and has the measure `2π`.
-/

open Set Filter Topology MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.IdeleMeasure
open Arche.Lessons.TateThesis.NormOne Arche.Lessons.TateThesis.Gaussian
open Arche.Lessons.TateThesis.GammaFactors
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.OnePlace

variable {K : Type*} [Field K] [NumberField K]

/-- The measure `dc` of `B` is the integral of `d^× x` over the products `c ι(t)` with `c ∈ B` and
`1 ≤ t ≤ e`. -/
lemma dc_eq {B : Set (E1 K)} {A : Set (mixedSpace K)} (hA : MeasurableSet A)
    (h : ∀ (c : E1 K) (r : ℝ), (c.1 * iE r : Ei K).1 ∈ A ↔ c ∈ B ∧ r ∈ Icc (0 : ℝ) 1) :
    ∫ x, ((mixedEmbedding.norm x)⁻¹ : ℝ) * A.indicator (fun _ => (1 : ℂ)) x ∂mu K =
      ((dc K).real B : ℂ) := by
  have hA' : MeasurableSet (Units.val ⁻¹' A : Set (Ei K)) := measurable_val.measurable hA
  have hm : Measurable fun p : E1 K × ℝ => p.1.1 * iE p.2 :=
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_iE.comp continuous_snd)).measurable
  rw [← integral_muE]
  have e : (fun c : Ei K => A.indicator (fun _ => (1 : ℂ)) c.1) =
      (Units.val ⁻¹' A : Set (Ei K)).indicator fun _ => (1 : ℂ) := rfl
  have e2 : (fun p : E1 K × ℝ => p.1.1 * iE p.2) ⁻¹' (Units.val ⁻¹' A : Set (Ei K)) =
      B ×ˢ Icc (0 : ℝ) 1 := by
    ext p; exact h p.1 p.2
  rw [e, integral_indicator_const _ hA', ← map_dc, Measure.real, Measure.map_apply hm hA', e2,
    Measure.prod_prod, Real.volume_Icc]
  simp [Measure.real]

/-- `∫_1^e dt / t = 1`. -/
lemma log_integral : ∫ t in Icc (1 : ℝ) (Real.exp 1), t⁻¹ = 1 := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1, integral_inv_of_pos
    one_pos (Real.exp_pos 1), div_one, Real.log_exp]

lemma mem_exp (r : ℝ) : Real.exp r ∈ Icc (1 : ℝ) (Real.exp 1) ↔ r ∈ Icc (0 : ℝ) 1 := by
  rw [mem_Icc, mem_Icc, Real.one_le_exp_iff, Real.exp_le_exp]

/-! ### The rational numbers -/

/-- The function that is `1` for `1 ≤ t ≤ e` and `0` elsewhere. -/
def cc (t : ℝ) : ℂ := (Icc (1 : ℝ) (Real.exp 1)).indicator (fun _ => (1 : ℂ)) t

lemma real_integral : ∫ t : ℝ, ((|t|⁻¹ : ℝ) : ℂ) *
    cc t = 1 := by
  have e : (fun t : ℝ => ((|t|⁻¹ : ℝ) : ℂ) * cc t) =
      (Icc (1 : ℝ) (Real.exp 1)).indicator fun t => ((t⁻¹ : ℝ) : ℂ) := by
    funext t
    rw [cc]
    by_cases h : t ∈ Icc (1 : ℝ) (Real.exp 1)
    · rw [indicator_of_mem h, indicator_of_mem h, mul_one, abs_of_pos (by linarith [h.1])]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_complex_ofReal, log_integral]
  simp

/-- The place of `ℚ`. -/
lemma exists_real (h1 : r₁ K = 1) : ∃ v : {w : InfinitePlace K // w.IsReal}, ∀ w, w = v :=
  Fintype.card_eq_one_iff.1 h1

lemma isEmpty_complex (h2 : r₂ K = 0) : IsEmpty {w : InfinitePlace K // w.IsComplex} :=
  Fintype.card_eq_zero_iff.1 h2

/-- For one real place and no complex one the point `1` of `K_∞^1` has the measure `1`. -/
theorem dc_one (h1 : r₁ K = 1) (h2 : r₂ K = 0) : dc K {1} = 1 := by
  obtain ⟨v, hv⟩ := exists_real h1
  have := isEmpty_complex h2
  have sub : Subsingleton {w : InfinitePlace K // w.IsReal} := ⟨fun a b => (hv a).trans (hv b).symm⟩
  have hd : deg K = 1 := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    change r₁ K + 2 * r₂ K = deg K at this
    omega
  have hn (x : mixedSpace K) : mixedEmbedding.norm x = |x.1 v| := by
    rw [norm_eq_prods, Fintype.prod_subsingleton _ v, Fintype.prod_empty, mul_one]
  let A : Set (mixedSpace K) := {x | x.1 v ∈ Icc (1 : ℝ) (Real.exp 1)}
  have hA : MeasurableSet A := measurableSet_Icc.preimage
    ((measurable_pi_apply v).comp measurable_fst)
  have h := dc_eq (K := K) (B := {1}) hA fun c r => by
    have hc : |c.1.1.1 v| = 1 := by rw [← hn]; exact mem_E1.1 c.2
    have e : (c.1 * iE r : Ei K).1.1 v = c.1.1.1 v * Real.exp r := by
      change c.1.1.1 v * (Real.exp (r / deg K) • (1 : mixedSpace K)).1 v = _
      rw [hd]; simp
    change (c.1 * iE r : Ei K).1.1 v ∈ Icc (1 : ℝ) (Real.exp 1) ↔ _
    rw [e, mem_singleton_iff]
    rcases (abs_eq zero_le_one).1 hc with h | h
    · have : c = 1 := Subtype.ext (Units.ext (Prod.ext (funext fun w => by rw [hv w, h]; rfl)
        (funext fun w => isEmptyElim w)))
      rw [h, one_mul, mem_exp]; simp [this]
    · have : c ≠ 1 := by
        rintro rfl
        have : (1 : ℝ) = -1 := h
        norm_num at this
      simp only [this, false_and, iff_false, h, neg_one_mul, mem_Icc, not_and]
      intro h'; linarith [Real.exp_pos r]
  have h' := integral_places (K := K) (fun _ t => ((|t|⁻¹ : ℝ) : ℂ) * cc t)
    fun _ _ => 1
  simp only [Finset.univ_eq_empty (α := {w : InfinitePlace K // w.IsComplex}), Finset.prod_empty,
    mul_one] at h'
  rw [Finset.prod_congr rfl fun _ _ => real_integral,
    Finset.prod_const_one] at h'
  have h3 : (dc K).real {1} = 1 := by
    have : (((dc K).real {1} : ℝ) : ℂ) = 1 := by
      refine Eq.trans h.symm (Eq.trans ?_ h')
      congr 1
      funext x
      rw [Fintype.prod_subsingleton _ v, hn]
      rfl
    exact_mod_cast this
  exact (ENNReal.toReal_eq_one_iff _).1 h3

/-! ### Imaginary quadratic fields -/

/-- `∫ |x|_v⁻¹ dx = π` over the ring `1 ≤ |x|_v ≤ e`, where `|x|_v = |x|²`. -/
lemma complex_integral : ∫ z : ℂ, (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * cc (‖z‖ ^ 2) = Real.pi := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun t : ℝ => (((t ^ 2)⁻¹ : ℝ) : ℂ) * cc (t ^ 2))
  have h1 := integral_comp_rpow_Ioi_of_pos (E := ℂ) (p := 2)
    (g := fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * cc t) two_pos
  have h2 : ∫ t in Ioi (0 : ℝ), ((t⁻¹ : ℝ) : ℂ) * cc t = 1 := by
    refine Eq.trans ?_ real_integral
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), abs_of_pos ht]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), cc, indicator_of_notMem, mul_zero]
      exact fun h => ht (by linarith [h.1])
  have e : 2 * ∫ t in Ioi (0 : ℝ), t ^ (Module.finrank ℝ ℂ - 1) • ((((t ^ 2)⁻¹ : ℝ) : ℂ) *
      cc (t ^ 2)) = 1 := by
    refine Eq.trans ?_ (h1.trans h2)
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Complex.finrank_real_complex, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  have v : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [h, v]
  simp only [Complex.finrank_real_complex, nsmul_eq_mul, Complex.real_smul] at e ⊢
  have two : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [two]
  linear_combination (Real.pi : ℂ) * e

/-- For one complex place and no real one the group `K_∞^1`, a circle, has the measure `2π`. -/
theorem dc_circle (h1 : r₁ K = 0) (h2 : r₂ K = 1) : dc K univ = ENNReal.ofReal (2 * Real.pi) := by
  obtain ⟨v, hv⟩ : ∃ v : {w : InfinitePlace K // w.IsComplex}, ∀ w, w = v :=
    Fintype.card_eq_one_iff.1 h2
  have : IsEmpty {w : InfinitePlace K // w.IsReal} := Fintype.card_eq_zero_iff.1 h1
  have sub : Subsingleton {w : InfinitePlace K // w.IsComplex} :=
    ⟨fun a b => (hv a).trans (hv b).symm⟩
  have hn (x : mixedSpace K) : mixedEmbedding.norm x = ‖x.2 v‖ ^ 2 := by
    rw [norm_eq_prods, Fintype.prod_subsingleton _ v, Fintype.prod_empty, one_mul]
  let A : Set (mixedSpace K) := {x | mixedEmbedding.norm x ∈ Icc (1 : ℝ) (Real.exp 1)}
  have hA : MeasurableSet A := measurableSet_Icc.preimage (mixedEmbedding.continuous_norm K).measurable
  have hmem (c : E1 K) (r : ℝ) : (c.1 * iE r : Ei K).1 ∈ A ↔ c ∈ univ ∧ r ∈ Icc (0 : ℝ) 1 := by
    have e : mixedEmbedding.norm (c.1 * iE r : Ei K).1 = Real.exp r := by
      rw [← nE_apply, map_mul, mem_E1.1 c.2, one_mul, nE_iE]
    rw [show (c.1 * iE r : Ei K).1 ∈ A ↔ mixedEmbedding.norm (c.1 * iE r : Ei K).1 ∈
      Icc (1 : ℝ) (Real.exp 1) from Iff.rfl, e, mem_exp]
    simp
  have h := dc_eq (K := K) (B := univ) hA hmem
  have h' := integral_places (K := K) (fun _ _ => 1)
    (fun _ z => (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * cc (‖z‖ ^ 2))
  simp only [Finset.univ_eq_empty (α := {w : InfinitePlace K // w.IsReal}), Finset.prod_empty,
    one_mul] at h'
  rw [Finset.prod_congr rfl fun _ _ => congrArg (2 * ·) complex_integral, Finset.prod_const,
    Finset.card_univ, show Fintype.card {w : InfinitePlace K // w.IsComplex} = 1 from h2,
    pow_one] at h'
  have h3 : (dc K).real univ = 2 * Real.pi := by
    have : (((dc K).real univ : ℝ) : ℂ) = 2 * Real.pi := by
      refine Eq.trans h.symm (Eq.trans ?_ h')
      congr 1
      funext x
      rw [Fintype.prod_subsingleton _ v, ← hn]
      rfl
    exact_mod_cast this
  have h4 : dc K univ ≠ ⊤ := fun h => by
    rw [Measure.real, h, ENNReal.toReal_top] at h3
    linarith [Real.pi_pos]
  rw [← h3, Measure.real, ENNReal.ofReal_toReal h4]

end Arche.Lessons.TateThesis.OnePlace
