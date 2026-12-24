import Arche.Lessons.Multipliers.Fractional
import Arche.Lessons.Multipliers.Slices

/-!
# The integral over one arc

Step 2 of `ana.restriction.stein-tomas.proof` and the bound for the integral `I(f)` in step 5.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology FourierTransform Real ComplexConjugate

namespace Arche.Lessons.Multipliers.Arc
noncomputable section
open Slices Fractional

/-- The plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The point with the coordinates `u` and `t`; the second coordinate comes first in the pair. -/
def P (z : ℝ × ℝ) : Pl := !₂[z.2, z.1]

lemma P_cont : Continuous P := by unfold P; fun_prop

lemma P_mp : MeasurePreserving P volume volume := by
  have a := (volume_preserving_finTwoArrow ℝ).symm
  have b := (PiLp.volume_preserving_toLp (Fin 2)).comp (a.comp (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
  exact b

lemma P_emb : MeasurableEmbedding P := by
  have : P = MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ∘
    MeasurableEquiv.prodComm := rfl
  rw [this]
  exact (MeasurableEquiv.measurableEmbedding _).comp
    ((MeasurableEquiv.measurableEmbedding _).comp (MeasurableEquiv.measurableEmbedding _))

/-- `I(f) = ∫ χ(s) |f̂(s, ψ(s))|² ds`. -/
def I (f : Pl → ℂ) : ℝ := ∫ s in (-(4 / 5) : ℝ)..(4 / 5), χ s * ‖𝓕 f !₂[s, ψ s]‖ ^ 2

lemma arc_transform (f : Pl → ℂ) (s : ℝ) :
    𝓕 f !₂[s, ψ s] = ∫ z : ℝ × ℝ, ph z.2 z.1 s * f (P z) := by
  rw [Real.fourier_eq', ← P_mp.integral_comp P_emb]
  congr 1; ext z
  rw [smul_eq_mul, ph]
  congr 3
  simp only [P, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

lemma ph_mul (u v t t' s : ℝ) : ph u t s * conj (ph v t' s) = ph (u - v) (t - t') s := by
  rw [ph, ph, ph, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- Step 2: the bilinear expression. -/
lemma bilinear {f : Pl → ℂ} (hf : Integrable f) :
    (I f : ℂ) = ∫ t, ∫ t', ∫ v, A (t - t') (fun u => f (P (t, u))) v * conj (f (P (t', v))) := by
  let G : ℝ × ℝ → ℂ := fun z => f (P z)
  have hG : Integrable G := (P_mp.integrable_comp_emb P_emb).2 hf
  have gf (z) : f (P z) = G z := rfl
  simp only [gf]
  clear_value G
  have hG' : Integrable fun z => conj (G z) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hG
  let J := Ioc (-(4 / 5) : ℝ) (4 / 5)
  -- the square of the absolute value as a double integral
  have sq (s : ℝ) : ((‖𝓕 f !₂[s, ψ s]‖ ^ 2 : ℝ) : ℂ) =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ), ph (q.1.2 - q.2.2) (q.1.1 - q.2.1) s * (G q.1 * conj (G q.2)) := by
    push_cast
    rw [← Complex.mul_conj', arc_transform]
    simp only [gf]
    rw [← integral_conj, ← integral_prod_mul]
    congr 1; ext q
    rw [map_mul, ← ph_mul]; ring
  have GG : Integrable fun q : (ℝ × ℝ) × (ℝ × ℝ) => G q.1 * conj (G q.2) := hG.mul_prod hG'
  have int : Integrable (Function.uncurry fun (s : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) =>
      (χ s : ℂ) * ph (q.1.2 - q.2.2) (q.1.1 - q.2.1) s * (G q.1 * conj (G q.2)))
      ((volume.restrict J).prod volume) := by
    have a := GG.comp_snd (volume.restrict J)
    have b : Continuous fun z : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        (χ z.1 : ℂ) * ph (z.2.1.2 - z.2.2.2) (z.2.1.1 - z.2.2.1) z.1 := by
      have := χ_cont
      have := ψ_cont
      unfold ph
      fun_prop
    have c (z : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :
        ‖(χ z.1 : ℂ) * ph (z.2.1.2 - z.2.2.2) (z.2.1.1 - z.2.2.1) z.1‖ ≤ 1 := by
      rw [norm_mul, ph_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (χ_mem _).1]
      exact (χ_mem _).2
    have d := a.bdd_mul b.aestronglyMeasurable (.of_forall c)
    exact d
  have kG : Integrable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      k (q.1.2 - q.2.2) (q.1.1 - q.2.1) * (G q.1 * conj (G q.2)) := by
    refine GG.bdd_mul (c := 8 / 5) ?_ (.of_forall fun q => k_bdd _ _)
    exact (k_cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (q.1.2 - q.2.2, q.1.1 - q.2.1))).aestronglyMeasurable
  have first : (I f : ℂ) = ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      k (q.1.2 - q.2.2) (q.1.1 - q.2.1) * (G q.1 * conj (G q.2)) := by
    rw [I, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le (by norm_num : (-(4 / 5) : ℝ) ≤ 4 / 5)]
    calc _ = ∫ s in J, ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
          (χ s : ℂ) * ph (q.1.2 - q.2.2) (q.1.1 - q.2.1) s * (G q.1 * conj (G q.2)) := by
          congr 1; ext s
          rw [Complex.ofReal_mul, sq, ← integral_const_mul]
          congr 1; ext q; ring
      _ = _ := by
          rw [integral_integral_swap int]
          congr 1; ext q
          rw [k, intervalIntegral.integral_of_le (by norm_num : (-(4 / 5) : ℝ) ≤ 4 / 5)]
          exact integral_mul_const _ _
  rw [first]
  -- Fubini's theorem in the four variables
  refine (integral_prod _ kG).trans ?_
  have outer := kG.integral_prod_left
  refine (integral_prod _ outer).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hG.prod_right_ae] with t ht
  have H : Integrable (Function.uncurry fun (u : ℝ) (z : ℝ × ℝ) =>
      k (u - z.2) (t - z.1) * (G (t, u) * conj (G z))) := by
    refine (ht.mul_prod hG').bdd_mul (c := 8 / 5) ?_ (.of_forall fun q => k_bdd _ _)
    exact (k_cont.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) =>
      (q.1 - q.2.2, t - q.2.1))).aestronglyMeasurable
  refine (integral_integral_swap H).trans ?_
  refine (integral_prod _ H.integral_prod_right).trans ?_
  congr 1; ext t'; congr 1; ext v
  rw [A, ← integral_mul_const]
  congr 1; ext u
  simp only [Function.uncurry]
  ring

/-- `I(f)` is not negative. -/
lemma I_nonneg (f : Pl → ℂ) : 0 ≤ I f :=
  intervalIntegral.integral_nonneg (by norm_num) fun s _ => mul_nonneg (χ_mem s).1 (by positivity)

/-- The first part of step 5: `I(f) ≤ C ‖f‖²_(6/5)`. -/
theorem arc_bound : ∃ C : ℝ≥0, ∀ f : Pl → ℂ, Measurable f → Integrable f →
    ENNReal.ofReal (I f) ≤ C * eLpNorm f (ENNReal.ofReal (6 / 5)) volume ^ (2 : ℝ) := by
  obtain ⟨B, hB⟩ := slice
  obtain ⟨D, hD⟩ := frac
  refine ⟨B * D ^ (1 / 6 : ℝ), fun f mf hf => ?_⟩
  let p : ℝ≥0∞ := ENNReal.ofReal (6 / 5)
  have p0 : p ≠ 0 := by simp [p]
  have pt : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have pr : p.toReal = 6 / 5 := ENNReal.toReal_ofReal (by norm_num)
  have nrm {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℂ}
      (hg : AEStronglyMeasurable g μ) :
      eLpNorm g p μ = (∫⁻ x, ‖g x‖ₑ ^ (6 / 5 : ℝ) ∂μ) ^ (5 / 6 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 pt hg, pr]; norm_num
  let G : ℝ × ℝ → ℂ := fun z => f (P z)
  have mG : Measurable G := mf.comp P_cont.measurable
  have hG : Integrable G := (P_mp.integrable_comp_emb P_emb).2 hf
  have ms (t : ℝ) : Measurable fun u => G (t, u) := mG.comp measurable_prodMk_left
  let a : ℝ → ℝ≥0∞ := fun t => (∫⁻ u, ‖G (t, u)‖ₑ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
  have ma : Measurable a :=
    (Measurable.lintegral_prod_right (mG.eNorm.pow_const _)).pow_const _
  have ea (t) : a t = eLpNorm (fun u => G (t, u)) p volume :=
    (nrm (ms t).aestronglyMeasurable).symm
  have Na : ∫⁻ t, a t ^ (6 / 5 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (6 / 5 : ℝ) := by
    simp only [a, ← ENNReal.rpow_mul]
    norm_num
    rw [← P_mp.lintegral_comp_emb P_emb]
    exact (lintegral_prod _ (mG.eNorm.pow_const _).aemeasurable).symm
  set N := ∫⁻ x, ‖f x‖ₑ ^ (6 / 5 : ℝ) with hN
  -- the bound for one pair of slices
  have pairB : ∀ᵐ t, ∀ᵐ t', ‖∫ v, A (t - t') (fun u => G (t, u)) v * conj (G (t', v))‖ₑ ≤
      B * (a t * (w (t - t') * a t')) := by
    filter_upwards [hG.prod_right_ae] with t ht
    have ne : ∀ᵐ t' : ℝ, t' ≠ t := by simp [ae_iff]
    filter_upwards [ne] with t' h
    have mA : AEMeasurable (fun v => ‖A (t - t') (fun u => G (t, u)) v‖ₑ) volume := by
      rw [A_op]
      exact (Interpolation.op_meas (k_meas _) (ms t)).measurable.eNorm.aemeasurable
    calc _ ≤ ∫⁻ v, ‖A (t - t') (fun u => G (t, u)) v‖ₑ * ‖G (t', v)‖ₑ := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
          refine lintegral_congr fun v => ?_
          rw [eNorm_mul, ← ofReal_norm (conj _), RCLike.norm_conj, ofReal_norm]
      _ ≤ (∫⁻ v, ‖A (t - t') (fun u => G (t, u)) v‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) *
          (∫⁻ v, ‖G (t', v)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5) : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume (by constructor <;> norm_num) mA
            (ms t').eNorm.aemeasurable
      _ = eLpNorm (A (t - t') fun u => G (t, u)) 6 volume * a t' := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (by rw [A_op]; exact (Interpolation.op_meas (k_meas _) (ms t)).aestronglyMeasurable)]
          simp only [a]
          norm_num
      _ ≤ (B * w (t - t') * a t) * a t' := by
          rw [ea t]
          gcongr
          exact hB _ (sub_ne_zero.2 h.symm) _ ht
      _ = _ := by ring
  calc ENNReal.ofReal (I f) = ‖(I f : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (I_nonneg f)]
    _ ≤ ∫⁻ t, ∫⁻ t', ‖∫ v, A (t - t') (fun u => G (t, u)) v * conj (G (t', v))‖ₑ := by
        rw [bilinear hf]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun t => eNorm_integral_le_lintegral_eNorm _)
    _ ≤ ∫⁻ t, ∫⁻ t', B * (a t * (w (t - t') * a t')) :=
        lintegral_mono_ae (pairB.mono fun t ht => lintegral_mono_ae ht)
    _ = B * ∫⁻ t, a t * J a t := by
        have mw (t : ℝ) : Measurable fun t' => w (t - t') * a t' :=
          (w_meas.comp (measurable_const.sub measurable_id)).mul ma
        have mJ : Measurable (J a) := Measurable.lintegral_prod_right
          ((w_meas.comp (measurable_fst.sub measurable_snd)).mul (ma.comp measurable_snd))
        refine (lintegral_congr fun t => ?_).trans (lintegral_const_mul _ (ma.mul mJ))
        rw [lintegral_const_mul _ ((mw t).const_mul _), lintegral_const_mul _ (mw t)]; rfl
    _ ≤ B * (N ^ (5 / 6 : ℝ) * (D * N ^ (5 : ℝ)) ^ (1 / 6 : ℝ)) := by
        have mJ : Measurable (J a) := Measurable.lintegral_prod_right
          ((w_meas.comp (measurable_fst.sub measurable_snd)).mul (ma.comp measurable_snd))
        gcongr
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 6 / 5) (q := 6)
          (by constructor <;> norm_num) ma.aemeasurable mJ.aemeasurable).trans ?_
        rw [Na, show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num]
        gcongr
        rw [← Na]
        exact hD a ma
    _ = _ := by
        rw [nrm mf.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
        have : N ^ (5 / 6 * 2 : ℝ) = N ^ (5 / 6 : ℝ) * N ^ (5 * (1 / 6) : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
        rw [this]; ring

end
end Arche.Lessons.Multipliers.Arc
