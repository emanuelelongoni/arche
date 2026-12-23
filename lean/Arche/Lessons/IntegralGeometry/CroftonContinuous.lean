import Arche.Lessons.IntegralGeometry.Lines
import Arche.Lessons.IntegralGeometry.SharedB

/-!
# Length from intersections for every continuous curve (`geo.integral.crofton`)
-/

namespace Arche.Lessons.IntegralGeometry.CroftonContinuous
open Set Real MeasureTheory Filter Lines SharedB
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

/-- The number `n(ℓ)` of the `t ∈ [a,b]` with `γ t ∈ ℓ`, with values in `[0,∞]`. -/
def n (γ : ℝ → Plane) (a b : ℝ) (l : Line) : ℝ≥0∞ :=
  {t ∈ Icc a b | γ t ∈ l.1}.encard.toENNReal

/-- The length `L(γ)`: the supremum of the lengths of the inscribed polygons. -/
def length (γ : ℝ → Plane) (a b : ℝ) : ℝ≥0∞ := eVariationOn γ (Icc a b)

lemma n_mk (γ : ℝ → Plane) (a b θ p : ℝ) :
    n γ a b (mk θ p) = Curves.Crofton.multiplicity (fun t => ⟪γ t,u θ⟫) a b p := rfl

/-- A function of lines is measurable if it is so in coordinates. -/
lemma measurable_of_mkP {α : Type*} [MeasurableSpace α] {F : Line → α}
    (h : Measurable (F ∘ mkP)) : Measurable F := by
  intro S hS
  rw [measurableSet_iff]
  exact (measurable_fst measurableSet_Ico).inter (h hS)

/-- The function `n` is measurable, as a limit of the numbers `n_k`. -/
lemma measurable_n {a b : ℝ} (hab : a < b) {γ : ℝ → Plane} (hc : ContinuousOn γ (Icc a b)) :
    Measurable (n γ a b) := by
  apply measurable_of_mkP
  let γ' : ℝ → ℂ := fun t => ((γ t 0 : ℝ) : ℂ) + ((γ t 1 : ℝ) : ℂ) * Complex.I
  have hc' : ContinuousOn γ' (Icc a b) := by
    have h (i : Fin 2) : ContinuousOn (fun t => γ t i) (Icc a b) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hc
    exact (Complex.continuous_ofReal.comp_continuousOn (h 0)).add
      ((Complex.continuous_ofReal.comp_continuousOn (h 1)).mul continuousOn_const)
  convert Curves.Crofton.joint hab γ' hc' using 1
  funext q
  change n γ a b (mk q.1 q.2) = _
  rw [n_mk]
  unfold Function.uncurry Curves.Crofton.hits
  congr 1
  funext t
  simp [γ',Curves.Crofton.proj,inner_u]

/-- The integral of `|⟨v,u_θ⟩|` over the directions is `2|v|`. -/
lemma directions (v : Plane) : (∫⁻ θ in Ico 0 π, ENNReal.ofReal |⟪v,u θ⟫|) = 2 * ENNReal.ofReal ‖v‖ := by
  obtain ⟨φ,h⟩ := exists_polar v
  have e (θ : ℝ) : ⟪v,u θ⟫ = ‖v‖ * cos (θ - φ) := by
    conv_lhs => rw [h]
    rw [inner_u,cos_sub]
    simp only [PiLp.smul_apply,smul_eq_mul,u_zero,u_one]
    ring
  simp_rw [e]
  rw [setLIntegral_congr Ico_ae_eq_Icc,← Curves.Crofton.posIntegral
    (f := fun θ => |‖v‖ * cos (θ-φ)|) pi_pos.le (by fun_prop) (fun _ => abs_nonneg _),
    Curves.Crofton.angular _ _ (norm_nonneg _),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]

/-- Step 3 for the divisions into halves. -/
lemma sums (k : ℕ) (a b : ℝ) (γ : ℝ → Plane) :
    (∫⁻ θ in Ico 0 π, V k a b (fun t => ⟪γ t,u θ⟫)) = 2 * V k a b γ := by
  unfold V
  have hu := continuous_u
  rw [lintegral_finsetSum _ (fun i _ => Continuous.measurable (by fun_prop)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [edist_dist (γ _),dist_eq_norm,← directions]
  apply lintegral_congr
  intro θ
  rw [edist_dist,Real.dist_eq,inner_sub_left]

/-- Certifies `geo.integral.crofton.proof`: `L(γ) = ½ ∫ n dμ` in `[0,∞]` for every continuous
curve in the plane. -/
theorem crofton {a b : ℝ} (hab : a < b) (γ : ℝ → Plane) (hc : ContinuousOn γ (Icc a b)) :
    length γ a b = 2⁻¹ * ∫⁻ l, n γ a b l ∂μ := by
  have hg (θ : ℝ) : ContinuousOn (fun t => ⟪γ t,u θ⟫) (Icc a b) := hc.inner continuousOn_const
  have hu := continuous_u
  have key : (∫⁻ l, n γ a b l ∂μ) = 2 * length γ a b := by
    rw [lintegral_μ (measurable_n hab hc)]
    simp_rw [n_mk,banach hab (hg _),← iSup_V hab _ (hg _)]
    rw [lintegral_iSup]
    · simp_rw [sums]
      rw [← ENNReal.mul_iSup,iSup_V hab γ hc]; rfl
    · intro k
      unfold V
      exact Continuous.measurable (by fun_prop)
    · intro i j h θ
      exact V_mono a b _ h
  rw [key,← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]

/-- The remark: a rectifiable curve meets almost every line only finitely often. -/
theorem finite {a b : ℝ} (hab : a < b) (γ : ℝ → Plane) (hc : ContinuousOn γ (Icc a b))
    (hL : length γ a b ≠ ∞) : ∀ᵐ l ∂μ, {t ∈ Icc a b | γ t ∈ l.1}.Finite := by
  have h : (∫⁻ l, n γ a b l ∂μ) ≠ ∞ := by
    intro h
    rw [crofton hab γ hc,h] at hL
    exact hL (ENNReal.mul_top (by simp))
  filter_upwards [ae_lt_top (measurable_n hab hc) h] with l hl
  rw [n,ENat.toENNReal_lt_top] at hl
  exact encard_lt_top_iff.mp hl

end
end Arche.Lessons.IntegralGeometry.CroftonContinuous
