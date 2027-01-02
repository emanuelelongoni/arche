import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Radial
import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Ratio
import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Transform
import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Numeric

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Cutoffs
open MeasureTheory ProbabilityTheory Set Real Radial Ratio Numeric
open scoped ENNReal

/-- Independent standard normal vectors, denominator first. -/
def joint (j k : ℕ) := (stdGaussian (E k)).prod (stdGaussian (E j))

def statistic (j k : ℕ) (z : E k × E j) : ℝ :=
  (‖z.2‖^2 / (j:ℝ)) / (‖z.1‖^2 / (k:ℝ))

def chance (j k : ℕ) (t : ℝ) :=
  (joint j k).real {z | t < statistic j k z}

lemma radialRatio (j k h : ℕ) (hj : 0 < j) (hk : 0 < k) (he : j+k = 2*h) :
    ∃ C : ℝ≥0∞, ∀ g : ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ z, g (‖z.2‖ / ‖z.1‖) ∂joint j k) =
    C * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u^(j-1)/(1+u^2)^h) * g u := by
  obtain ⟨a,_,af,ha⟩ := radial j hj
  obtain ⟨b,_,_,hb⟩ := radial k hk
  refine ⟨b * a * (∫⁻ r in Ioi (0:ℝ), weight (j+k) r),fun g hg => ?_⟩
  let f (y : ℝ) := ∫⁻ x : E j, g (‖x‖ / y) ∂stdGaussian (E j)
  have mf : Measurable f := by
    unfold f
    apply Measurable.lintegral_prod_right
    exact hg.comp (by fun_prop)
  rw [joint,lintegral_prod _ (by fun_prop)]
  change (∫⁻ y, f ‖y‖ ∂stdGaussian (E k)) = _
  rw [hb f mf,mul_assoc,← ratio j k h hj hk he g hg, mul_assoc,
    ← lintegral_const_mul' a _ af.ne]
  congr 1
  apply lintegral_congr
  intro y
  have e : f y = a * ∫⁻ x in Ioi (0:ℝ), weight j x * g (x/y) :=
    ha (fun x => g (x/y)) (by fun_prop)
  rw [e,mul_left_comm]
  rfl

lemma normalized (j k h : ℕ) (hj : 0 < j) (hk : 0 < k) (he : j+k = 2*h)
    (triple : k = 3*j) (c : ℝ≥0∞) (p : ℝ → ℝ)
    (formula : ∀ t, 0 ≤ t → Transform.tail j h t = c * ENNReal.ofReal (p t))
    (nonneg : ∀ t, 0 ≤ t → 0 ≤ p t) (zero : p 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    chance j k t = p t := by
  obtain ⟨C,H⟩ := radialRatio j k h hj hk he
  have norm : C * c = 1 := by
    have e := H (fun _ => 1) measurable_const
    have eq : Transform.tail j h 0 =
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (u^(j-1)/(1+u^2)^h) * 1 := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have up : 0 < u := hu
      simp only [ite_eq_left (by positivity : 0 < 3*u^2)]
    rw [← eq,formula 0 le_rfl,zero,ENNReal.ofReal_one,mul_one] at e
    simpa [joint] using e.symm
  let S := {z : E k × E j | t < statistic j k z}
  have ms : MeasurableSet S := by unfold S statistic; measurability
  let g (u : ℝ) : ℝ≥0∞ := if t < 3*u^2 then 1 else 0
  have mg : Measurable g := Measurable.ite (measurableSet_lt measurable_const (by fun_prop : Measurable fun u : ℝ => 3*u^2)) measurable_const measurable_const
  have eq : S.indicator (1 : E k × E j → ℝ≥0∞) = fun z => g (‖z.2‖ / ‖z.1‖) := by
    ext z
    have jp : (j:ℝ) ≠ 0 := by positivity
    have e : statistic j k z = 3 * (‖z.2‖ / ‖z.1‖)^2 := by
      unfold statistic
      rw [show (k : ℝ) = 3*j by exact_mod_cast triple]
      by_cases hz : ‖z.1‖ = 0
      · simp [hz]
      field_simp
    simp [S, Set.indicator, g, e]
  have e := H g mg
  rw [← eq,lintegral_indicator_one ms] at e
  change joint j k S = C * Transform.tail j h t at e
  rw [formula t ht,← mul_assoc,norm,one_mul] at e
  exact congrArg ENNReal.toReal e |>.trans (ENNReal.toReal_ofReal (nonneg t ht))

lemma first (t : ℝ) (ht : 0 ≤ t) : chance 1 3 t = p t :=
  normalized 1 3 2 (by decide) (by decide) rfl rfl _ p Transform.one
    Transform.one_nonneg (by simp [p]) t ht

lemma second (t : ℝ) (ht : 0 ≤ t) : chance 2 6 t = q t :=
  normalized 2 6 4 (by decide) (by decide) rfl rfl _ q Transform.two
    Transform.two_nonneg (by simp [q]) t ht

theorem certificate :
    (∃ x : ℝ, 10.125 < x ∧ x < 10.135 ∧ chance 1 3 x = 0.05) ∧
    (∃ x : ℝ, 5.135 < x ∧ x < 5.145 ∧ chance 2 6 x = 0.05) ∧
    0.0499 < chance 1 3 10.13 ∧ chance 1 3 10.13 < 0.05 ∧
    0.05 < chance 2 6 5.14 ∧ chance 2 6 5.14 < 0.0501 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Numeric.limits
  have cp : ContinuousOn p (Icc 10.125 10.135) := by
    intro x hx
    have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    unfold p
    fun_prop (disch := positivity)
  have cq : ContinuousOn q (Icc 5.135 5.145) := by
    intro x hx
    have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    unfold q
    fun_prop (disch := positivity)
  obtain ⟨x,⟨xl,xr⟩,ex⟩ := intermediate_value_Ioo' (by norm_num) cp
    (show (0.05:ℝ) ∈ Ioo (p 10.135) (p 10.125) from ⟨b,a⟩)
  obtain ⟨y,⟨yl,yr⟩,ey⟩ := intermediate_value_Ioo' (by norm_num) cq
    (show (0.05:ℝ) ∈ Ioo (q 5.145) (q 5.135) from ⟨f,e⟩)
  rw [first 10.13 (by norm_num),second 5.14 (by norm_num)]
  exact ⟨⟨x,xl,xr,(first x (by linarith)).trans ex⟩,
    ⟨y,yl,yr,(second y (by linarith)).trans ey⟩,c,d,g,h⟩

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Cutoffs

