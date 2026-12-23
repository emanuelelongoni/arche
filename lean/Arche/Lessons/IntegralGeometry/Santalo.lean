import Arche.Lessons.IntegralGeometry.SharedB
import Arche.Lessons.IntegralGeometry.Body
import Arche.Lessons.IntegralGeometry.LineMeasure

/-!
# Mean values for random chords (`geo.integral.santalo`)
-/

namespace Arche.Lessons.IntegralGeometry.Santalo
open Set Real MeasureTheory Lines Body SharedB
open LineMeasure (setLIntegral_shift)
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

/-- Step 1, part (a): the integral of the lengths of the chords is `π A(K)`. -/
theorem lengths {K : Set Plane} (hK : IsBody K) :
    ∫⁻ l, σ K l ∂μ = ENNReal.ofReal (π * A K) := by
  rw [lintegral_μ (measurable_σ hK.measurableSet)]
  simp_rw [lintegral_slice hK.measurableSet]
  rw [setLIntegral_const,volume_Ico,sub_zero,ENNReal.ofReal_mul pi_pos.le,ofReal_A hK,mul_comm]

/-! ### Step 2: two points on one line -/

lemma ofReal_interval {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall h0))).symm

/-- The integral of `t' - t` over the pairs `t < t'` in `[a,b]`, with `t' = t + r`. -/
lemma pairs_Icc {a b : ℝ} (h : a ≤ b) :
    ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r *
      ((Icc a b).indicator 1 t * (Icc a b).indicator 1 (t+r)) = ENNReal.ofReal ((b-a)^3/6) := by
  have inner (t : ℝ) : ∫⁻ r in Ioi 0, ENNReal.ofReal r *
      ((Icc a b).indicator 1 t * (Icc a b).indicator 1 (t+r)) =
      (Icc a b).indicator (fun t => ENNReal.ofReal ((b-t)^2/2)) t := by
    by_cases ht : t ∈ Icc a b
    · have e : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal r *
          ((Icc a b).indicator 1 t * (Icc a b).indicator 1 (t+r)) =
          (Icc 0 (b-t)).indicator (fun r => ENNReal.ofReal r) r := by
        intro r hr
        have hr' : 0 < r := hr
        by_cases h1 : r ≤ b-t
        · have : t+r ∈ Icc a b := ⟨by linarith [ht.1],by linarith⟩
          rw [indicator_of_mem ht,indicator_of_mem this,
            indicator_of_mem (show r ∈ Icc 0 (b-t) from ⟨hr'.le,h1⟩)]; simp
        · have : t+r ∉ Icc a b := fun h => h1 (by linarith [h.2])
          rw [indicator_of_notMem this,
            indicator_of_notMem (show r ∉ Icc 0 (b-t) from fun h => h1 h.2)]; simp
      rw [setLIntegral_congr_fun measurableSet_Ioi e,setLIntegral_indicator measurableSet_Icc,
        indicator_of_mem ht]
      have e2 : (Icc 0 (b-t) ∩ Ioi 0 : Set ℝ) = Ioc 0 (b-t) := by
        ext x; simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]; tauto
      rw [e2,setLIntegral_congr Ioc_ae_eq_Icc,ofReal_interval (f := fun x => x) (by linarith [ht.2])
        continuous_id (fun x hx => hx.1)]
      simp
    · simp [indicator_of_notMem ht]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Icc,ofReal_interval h (by fun_prop)
    (fun x _ => by positivity)]
  congr 1
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left (fun x => x^2),
    integral_pow]
  norm_num
  ring

/-- Step 2 for a compact interval, possibly empty. -/
theorem pairs {J : Set ℝ} (hc : IsCompact J) (hv : Convex ℝ J) :
    ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r * (J.indicator 1 t * J.indicator 1 (t+r)) =
      volume J^3/6 := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · simp
  have e : J = Icc (sInf J) (sSup J) := eq_Icc_of_connected_compact ⟨hne,hv.isPreconnected⟩ hc
  have hle : sInf J ≤ sSup J := csInf_le_csSup hne hc.bddBelow hc.bddAbove
  generalize sInf J = a at e hle
  generalize sSup J = b at e hle
  subst e
  rw [pairs_Icc hle,volume_Icc,← ENNReal.ofReal_pow (sub_nonneg.mpr hle),
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-! ### Step 3 -/

lemma isLine_range (x y : Plane) (h : y - x ≠ 0) : IsLine (range fun t : ℝ => x + t • (y-x)) :=
  ⟨x,y-x,h,rfl⟩

/-- The line `ℓ(x,y)` through `x ≠ y`. For `x = y` the value is of no importance. -/
def through (x y : Plane) : Line :=
  open Classical in
  if h : y - x ≠ 0 then ⟨range fun t : ℝ => x + t • (y-x),isLine_range x y h⟩ else mk 0 0

lemma through_val {x y : Plane} (h : y - x ≠ 0) :
    (through x y).1 = range fun t : ℝ => x + t • (y-x) :=
  congrArg Subtype.val (dite_eq_left h)

lemma mem_through {x y : Plane} (h : x ≠ y) : x ∈ (through x y).1 ∧ y ∈ (through x y).1 := by
  rw [through_val (sub_ne_zero.mpr h.symm)]
  exact ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩

/-- The point `x` in the coordinates of the direction `θ`. -/
lemma chart_inner (θ : ℝ) (x : Plane) : chart θ ⟪x,u θ⟫ ⟪x,u (θ+π/2)⟫ = x := by
  have h := sin_sq_add_cos_sq θ
  rw [inner_u,inner_u]
  apply plane_ext
  · simp [chart,cos_add_pi_div_two,sin_add_pi_div_two]; linear_combination x 0*h
  · simp [chart,cos_add_pi_div_two,sin_add_pi_div_two]; linear_combination x 1*h

lemma through_eq (x : Plane) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    through x (x + r • u (θ+π/2)) = mk θ ⟪x,u θ⟫ := by
  have hne : u (θ+π/2) ≠ 0 := fun h => by simpa [h] using norm_u (θ+π/2)
  have h : x + r • u (θ+π/2) - x ≠ 0 := by
    rw [add_sub_cancel_left]; exact smul_ne_zero hr.ne' hne
  apply Subtype.ext
  rw [through_val h]
  change _ = lineSet θ _
  rw [lineSet_eq_range]
  have hx := chart_inner θ x
  generalize ⟪x,u θ⟫ = p at hx ⊢
  generalize ⟪x,u (θ+π/2)⟫ = s at hx
  subst hx
  ext z; constructor
  · rintro ⟨t,rfl⟩; exact ⟨s+t*r,by simp only [chart]; module⟩
  · rintro ⟨t,rfl⟩
    refine ⟨(t-s)/r,?_⟩
    simp only [chart,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne']
    module

lemma isCompact_slice {K : Set Plane} (hK : IsBody K) (θ p : ℝ) : IsCompact (slice K θ p) :=
  (isometry_chart θ p).isClosedEmbedding.isCompact_preimage hK.1

lemma convex_slice {K : Set Plane} (hK : IsBody K) (θ p : ℝ) : Convex ℝ (slice K θ p) := by
  intro s hs t ht a b ha hb hab
  have := hK.2 hs ht ha hb hab
  change chart θ p _ ∈ K
  convert this using 1
  unfold chart
  obtain rfl : b = 1-a := by linarith
  simp only [smul_eq_mul]
  module

/-- Step 3, part (b), for every measurable `F` on the lines. -/
theorem two_points {K : Set Plane} (hK : IsBody K) {F : Line → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in K, ∫⁻ y in K, F (through x y) = 3⁻¹ * ∫⁻ l, σ K l^3 * F l ∂μ := by
  have hKm := hK.measurableSet
  let I : Plane → ℝ≥0∞ := K.indicator 1
  have hI : Measurable I := measurable_one.indicator hKm
  have hu := continuous_u
  -- the function in the coordinates of `x`, the direction and the distance
  let H : Plane → ℝ → ℝ → ℝ≥0∞ := fun x θ r =>
    ENNReal.ofReal r * (I x * I (x + r • u (θ+π/2)) * F (mk θ ⟪x,u θ⟫))
  have hG (x : Plane) : Measurable fun q : ℝ × ℝ =>
      I (x + q.2 • u (q.1+π/2)) * F (mk q.1 ⟪x,u q.1⟫) :=
    (mcomp hI (Continuous.measurable (by fun_prop))).mul
      (mcomp (mcomp hF measurable_mkP) (g := fun q : ℝ × ℝ => (q.1,⟪x,u q.1⟫))
        (Continuous.measurable (by fun_prop)))
  have hH : Measurable fun q : (Plane × ℝ) × ℝ => H q.1.1 q.1.2 q.2 := by
    refine (by fun_prop : Measurable fun q : (Plane × ℝ) × ℝ => ENNReal.ofReal q.2).mul
      (((mcomp hI (by fun_prop)).mul (mcomp hI (Continuous.measurable (by fun_prop)))).mul
      (mcomp (mcomp hF measurable_mkP) (g := fun q : (Plane × ℝ) × ℝ => (q.1.2,⟪q.1.1,u q.1.2⟫))
        (Continuous.measurable (by fun_prop))))
  -- polar coordinates around `x`
  have h1 (x : Plane) : I x * ∫⁻ y in K, F (through x y) =
      ∫⁻ θ in Ico 0 (2*π), ∫⁻ r in Ioi 0, H x θ r := by
    have hper : Function.Periodic (fun φ => ∫⁻ r in Ioi 0, ENNReal.ofReal r *
        (I (x + r • u φ) * F (mk (φ-π/2) ⟪x,u (φ-π/2)⟫))) (2*π) := fun φ => by
      simp only [add_sub_right_comm φ (2*π) (π/2),u_add_two_pi,mk_add_two_pi]
    have hpol := lintegral_polar (g := fun z => I (x+z) * F (through x (x+z)))
      (G := fun φ r => I (x + r • u φ) * F (mk (φ-π/2) ⟪x,u (φ-π/2)⟫))
      (by
        have := mcomp (hG x) (g := fun q : ℝ × ℝ => (q.1-π/2,q.2)) (by fun_prop)
        simpa only [sub_add_cancel] using this)
      (fun φ r => by simp only [add_sub_right_comm φ (2*π) (π/2),u_add_two_pi,mk_add_two_pi])
      (fun φ r hr => by
        have := through_eq x (φ-π/2) hr
        rw [sub_add_cancel] at this
        simp only [this])
    rw [← setLIntegral_shift hper (π/2)] at hpol
    simp only [add_sub_cancel_right] at hpol
    have e : ∫⁻ y in K, F (through x y) = ∫⁻ z, I (x+z) * F (through x (x+z)) := by
      rw [lintegral_add_left_eq_self (fun y => I y * F (through x y)) x,
        ← lintegral_indicator hKm]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ K <;> simp [I,hy]
    rw [e,hpol,← lintegral_const_mul' _ _ (by by_cases hx : x ∈ K <;> simp [I,hx])]
    apply lintegral_congr
    intro θ
    rw [← lintegral_const_mul' _ _ (by by_cases hx : x ∈ K <;> simp [I,hx])]
    apply lintegral_congr
    intro r
    simp only [H]; ring
  have h2 : ∫⁻ x in K, ∫⁻ y in K, F (through x y) =
      ∫⁻ x, ∫⁻ θ in Ico 0 (2*π), ∫⁻ r in Ioi 0, H x θ r := by
    rw [← lintegral_indicator hKm]
    apply lintegral_congr
    intro x
    rw [← h1]
    by_cases hx : x ∈ K <;> simp [I,hx]
  -- exchange the integrations over `x` and the direction
  have h3 : Measurable fun q : Plane × ℝ => ∫⁻ r in Ioi 0, H q.1 q.2 r := hH.lintegral_prod_right
  rw [h2,lintegral_lintegral_swap h3.aemeasurable]
  -- coordinates of `x` for a fixed direction
  have h4 (θ : ℝ) : ∫⁻ x, ∫⁻ r in Ioi 0, H x θ r = 6⁻¹ * ∫⁻ p, σ K (mk θ p)^3 * F (mk θ p) := by
    rw [lintegral_chart θ (mcomp h3 (by fun_prop : Measurable fun x : Plane => (x,θ))),
      ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_congr
    intro p
    have e (t : ℝ) : ∫⁻ r in Ioi 0, H (chart θ p t) θ r =
        (∫⁻ r in Ioi 0, ENNReal.ofReal r * ((slice K θ p).indicator 1 t *
          (slice K θ p).indicator 1 (t+r))) * F (mk θ p) := by
      have hs : MeasurableSet (slice K θ p) := (isCompact_slice hK θ p).measurableSet
      have hs1 : Measurable ((slice K θ p).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
      rw [← lintegral_mul_const]
      · apply lintegral_congr
        intro r
        simp only [H,chart_add,inner_chart,← mul_assoc]
        rfl
      · exact (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r).mul
          (measurable_const.mul (mcomp hs1 (by fun_prop)))
    simp_rw [e]
    have hs : MeasurableSet (slice K θ p) := (isCompact_slice hK θ p).measurableSet
    have hs1 : Measurable ((slice K θ p).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
    rw [lintegral_mul_const,pairs (isCompact_slice hK θ p) (convex_slice hK θ p),σ_mk,
      ENNReal.div_eq_inv_mul,mul_assoc]
    have : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2 * ((slice K θ p).indicator 1 q.1 *
        (slice K θ p).indicator 1 (q.1+q.2)) :=
      (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2).mul
        ((mcomp hs1 measurable_fst).mul (mcomp hs1 (by fun_prop)))
    exact this.lintegral_prod_right
  simp_rw [h4]
  have hsF : Measurable fun l => σ K l^3 * F l := ((measurable_σ hKm).pow_const 3).mul hF
  rw [lintegral_const_mul' _ _ (by simp),lintegral_μ_two_pi hsF,← mul_assoc]
  congr 1
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- Certifies `geo.integral.santalo.proof`, both parts. -/
theorem santalo {K : Set Plane} (hK : IsBody K) :
    ∫⁻ l, σ K l ∂μ = ENNReal.ofReal (π * A K) ∧
    ∀ F : Line → ℝ≥0∞, Measurable F →
      ∫⁻ x in K, ∫⁻ y in K, F (through x y) = 3⁻¹ * ∫⁻ l, σ K l^3 * F l ∂μ :=
  ⟨lengths hK,fun _ hF => two_points hK hF⟩

end
end Arche.Lessons.IntegralGeometry.Santalo
