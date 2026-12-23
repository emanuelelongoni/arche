import Arche.Lessons.IntegralGeometry.LineMeasure
import Arche.Lessons.IntegralGeometry.SharedA
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Three rules for a random chord (`geo.integral.false-bertrand.witness`)

A rule for a random chord of the unit circle is the law `Q` of its two end points.
-/

namespace Arche.Lessons.IntegralGeometry.Bertrand
open Set Real MeasureTheory Lines ProbabilityTheory
open LineMeasure (setLIntegral_shift Invariant FiniteOnDiscs eq_smul_μ)
open SharedA (meets mk_mem_meets measurableSet_meets)
open scoped ENNReal Topology RealInnerProductSpace NNReal
noncomputable section

/-- A probability law on pairs of different points of the unit circle that is unchanged by all
rotations around the centre. -/
structure IsRule (Q : Measure (Plane × Plane)) : Prop where
  prob : IsProbabilityMeasure Q
  chord : ∀ᵐ q ∂Q, ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ q.1 ≠ q.2
  rotation : ∀ α : ℝ, Q.map (fun q => (rot α q.1,rot α q.2)) = Q

/-- The event that the chord is longer than `√3`. -/
def long : Set (Plane × Plane) := {q | √3 < dist q.1 q.2}

lemma measurableSet_long : MeasurableSet long :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

lemma mcomp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f (g x) := hf.comp hg

/-! ### The length of a chord -/

lemma half {r : ℝ} (h0 : 0 ≤ r) : √3 < 2*√(1-r^2) ↔ r < 1/2 := by
  rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp,← sqrt_mul (by norm_num),
    sqrt_lt_sqrt_iff (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- The two end points of the chord orthogonal to `u θ` at the distance `r` from the centre. -/
def chordAt (θ r : ℝ) : Plane × Plane :=
  (r • u θ + √(1-r^2) • u (θ+π/2),r • u θ - √(1-r^2) • u (θ+π/2))

lemma ortho (θ a b : ℝ) : ‖a • u θ + b • u (θ+π/2)‖^2 = a^2+b^2 := by
  rw [norm_sq]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u_zero,u_one,cos_add_pi_div_two,
    sin_add_pi_div_two]
  linear_combination (a^2+b^2)*sin_sq_add_cos_sq θ

/-- `chordAt θ r` consists of points of the circle on the line `ℓ_{θ,r}`. -/
lemma chordAt_mem {θ r : ℝ} (h : r^2 ≤ 1) :
    ‖(chordAt θ r).1‖ = 1 ∧ ‖(chordAt θ r).2‖ = 1 ∧
    (chordAt θ r).1 ∈ (mk θ r).1 ∧ (chordAt θ r).2 ∈ (mk θ r).1 := by
  have hs := sq_sqrt (sub_nonneg.mpr h)
  have e : (chordAt θ r).2 = r • u θ + (-√(1-r^2)) • u (θ+π/2) := by
    rw [neg_smul,← sub_eq_add_neg]; rfl
  have g1 : ‖(chordAt θ r).1‖^2 = 1 := by
    change ‖r • u θ + √(1-r^2) • u (θ+π/2)‖^2 = 1
    rw [ortho,hs]; ring
  have g2 : ‖(chordAt θ r).2‖^2 = 1 := by rw [e,ortho,neg_sq,hs]; ring
  refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp g1,
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp g2,?_,?_⟩
  · change _ ∈ lineSet θ r
    rw [lineSet_eq_range]; exact ⟨_,rfl⟩
  · change _ ∈ lineSet θ r
    rw [lineSet_eq_range,e]; exact ⟨_,rfl⟩

/-- The distance of the centre from the line `ℓ_{θ,p}`. -/
lemma infDist_mk (θ p : ℝ) : Metric.infDist 0 (mk θ p).1 = |p| := by
  have mem : p • u θ ∈ (mk θ p).1 := by
    change ⟪p • u θ,u θ⟫ = p
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; simp
  apply le_antisymm
  · simpa [norm_smul] using Metric.infDist_le_dist_of_mem (x := (0:Plane)) mem
  · apply (Metric.le_infDist ⟨_,mem⟩).mpr
    intro y hy
    have h1 := abs_real_inner_le_norm y (u θ)
    rw [show ⟪y,u θ⟫ = p from hy] at h1
    simpa using h1

/-- A chord at the distance `r` from the centre has the length `2√(1-r²)`, so it is longer
than `√3` if and only if `r < 1/2`. -/
theorem chord_length (l : Line) {X Y : Plane} (hX : X ∈ l.1) (hY : Y ∈ l.1) (h1 : ‖X‖ = 1)
    (h2 : ‖Y‖ = 1) (hne : X ≠ Y) :
    dist X Y = 2*√(1-(Metric.infDist 0 l.1)^2) ∧ (√3 < dist X Y ↔ Metric.infDist 0 l.1 < 1/2) := by
  suffices h : dist X Y = 2*√(1-(Metric.infDist 0 l.1)^2) from
    ⟨h,by rw [h]; exact half Metric.infDist_nonneg⟩
  obtain ⟨θ,p,rfl⟩ := exists_mk l
  rw [infDist_mk,sq_abs]
  change _ ∈ lineSet θ p at hX hY
  rw [lineSet_eq_range] at hX hY
  obtain ⟨s,rfl⟩ := hX
  obtain ⟨t,rfl⟩ := hY
  simp only at h1 h2 hne ⊢
  have e1 := ortho θ p s
  have e2 := ortho θ p t
  rw [h1] at e1; rw [h2] at e2
  have hst : s ≠ t := by rintro rfl; exact hne rfl
  have h3 : t = -s := by
    have : (s-t)*(s+t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h|h
    · exact absurd (sub_eq_zero.mp h) hst
    · linarith
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,norm_u,h3,
    show 1-p^2 = s^2 by linarith,sqrt_sq_eq_abs,Real.norm_eq_abs,sub_neg_eq_add,← two_mul,
    abs_mul,abs_two,mul_one]

lemma chordAt_long {θ r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (chordAt θ r).1 ≠ (chordAt θ r).2 ∧ (chordAt θ r ∈ long ↔ r < 1/2) := by
  have hr : r^2 < 1 := by nlinarith
  obtain ⟨n1,n2,m1,m2⟩ := chordAt_mem (θ := θ) hr.le
  have hne : (chordAt θ r).1 ≠ (chordAt θ r).2 := by
    intro h
    have e : (2*√(1-r^2)) • u (θ+π/2) = 0 := by
      have := sub_eq_zero.mpr h
      rw [← this]; unfold chordAt; simp only; module
    have : 0 < √(1-r^2) := sqrt_pos.mpr (by linarith)
    rcases smul_eq_zero.mp e with h|h
    · linarith
    · simpa [h] using norm_u (θ+π/2)
  refine ⟨hne,?_⟩
  have := (chord_length _ m1 m2 n1 n2 hne).2
  rwa [infDist_mk,abs_of_nonneg h0] at this

/-! ### Uniform choices -/

/-- The uniform law of an angle in `[0,2π)`. -/
def U : Measure ℝ := cond volume (Ico 0 (2*π))
/-- The uniform law of a number in `[0,1]`. -/
def W : Measure ℝ := cond volume (Icc 0 1)
/-- The uniform law of a point of the disc. -/
def D : Measure Plane := cond volume (Metric.closedBall 0 1)

instance : IsProbabilityMeasure U := cond_isProbabilityMeasure_of_finite
  (by simp [pi_pos]) (by rw [volume_Ico]; exact ENNReal.ofReal_ne_top)
instance : IsProbabilityMeasure W := cond_isProbabilityMeasure_of_finite (by simp) (by simp)
instance : IsProbabilityMeasure D := cond_isProbabilityMeasure_of_finite
  (Metric.measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne

lemma lintegral_U (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂U = (ENNReal.ofReal (2*π))⁻¹ * ∫⁻ x in Ico 0 (2*π), f x := by
  unfold U ProbabilityTheory.cond
  rw [lintegral_smul_measure]; simp

lemma lintegral_W (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂W = ∫⁻ x in Icc 0 1, f x := by
  unfold W ProbabilityTheory.cond
  rw [lintegral_smul_measure]; simp

lemma U_shift {f : ℝ → ℝ≥0∞} (hf : Function.Periodic f (2*π)) (α : ℝ) :
    ∫⁻ x, f (x+α) ∂U = ∫⁻ x, f x ∂U := by
  rw [lintegral_U,lintegral_U,setLIntegral_shift hf]

lemma continuous_rots (α : ℝ) : Continuous fun q : Plane × Plane => (rot α q.1,rot α q.2) := by
  have := (rot α).continuous
  fun_prop

/-- Invariance is tested on nonnegative functions. -/
lemma map_eq_of {Q : Measure (Plane × Plane)} {T : Plane × Plane → Plane × Plane}
    (hT : Measurable T)
    (h : ∀ F : Plane × Plane → ℝ≥0∞, Measurable F → ∫⁻ q, F (T q) ∂Q = ∫⁻ q, F q ∂Q) :
    Q.map T = Q := by
  ext S hS
  have := h (S.indicator 1) (measurable_one.indicator hS)
  rw [← lintegral_map (measurable_one.indicator hS) hT,lintegral_indicator_one hS,
    lintegral_indicator_one hS] at this
  exact this

/-! ### Two random end points -/

/-- First rule: two independent uniform points of the circle. -/
def Q₁ : Measure (Plane × Plane) := (U.prod U).map fun q => (u q.1,u q.2)

lemma continuous_ends : Continuous fun q : ℝ × ℝ => (u q.1,u q.2) := by
  have := continuous_u
  fun_prop

lemma lintegral_Q₁ {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂Q₁ = ∫⁻ x, ∫⁻ y, F (u x,u y) ∂U ∂U := by
  rw [Q₁,lintegral_map hF continuous_ends.measurable,
    lintegral_prod _ (mcomp hF continuous_ends.measurable).aemeasurable]

/-- The smaller angle between `u x` and `u y`, seen from the centre. -/
lemma angle_u (x y : ℝ) : InnerProductGeometry.angle (u x) (u y) = arccos (cos (y-x)) := by
  have h : ⟪u x,u y⟫ = cos (y-x) := by rw [inner_u,cos_sub,u_zero,u_one]; ring
  unfold InnerProductGeometry.angle
  rw [norm_u,norm_u,mul_one,div_one,h]

lemma fold (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ico 0 (2*π), f (arccos (cos x)) = 2 * ∫⁻ x in Icc 0 π, f x := by
  have hp := pi_pos
  rw [← Ico_union_Ico_eq_Ico hp.le (by linarith : π ≤ 2*π),
    lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,two_mul (lintegral _ _),
    setLIntegral_congr Ico_ae_eq_Icc]
  congr 1
  · exact setLIntegral_congr_fun measurableSet_Icc fun x hx => by
      simp only [arccos_cos hx.1 hx.2]
  · have e : Ico π (2*π) = (fun x => 2*π-x) ⁻¹' Ioc 0 π := by
      ext x; simp only [mem_preimage,mem_Ico,mem_Ioc]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    have mp : MeasurePreserving (fun x : ℝ => 2*π-x) volume volume :=
      Measure.measurePreserving_sub_left volume _
    rw [← setLIntegral_congr Ioc_ae_eq_Icc,← mp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft (2*π)).measurableEmbedding f (Ioc 0 π),← e]
    apply setLIntegral_congr_fun measurableSet_Ico
    intro x hx
    simp only
    rw [← cos_two_pi_sub,arccos_cos (by linarith [hx.2]) (by linarith [hx.1])]

/-- The smaller angle between the two points is uniform in `[0,π]`. -/
theorem angle_uniform : pdf.IsUniform (fun q : Plane × Plane => InnerProductGeometry.angle q.1 q.2)
    (Icc 0 π) Q₁ volume := by
  have hm : Measurable fun q : Plane × Plane => InnerProductGeometry.angle q.1 q.2 := by
    unfold InnerProductGeometry.angle
    exact measurable_arccos.comp (by fun_prop)
  refine ⟨hm.aemeasurable,?_⟩
  ext S hS
  have hi : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS,lintegral_map hi hm,lintegral_Q₁ (mcomp hi hm)]
  simp only [angle_u]
  have h (x : ℝ) : ∫⁻ y, S.indicator (1 : ℝ → ℝ≥0∞) (arccos (cos (y-x))) ∂U =
      (ENNReal.ofReal π)⁻¹ * ∫⁻ y in Icc 0 π, S.indicator (1 : ℝ → ℝ≥0∞) y := by
    have hp : Function.Periodic (fun y => S.indicator (1 : ℝ → ℝ≥0∞) (arccos (cos y))) (2*π) :=
      fun y => by simp only [cos_add_two_pi]
    simp_rw [sub_eq_add_neg]
    rw [U_shift hp (-x),lintegral_U,fold,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
      ENNReal.mul_inv (by simp) (by simp),← mul_assoc,mul_right_comm 2⁻¹,
      ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
  simp_rw [h]
  rw [lintegral_const,measure_univ,mul_one,lintegral_indicator_one hS,Measure.restrict_apply hS,
    cond_apply measurableSet_Icc,volume_Icc,sub_zero,inter_comm]

/-- A chord is longer than `√3` if the angle of its end points is greater than `2π/3`. -/
lemma long_iff_angle {X Y : Plane} (h1 : ‖X‖ = 1) (h2 : ‖Y‖ = 1) :
    (X,Y) ∈ long ↔ 2*π/3 < InnerProductGeometry.angle X Y := by
  have hc : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]; ring
  have hsq : dist X Y^2 = 2-2*cos (InnerProductGeometry.angle X Y) := by
    rw [dist_eq_norm,@norm_sub_sq_real,InnerProductGeometry.cos_angle,h1,h2]; ring
  have hp := pi_pos
  have key : √3 < dist X Y ↔ cos (InnerProductGeometry.angle X Y) < cos (2*π/3) := by
    have h3 : √3 < dist X Y ↔ 3 < dist X Y^2 := by
      conv_lhs => rw [← sqrt_sq (dist_nonneg (x := X) (y := Y))]
      exact sqrt_lt_sqrt_iff (by norm_num)
    rw [h3,hsq,hc]
    constructor <;> intro h <;> linarith
  exact key.trans (strictAntiOn_cos.lt_iff_gt ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩ ⟨by positivity,by linarith⟩)

theorem rule₁ : IsRule Q₁ ∧ Q₁ long = 1/3 := by
  have hprob : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff continuous_ends.measurable.aemeasurable).mpr inferInstance
  have on : ∀ᵐ q ∂Q₁, ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 := by
    rw [Q₁,ae_map_iff continuous_ends.measurable.aemeasurable]
    · simp
    · exact ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))).measurableSet
  have hlaw := angle_uniform
  refine ⟨⟨hprob,?_,?_⟩,?_⟩
  · have h0 : ∀ᵐ q ∂Q₁, InnerProductGeometry.angle q.1 q.2 ≠ 0 := by
      exact ae_of_ae_map (p := fun x => x ≠ 0) hlaw.aemeasurable
        (hlaw.absolutelyContinuous.ae_le (volume.ae_ne 0))
    filter_upwards [on,h0] with q ⟨h1,h2⟩ h3
    refine ⟨h1,h2,fun h => h3 ?_⟩
    rw [h]
    exact InnerProductGeometry.angle_self (by rintro h; simp [h] at h2)
  · intro α
    apply map_eq_of (continuous_rots α).measurable
    intro F hF
    rw [lintegral_Q₁ (mcomp hF (continuous_rots α).measurable),lintegral_Q₁ hF]
    simp only [rot_u]
    have h (x : ℝ) : ∫⁻ y, F (u (x+α),u (y+α)) ∂U = ∫⁻ y, F (u (x+α),u y) ∂U :=
      U_shift (f := fun y => F (u (x+α),u y)) (fun y => by simp only [u_add_two_pi]) α
    simp_rw [h]
    exact U_shift (f := fun x => ∫⁻ y, F (u x,u y) ∂U) (fun y => by simp only [u_add_two_pi]) α
  · have hp := pi_pos
    have e : Q₁ long = Q₁ ((fun q : Plane × Plane => InnerProductGeometry.angle q.1 q.2) ⁻¹'
        Ioi (2*π/3)) := by
      apply measure_congr
      filter_upwards [on] with q ⟨h1,h2⟩
      exact long_iff_angle h1 h2
    rw [e,hlaw.measure_preimage measurableSet_Ioi]
    have : Icc 0 π ∩ Ioi (2*π/3) = Ioc (2*π/3) π := by
      ext x; simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]
      constructor
      · rintro ⟨⟨_,h⟩,h'⟩; exact ⟨h',h⟩
      · rintro ⟨h,h'⟩; exact ⟨⟨by linarith [show 0 < 2*π/3 by positivity],h'⟩,h⟩
    rw [this,volume_Ioc,volume_Icc,← ENNReal.ofReal_div_of_pos (by linarith),
      show (π-2*π/3)/(π-0) = 1/3 by field_simp; ring,ENNReal.ofReal_div_of_pos (by norm_num)]
    simp

/-! ### A random distance -/

/-- Second rule: a uniform direction, and then a uniform distance in `[0,1]`. -/
def Q₂ : Measure (Plane × Plane) := (U.prod W).map fun q => chordAt q.1 q.2

lemma continuous_chordAt : Continuous fun q : ℝ × ℝ => chordAt q.1 q.2 := by
  have := continuous_u
  unfold chordAt
  fun_prop

lemma lintegral_Q₂ {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂Q₂ = ∫⁻ r, ∫⁻ x, F (chordAt x r) ∂U ∂W := by
  rw [Q₂,lintegral_map hF continuous_chordAt.measurable,
    lintegral_prod_symm _ (mcomp hF continuous_chordAt.measurable).aemeasurable]

lemma chordAt_rot (α θ r : ℝ) :
    (rot α (chordAt θ r).1,rot α (chordAt θ r).2) = chordAt (θ+α) r := by
  simp only [chordAt,map_add,map_sub,map_smul,rot_u]
  rw [add_right_comm θ (π/2) α]

lemma ae_W : ∀ᵐ r ∂W, 0 ≤ r ∧ r < 1 := by
  have h1 : ∀ᵐ r ∂W, r ∈ Icc (0:ℝ) 1 := ae_cond_mem measurableSet_Icc
  have h2 : ∀ᵐ r ∂W, r ≠ 1 := cond_absolutelyContinuous.ae_le (volume.ae_ne 1)
  filter_upwards [h1,h2] with r h h'
  exact ⟨h.1,lt_of_le_of_ne h.2 h'⟩

theorem rule₂ : IsRule Q₂ ∧ Q₂ long = 1/2 := by
  have hae := continuous_chordAt.measurable.aemeasurable (μ := U.prod W)
  have hr : ∀ᵐ q ∂(U.prod W), 0 ≤ q.2 ∧ q.2 < 1 :=
    Measure.quasiMeasurePreserving_snd.ae ae_W
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff hae).mpr inferInstance,?_,?_⟩,?_⟩
  · apply (ae_map_iff hae ?_).mpr
    · filter_upwards [hr] with q ⟨h0,h1⟩
      have := chordAt_mem (θ := q.1) (r := q.2) (by nlinarith)
      exact ⟨this.1,this.2.1,(chordAt_long h0 h1).1⟩
    · exact ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
          (isClosed_eq continuous_fst continuous_snd).measurableSet.compl))
  · intro α
    apply map_eq_of (continuous_rots α).measurable
    intro F hF
    rw [lintegral_Q₂ (mcomp hF (continuous_rots α).measurable),lintegral_Q₂ hF]
    simp only [chordAt_rot]
    apply lintegral_congr
    intro r
    apply U_shift (f := fun x => F (chordAt x r))
    intro x
    simp only [chordAt,u_add_two_pi,add_right_comm x (2*π) (π/2)]
  · rw [Q₂,Measure.map_apply_of_aemeasurable hae measurableSet_long]
    have e : (U.prod W) ((fun q : ℝ × ℝ => chordAt q.1 q.2) ⁻¹' long) =
        (U.prod W) (univ ×ˢ Iio (1/2)) := by
      apply measure_congr
      filter_upwards [hr] with q ⟨h0,h1⟩
      change chordAt q.1 q.2 ∈ long ↔ q ∈ univ ×ˢ Iio (1/2)
      rw [(chordAt_long h0 h1).2]; simp
    rw [e,Measure.prod_prod,measure_univ,one_mul,W,cond_apply measurableSet_Icc]
    have : Icc (0:ℝ) 1 ∩ Iio (1/2) = Ico 0 (1/2) := by
      ext x; simp only [mem_inter_iff,mem_Icc,mem_Iio,mem_Ico]
      constructor
      · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
      · rintro ⟨h,h'⟩; exact ⟨⟨h,by linarith⟩,h'⟩
    rw [this,volume_Ico,volume_Icc]
    simp

/-! ### A random midpoint -/

/-- The end points of the chord with the midpoint `M ≠ 0`. -/
def midChord (M : Plane) : Plane × Plane :=
  (M + √(1-‖M‖^2) • rot (π/2) (‖M‖⁻¹ • M),M - √(1-‖M‖^2) • rot (π/2) (‖M‖⁻¹ • M))

/-- `M` is the midpoint. -/
lemma midpoint_midChord (M : Plane) : midpoint ℝ (midChord M).1 (midChord M).2 = M := by
  unfold midChord
  rw [midpoint_eq_smul_add]
  simp only [invOf_eq_inv]
  module

lemma midChord_eq {M : Plane} (hM : M ≠ 0) : ∃ θ, midChord M = chordAt θ ‖M‖ := by
  obtain ⟨θ,h⟩ := exists_polar M
  have hn := norm_ne_zero_iff.mpr hM
  have h' : ‖M‖⁻¹ • M = u θ := by
    conv_lhs => rw [h]
    rw [norm_smul,norm_u,mul_one,norm_norm,smul_smul,inv_mul_cancel₀ hn,one_smul]
  refine ⟨θ,?_⟩
  unfold midChord chordAt
  rw [h',rot_u,← h]

lemma measurable_midChord : Measurable midChord := by
  have h (θ : ℝ) : Measurable (rot θ) := (rot θ).continuous.measurable
  have h1 : Measurable fun M : Plane => rot (π/2) (‖M‖⁻¹ • M) := (h _).comp (by fun_prop)
  unfold midChord
  fun_prop

/-- Third rule: the midpoint is a uniform point of the disc. -/
def Q₃ : Measure (Plane × Plane) := D.map midChord

lemma rot_comm (α β : ℝ) (x : Plane) : rot α (rot β x) = rot β (rot α x) := by
  apply plane_ext <;> simp <;> ring

lemma midChord_rot (α : ℝ) (M : Plane) :
    (rot α (midChord M).1,rot α (midChord M).2) = midChord (rot α M) := by
  simp only [midChord,map_add,map_sub,map_smul,(rot α).norm_map,rot_comm α]

lemma ae_D : ∀ᵐ M ∂D, M ≠ 0 ∧ ‖M‖ < 1 := by
  have h1 : ∀ᵐ M ∂D, M ∈ Metric.closedBall (0:Plane) 1 := ae_cond_mem Metric.isClosed_closedBall.measurableSet
  have h2 : ∀ᵐ M ∂D, M ≠ 0 := cond_absolutelyContinuous.ae_le (volume.ae_ne 0)
  have h3 : ∀ᵐ M ∂D, M ∉ Metric.sphere (0:Plane) 1 := by
    apply cond_absolutelyContinuous.ae_le
    exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 1)
  filter_upwards [h1,h2,h3] with M h h' h''
  refine ⟨h',lt_of_le_of_ne (by simpa using h) (by simpa using h'')⟩

theorem rule₃ : IsRule Q₃ ∧ Q₃ long = 1/4 := by
  have hae := measurable_midChord.aemeasurable (μ := D)
  have hb : volume (Metric.closedBall (0:Plane) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have ht : volume (Metric.closedBall (0:Plane) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff hae).mpr inferInstance,?_,?_⟩,?_⟩
  · apply (ae_map_iff hae ?_).mpr
    · filter_upwards [ae_D] with M ⟨h0,h1⟩
      obtain ⟨θ,e⟩ := midChord_eq h0
      have hn := norm_nonneg M
      have := chordAt_mem (θ := θ) (r := ‖M‖) (by nlinarith)
      rw [e]
      exact ⟨this.1,this.2.1,(chordAt_long hn h1).1⟩
    · exact ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
          (isClosed_eq continuous_fst continuous_snd).measurableSet.compl))
  · intro α
    apply map_eq_of (continuous_rots α).measurable
    intro F hF
    rw [Q₃,lintegral_map (mcomp hF (continuous_rots α).measurable) measurable_midChord,
      lintegral_map hF measurable_midChord]
    simp only [midChord_rot]
    unfold D ProbabilityTheory.cond
    rw [lintegral_smul_measure,lintegral_smul_measure]
    congr 1
    have e : Metric.closedBall (0:Plane) 1 = rot α ⁻¹' Metric.closedBall 0 1 := by
      ext x; simp
    conv_lhs => rw [e]
    exact (rot α).measurePreserving.setLIntegral_comp_preimage
      Metric.isClosed_closedBall.measurableSet (mcomp hF measurable_midChord)
  · rw [Q₃,Measure.map_apply measurable_midChord measurableSet_long]
    have e : D (midChord ⁻¹' long) = D (Metric.ball 0 (1/2)) := by
      apply measure_congr
      filter_upwards [ae_D] with M ⟨h0,h1⟩
      change midChord M ∈ long ↔ M ∈ Metric.ball 0 (1/2)
      obtain ⟨θ,e⟩ := midChord_eq h0
      rw [e,(chordAt_long (norm_nonneg M) h1).2]; simp
    rw [e,D,cond_apply Metric.isClosed_closedBall.measurableSet,
      inter_eq_self_of_subset_right (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num))),
      EuclideanSpace.volume_ball_fin_two,EuclideanSpace.volume_closedBall_fin_two]
    rw [ENNReal.ofReal_one,one_pow,one_mul,mul_comm,mul_assoc,ENNReal.mul_inv_cancel (by simp [pi_pos]) (by simp),
      mul_one,← ENNReal.ofReal_pow (by norm_num),show ((1/2:ℝ))^2 = 1/4 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp

/-- Certifies `geo.integral.false-bertrand.witness`: three rules that prefer no direction, with
the probabilities `1/3`, `1/2` and `1/4`. -/
theorem three_rules : (IsRule Q₁ ∧ Q₁ long = 1/3) ∧ (IsRule Q₂ ∧ Q₂ long = 1/2) ∧
    (IsRule Q₃ ∧ Q₃ long = 1/4) := ⟨rule₁,rule₂,rule₃⟩

/-- The refuted claim is false. -/
theorem refuted : ¬ ∃ c : ℝ≥0∞, ∀ Q, IsRule Q → Q long = c := by
  rintro ⟨c,h⟩
  have := (h _ rule₁.1).trans (h _ rule₂.1).symm
  rw [rule₁.2,rule₂.2] at this
  have := congrArg ENNReal.toReal this
  norm_num at this

/-- Certifies `geo.integral.false-bertrand.witness`: the three rules with the probabilities `1/3`,
`1/2` and `1/4`, and the conclusion that the claim `geo.integral.false-bertrand` is false. -/
theorem bertrand : ((IsRule Q₁ ∧ Q₁ long = 1/3) ∧ (IsRule Q₂ ∧ Q₂ long = 1/2) ∧
    (IsRule Q₃ ∧ Q₃ long = 1/4)) ∧ ¬ ∃ c : ℝ≥0∞, ∀ Q, IsRule Q → Q long = c :=
  ⟨three_rules,refuted⟩

/-! ### What is true -/

/-- The lines that meet the disc. -/
def disc : Set Line := meets (Metric.closedBall 0 1)

lemma mem_disc {θ p : ℝ} : mk θ p ∈ disc ↔ |p| ≤ 1 := by
  unfold disc
  rw [mk_mem_meets (Body.isBody_closedBall 0 1) (Metric.nonempty_closedBall.mpr zero_le_one),
    Body.h_closedBall zero_le_one,Body.h_closedBall zero_le_one,mem_Icc,abs_le]

lemma measurable_dist : Measurable fun l : Line => Metric.infDist 0 l.1 := by
  apply LineMeasure.measurable_of_comp_mkP
  have : (fun q => Metric.infDist 0 (mkP q).1) = fun q : ℝ × ℝ => |q.2| := by
    funext q; exact infDist_mk _ _
  rw [this]; fun_prop

lemma dist_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ l in disc, f (Metric.infDist 0 l.1) ∂μ = ENNReal.ofReal (2*π) * ∫⁻ r in Icc 0 1, f r := by
  have hd : MeasurableSet disc := measurableSet_meets (Body.isBody_closedBall 0 1)
  rw [← lintegral_indicator hd,lintegral_μ ((mcomp hf measurable_dist).indicator hd)]
  have h (θ : ℝ) : ∫⁻ p, disc.indicator (fun l => f (Metric.infDist 0 l.1)) (mk θ p) =
      2 * ∫⁻ r in Icc 0 1, f r := by
    have e : (fun p => disc.indicator (fun l => f (Metric.infDist 0 l.1)) (mk θ p)) =
        (Icc (-1:ℝ) 1).indicator fun p => f |p| := by
      funext p
      simp only [indicator,mem_disc,infDist_mk,mem_Icc,abs_le]
    rw [e,lintegral_indicator measurableSet_Icc,← setLIntegral_congr Ico_ae_eq_Icc,
      ← Ico_union_Ico_eq_Ico (by norm_num : (-1:ℝ) ≤ 0) zero_le_one,
      lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,two_mul]
    congr 1
    · have e : Ico (-1:ℝ) 0 = (fun x => -x) ⁻¹' Ioc 0 1 := by
        ext x; simp only [mem_preimage,mem_Ico,mem_Ioc]
        constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
      rw [← setLIntegral_congr Ioc_ae_eq_Icc,
        ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage measurableSet_Ioc hf,
        ← e]
      exact setLIntegral_congr_fun measurableSet_Ico fun x hx => by
        simp only [abs_of_neg hx.2]
    · rw [setLIntegral_congr Ico_ae_eq_Icc]
      exact setLIntegral_congr_fun measurableSet_Icc fun x hx => by
        simp only [abs_of_nonneg hx.1]
  simp_rw [h]
  rw [setLIntegral_const,volume_Ico,sub_zero,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  ring

/-- `What is true`: if a measure on the lines is invariant under all motions and finite on the
lines that meet a disc, and if it is restricted to the lines that meet the circle, then the
distance is uniform in `[0,1]`, and the chord is longer than `√3` with the probability `1/2`. -/
theorem invariant_rule {ν : Measure Line} (hν : Invariant ν) (hf : FiniteOnDiscs ν)
    (h0 : ν disc ≠ 0) :
    pdf.IsUniform (fun l : Line => Metric.infDist 0 l.1) (Icc 0 1) (cond ν disc) volume ∧
    cond ν disc {l | Metric.infDist 0 l.1 < 1/2} = 1/2 := by
  have hd : MeasurableSet disc := measurableSet_meets (Body.isBody_closedBall 0 1)
  have hU : pdf.IsUniform (fun l : Line => Metric.infDist 0 l.1) (Icc 0 1) (cond ν disc) volume := by
    refine ⟨measurable_dist.aemeasurable,?_⟩
    obtain ⟨c,rfl⟩ := eq_smul_μ hν hf
    have hc : (c:ℝ≥0∞) ≠ 0 := by
      intro h
      apply h0
      rw [ENNReal.coe_eq_zero.mp h]; simp
    have hdisc : μ disc = ENNReal.ofReal (2*π) := by
      have := dist_integral (f := fun _ => 1) measurable_const
      simpa using this
    ext S hS
    have hi : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hS
    rw [Measure.map_apply measurable_dist hS,cond_apply hd,cond_apply measurableSet_Icc]
    have e : μ (disc ∩ (fun l : Line => Metric.infDist 0 l.1) ⁻¹' S) =
        ENNReal.ofReal (2*π) * volume (Icc 0 1 ∩ S) := by
      have := dist_integral hi
      rw [lintegral_indicator_one hS,Measure.restrict_apply hS] at this
      rw [inter_comm (Icc _ _),← this,inter_comm,
        ← Measure.restrict_apply (measurable_dist hS),
        ← lintegral_indicator_one (measurable_dist hS)]
      rfl
    change (c • μ disc)⁻¹ * (c • μ _) = _
    rw [e,hdisc,ENNReal.smul_def,ENNReal.smul_def,smul_eq_mul,smul_eq_mul,← mul_assoc (c:ℝ≥0∞),
      ← mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero hc (by simp [pi_pos]))
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    simp
  refine ⟨hU,?_⟩
  have := hU.measure_preimage (A := Iio (1/2)) measurableSet_Iio
  change cond ν disc ((fun l : Line => Metric.infDist 0 l.1) ⁻¹' Iio (1/2)) = _
  rw [this]
  have : Icc (0:ℝ) 1 ∩ Iio (1/2) = Ico 0 (1/2) := by
    ext x; simp only [mem_inter_iff,mem_Icc,mem_Iio,mem_Ico]
    constructor
    · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h,by linarith⟩,h'⟩
  rw [this,volume_Ico,volume_Icc]
  simp

end
end Arche.Lessons.IntegralGeometry.Bertrand
