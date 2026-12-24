import Arche.Lessons.Polytopes.DehnSommerville

/-! The part of a ball that lies between two half planes with the angle `α` is `α / 2π`. -/

open Set Module MeasureTheory Real
open scoped RealInnerProductSpace ENNReal
namespace Arche.Lessons.Polytopes.DehnAngle

/-- The space `ℝ³` with its euclidean distance. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The part of the unit ball that lies in `K`. -/
noncomputable def frac (K : Set Space) : ℝ :=
  volume.real (K ∩ Metric.ball 0 1) / volume.real (Metric.ball (0 : Space) 1)

section Polar

private noncomputable def height (r : ℝ) : ℝ≥0∞ := volume {t : ℝ | r ^ 2 + t ^ 2 < 1}

private lemma height_measurable : Measurable height := by
  have : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact measurable_measure_prodMk_left this

private lemma ball_measurable :
    MeasurableSet {z : ℝ × ℝ × ℝ | z.2.1 ^ 2 + z.2.2 ^ 2 + z.1 ^ 2 < 1} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-- A set of the plane that is given by a condition on the angle only. The solid above it in the
unit ball has a volume proportional to the measure of the angles. -/
private lemma polar_volume {X : Set (ℝ × ℝ)} (hX : MeasurableSet X) {A : Set ℝ}
    (hA : MeasurableSet A)
    (key : ∀ r > 0, ∀ φ ∈ Ioo (-π) π, (r * cos φ, r * sin φ) ∈ X ↔ φ ∈ A) :
    volume {z : ℝ × ℝ × ℝ | z.2 ∈ X ∧ z.2.1 ^ 2 + z.2.2 ^ 2 + z.1 ^ 2 < 1} =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * height r) * volume (A ∩ Ioo (-π) π) := by
  have mS : MeasurableSet {z : ℝ × ℝ × ℝ | z.2 ∈ X ∧ z.2.1 ^ 2 + z.2.2 ^ 2 + z.1 ^ 2 < 1} :=
    (measurable_snd hX).inter ball_measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm mS, ← lintegral_comp_polarCoord_symm]
  have step : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • volume ((fun x : ℝ => (x, polarCoord.symm p)) ⁻¹'
        {z : ℝ × ℝ × ℝ | z.2 ∈ X ∧ z.2.1 ^ 2 + z.2.2 ^ 2 + z.1 ^ 2 < 1}) =
      (ENNReal.ofReal p.1 * height p.1) * A.indicator 1 p.2 := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    rw [smul_eq_mul, mul_assoc]
    congr 1
    have sq : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq φ
    by_cases h : φ ∈ A
    · have h' := (key r hr φ hφ).mpr h
      simp only [indicator_of_mem h, Pi.one_apply, mul_one, height]
      congr 1
      ext t
      simp [polarCoord, h', sq]
    · have h' := fun k => h ((key r hr φ hφ).mp k)
      simp only [indicator_of_notMem h, mul_zero]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext t
      exact iff_of_false (fun k => h' k.1) (notMem_empty t)
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet step]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, _ ∂(volume.prod volume) = _
  rw [← Measure.prod_restrict, lintegral_prod_mul
    (f := fun r => ENNReal.ofReal r * height r)
    ((ENNReal.measurable_ofReal.mul height_measurable).aemeasurable)
    ((measurable_one.indicator hA).aemeasurable), lintegral_indicator_one hA,
    Measure.restrict_apply hA]

end Polar

/-- The coordinates of an orthonormal basis, in an order that suits the polar coordinates. -/
private noncomputable def coords (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Space) : ℝ × ℝ × ℝ :=
  (b.repr v 2, b.repr v 0, b.repr v 1)

private lemma coords_preserving (b : OrthonormalBasis (Fin 3) ℝ Space) :
    MeasurePreserving (coords b) volume volume := by
  have h1 := b.measurePreserving_repr
  have h2 := PiLp.volume_preserving_ofLp (Fin 3)
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo fun _ : Fin 2 => ℝ)
  exact h4.comp (h3.comp (h2.comp h1))

/-- The solid between the half planes at the angles `0` and `α`. -/
private lemma sector (b : OrthonormalBasis (Fin 3) ℝ Space) {α : ℝ} (h0 : 0 < α) (h1 : α < π) :
    frac {v | 0 ≤ b.repr v 1 ∧ 0 ≤ sin α * b.repr v 0 - cos α * b.repr v 1} = α / (2 * π) := by
  have ball (v : Space) : v ∈ Metric.ball (0 : Space) 1 ↔
      b.repr v 0 ^ 2 + b.repr v 1 ^ 2 + b.repr v 2 ^ 2 < 1 := by
    rw [mem_ball_zero_iff, ← b.repr.norm_map, ← sq_lt_one_iff₀ (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  let X : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ 0 ≤ sin α * p.1 - cos α * p.2}
  have hX : MeasurableSet X := by
    have m1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le (by fun_prop) (by fun_prop)
    have m2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ sin α * p.1 - cos α * p.2} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact m1.inter m2
  have vol (Y : Set (ℝ × ℝ)) (hY : MeasurableSet Y) :
      volume ({v | (b.repr v 0, b.repr v 1) ∈ Y} ∩ Metric.ball (0 : Space) 1) =
        volume {z : ℝ × ℝ × ℝ | z.2 ∈ Y ∧ z.2.1 ^ 2 + z.2.2 ^ 2 + z.1 ^ 2 < 1} := by
    have mS : MeasurableSet {z : ℝ × ℝ × ℝ | z.2 ∈ Y ∧ z.2.1 ^ 2 + z.2.2 ^ 2 + z.1 ^ 2 < 1} :=
      (measurable_snd hY).inter ball_measurable
    rw [← (coords_preserving b).measure_preimage mS.nullMeasurableSet]
    congr 1
    ext v
    exact and_congr_right fun _ => ball v
  have key : ∀ r > 0, ∀ φ ∈ Ioo (-π) π, (r * cos φ, r * sin φ) ∈ X ↔ φ ∈ Icc 0 α := by
    intro r hr φ hφ
    have e : sin α * (r * cos φ) - cos α * (r * sin φ) = r * sin (α - φ) := by
      rw [sin_sub]; ring
    simp only [X, mem_ofPred_eq, e, mul_nonneg_iff_of_pos_left hr, mem_Icc]
    constructor
    · rintro ⟨k1, k2⟩
      have : 0 ≤ φ := by
        by_contra! n
        exact k1.not_gt (sin_neg_of_neg_of_neg_pi_lt n hφ.1)
      refine ⟨this, ?_⟩
      by_contra! n
      exact k2.not_gt (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hφ.2]))
    · rintro ⟨k1, k2⟩
      exact ⟨sin_nonneg_of_nonneg_of_le_pi k1 hφ.2.le,
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
  have v1 := (vol X hX).trans (polar_volume hX measurableSet_Icc key)
  have v2 := (vol univ .univ).trans (polar_volume .univ (A := univ) .univ (by simp))
  have inside : Icc 0 α ⊆ Ioo (-π) π := fun x hx =>
    ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  rw [inter_eq_left.mpr inside, Real.volume_Icc, sub_zero] at v1
  simp only [mem_univ, ofPred_true, univ_inter, Real.volume_Ioo] at v2
  rw [show π - -π = 2 * π by ring] at v2
  set c := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * height r
  have pos : 0 < volume.real (Metric.ball (0 : Space) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [frac, Measure.real, Measure.real]
  change (volume ({v | (b.repr v 0, b.repr v 1) ∈ X} ∩ Metric.ball (0 : Space) 1)).toReal / _ = _
  rw [Measure.real, v2] at pos
  have two : (0:ℝ) ≤ 2 * π := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal two] at pos
  rw [v1, v2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal two,
    ENNReal.toReal_ofReal h0.le]
  have : c.toReal ≠ 0 := fun z => by rw [z, zero_mul] at pos; exact lt_irrefl 0 pos
  field_simp

/-- The angle between two faces at an edge. The vector `e` has the direction of the edge, and `p`
and `q` are vectors in the two faces that are orthogonal to it. The solid between the faces is given
by two inequalities, and `p` and `q` are chosen such that each lies on one of the walls. -/
theorem wedge (A B : Space →ₗ[ℝ] ℝ) {e p q : Space} (he : e ≠ 0) (pe : ⟪p, e⟫ = 0) (qe : ⟪q, e⟫ = 0)
    (Ae : A e = 0) (Be : B e = 0) (Ap : A p = 1) (Bp : B p = 0) (Aq : A q = 0) (Bq : B q = 1) :
    frac {v | 0 ≤ A v ∧ 0 ≤ B v} = InnerProductGeometry.angle p q / (2 * π) := by
  have hp : p ≠ 0 := by rintro rfl; simp at Ap
  have hq : q ≠ 0 := by rintro rfl; simp at Bq
  have np : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have nq : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have ne : 0 < ‖e‖ := norm_pos_iff.mpr he
  -- the part of `q` that is orthogonal to `p`
  let w := q - (⟪p, q⟫ / ‖p‖ ^ 2) • p
  have Bw : B w = 1 := by simp [w, Bp, Bq]
  have hw : w ≠ 0 := fun z => by rw [z, map_zero] at Bw; exact zero_ne_one Bw
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have pw : ⟪p, w⟫ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have ew : ⟪w, e⟫ = 0 := by simp [w, inner_sub_left, inner_smul_left, pe, qe]
  let g : Fin 3 → Space := ![‖p‖⁻¹ • p, ‖w‖⁻¹ • w, ‖e‖⁻¹ • e]
  have on : Orthonormal ℝ g := by
    constructor
    · intro i
      fin_cases i <;> simp [g, norm_smul, np.ne', nw.ne', ne.ne']
    · intro i j hij
      have := real_inner_comm p w
      have := real_inner_comm p e
      have := real_inner_comm w e
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp_all [g, inner_smul_left, inner_smul_right]
  let b : OrthonormalBasis (Fin 3) ℝ Space :=
    (basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis (by simpa using on)
  have hb : ⇑b = g := by simp [b]
  -- the coordinates of `q`
  set α := InnerProductGeometry.angle p q
  have cosα : ‖p‖ * ‖q‖ * cos α = ⟪p, q⟫ := by
    rw [mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  have w2 : ‖w‖ ^ 2 = ‖q‖ ^ 2 * sin α ^ 2 := by
    have : ⟪w, w⟫ = ⟪q, q⟫ - ⟪p, q⟫ ^ 2 / ‖p‖ ^ 2 := by
      have e1 : ⟪w, w⟫ = ⟪q, w⟫ := by
        conv_lhs => rw [show w = q - (⟪p, q⟫ / ‖p‖ ^ 2) • p from rfl]
        rw [inner_sub_left, inner_smul_left]
        change ⟪q, w⟫ - _ * ⟪p, w⟫ = _
        rw [pw, mul_zero, sub_zero]
      rw [e1]
      simp only [w, inner_sub_right, inner_smul_right, real_inner_comm p q]
      ring
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← cosα] at this
    rw [this, sin_sq]
    field_simp
  have sα : 0 ≤ sin α := InnerProductGeometry.sin_angle_nonneg p q
  have w1 : ‖w‖ = ‖q‖ * sin α := by
    rw [← mul_pow] at w2
    exact (pow_left_inj₀ nw.le (by positivity) two_ne_zero).mp w2
  have spos : 0 < sin α := by
    rw [w1] at nw
    exact pos_of_mul_pos_right nw nq.le
  have h0 : 0 < α := lt_of_le_of_ne (InnerProductGeometry.angle_nonneg p q) fun z => by
    rw [← z, sin_zero] at spos
    exact lt_irrefl 0 spos
  have h1 : α < π := lt_of_le_of_ne (InnerProductGeometry.angle_le_pi p q) fun z => by
    rw [z, sin_pi] at spos
    exact lt_irrefl 0 spos
  rw [← sector b h0 h1]
  congr 1
  ext v
  -- the two inequalities in coordinates
  have sum := b.sum_repr v
  rw [Fin.sum_univ_three, hb] at sum
  have Aw : A w = -(⟪p, q⟫ / ‖p‖ ^ 2) := by simp [w, Ap, Aq]
  have eB : B v = ‖w‖⁻¹ * b.repr v 1 := by
    conv_lhs => rw [← sum]
    simp [g, Bp, Bw, Be, mul_comm]
  have eA : A v = (‖p‖ * sin α)⁻¹ * (sin α * b.repr v 0 - cos α * b.repr v 1) := by
    conv_lhs => rw [← sum]
    simp only [g, map_add, map_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Ap, Aw, Ae, smul_eq_mul]
    rw [← cosα, w1]
    field_simp
    ring
  simp only [mem_ofPred_eq, eA, eB, mul_nonneg_iff_of_pos_left (inv_pos.mpr nw),
    mul_nonneg_iff_of_pos_left (inv_pos.mpr (mul_pos np spos))]
  exact and_comm

end Arche.Lessons.Polytopes.DehnAngle
