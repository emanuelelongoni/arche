import Arche.Lessons.SurfaceWords.Discs

/-! The upper half of the unit disc: its border, a homeomorphism to a disc whose border is divided into
sides (`half_homeo`), and a division of the whole disc with a diameter (`whole_homeo`). Both are obtained
with the help of `exists_homeo`. They are used in CutFold.lean. -/

open Set Topology Complex
open Arche.Lessons.SurfaceWords.Discs
namespace Arche.Lessons.SurfaceWords.HalfDiscs
noncomputable section

/-- The upper half circle, passed in the time `m`. -/
def arc (m : ℕ) (x : ℝ) : ℂ := exp ((Real.pi * x / m : ℝ) * I)

@[fun_prop]
lemma continuous_arc (m : ℕ) : Continuous (arc m) := by unfold arc; fun_prop

lemma norm_arc (m : ℕ) (x : ℝ) : ‖arc m x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma arc_im (m : ℕ) (x : ℝ) : (arc m x).im = Real.sin (Real.pi * x / m) :=
  Complex.exp_ofReal_mul_I_im _

lemma arc_zero (m : ℕ) : arc m 0 = 1 := by simp [arc]

lemma arc_self {m : ℕ} (hm : 0 < m) : arc m m = -1 := by
  have : (m : ℝ) ≠ 0 := by positivity
  unfold arc
  rw [mul_div_cancel_right₀ _ this, Complex.exp_pi_mul_I]

lemma arc_angle {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc 0 (m : ℝ)) :
    0 ≤ Real.pi * x / m ∧ Real.pi * x / m ≤ Real.pi := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.pi_pos
  exact ⟨div_nonneg (mul_nonneg this.le hx.1) m0.le, by
    rw [div_le_iff₀ m0]; exact mul_le_mul_of_nonneg_left hx.2 this.le⟩

lemma arc_im_nonneg {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc 0 (m : ℝ)) : 0 ≤ (arc m x).im := by
  rw [arc_im]; exact Real.sin_nonneg_of_nonneg_of_le_pi (arc_angle hm hx).1 (arc_angle hm hx).2

lemma arc_im_pos {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 (m : ℝ)) : 0 < (arc m x).im := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.pi_pos
  rw [arc_im]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos this hx.1) m0)
    (by rw [div_lt_iff₀ m0]; exact mul_lt_mul_of_pos_left hx.2 this)

lemma arc_inj {m : ℕ} (hm : 0 < m) : InjOn (arc m) (Icc 0 (m : ℝ)) := by
  intro x hx y hy e
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e := congrArg Complex.re e
  unfold arc at e
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at e
  have := Real.injOn_cos (arc_angle hm hx) (arc_angle hm hy) e
  have pi := Real.pi_pos
  field_simp at this; exact this

lemma arc_surj {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.im) :
    ∃ x ∈ Icc 0 (m : ℝ), arc m x = z := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have pi := Real.pi_pos
  have a0 := Complex.arg_nonneg_iff.mpr h
  refine ⟨m * arg z / Real.pi, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ pi]; exact mul_le_mul_of_nonneg_left (arg_le_pi z) m0.le
  · have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at this
    unfold arc
    rw [show Real.pi * (m * arg z / Real.pi) / m = arg z by field_simp, this]

/-- The upper half of the disc. -/
def Half : Set ℂ := Metric.closedBall 0 1 ∩ {z | 0 ≤ z.im}

lemma mem_half {z : ℂ} : z ∈ Half ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by simp [Half]

lemma half_convex : Convex ℝ Half := (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)

lemma half_compact : IsCompact Half :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

lemma half_interior : interior Half = Metric.ball 0 1 ∩ {z | 0 < z.im} := by
  rw [Half, interior_inter, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_im]

lemma mem_frontier_half {z : ℂ} : z ∈ frontier Half ↔ z ∈ Half ∧ (‖z‖ = 1 ∨ z.im = 0) := by
  rw [half_compact.isClosed.frontier_eq, half_interior, mem_sdiff, and_congr_right_iff]
  intro h
  obtain ⟨h1, h2⟩ := mem_half.mp h
  rw [mem_inter_iff, mem_ball_zero_iff, not_and_or, not_lt]
  change _ ∨ ¬ (0 < z.im) ↔ _
  rw [not_lt]
  exact or_congr ⟨fun h => le_antisymm h1 h, fun h => h.ge⟩ ⟨fun h => le_antisymm h h2, fun h => h.le⟩

/-- The border of the half disc: the arc in the time `m`, then the diameter in the time `j`. -/
def halfBorder (m j : ℕ) (x : ℝ) : ℂ := if x ≤ m then arc m x else ((2 / j * (x - m) - 1 : ℝ) : ℂ)

lemma halfBorder_line {m j : ℕ} (hm : 0 < m) {x : ℝ} (hx : m ≤ x) :
    halfBorder m j x = ((2 / j * (x - m) - 1 : ℝ) : ℂ) := by
  unfold halfBorder
  split_ifs with h
  · obtain rfl := le_antisymm h hx
    rw [arc_self hm]; simp
  · rfl

/-- The half disc is a disc with `m + j` sides, `m` of them on the arc and `j` on the diameter. -/
lemma half_homeo {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    ∃ e : Disc ≃ₜ Half, (∀ x ∈ Icc 0 (m : ℝ), (e (circ (m + j) x) : ℂ) = arc m x) ∧
      ∀ x ∈ Icc (m : ℝ) (m + j), (e (circ (m + j) x) : ℂ) = ((2 / j * (x - m) - 1 : ℝ) : ℂ) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hc : I / 2 ∈ interior Half := by
    rw [half_interior]; constructor
    · simp; norm_num
    · simp
  have line {x : ℝ} (h1 : m ≤ x) (h2 : x ≤ m + j) :
      -1 ≤ 2 / j * (x - m) - 1 ∧ 2 / j * (x - m) - 1 ≤ 1 := by
    have : 0 ≤ 2 / j * (x - m) := mul_nonneg (by positivity) (by linarith)
    have : 2 / j * (x - m) ≤ 2 / j * j := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [div_mul_cancel₀ _ j0.ne'] at this
    constructor <;> linarith
  have cont : Continuous (halfBorder m j) := by
    unfold halfBorder
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro x rfl
    rw [arc_self hm]; simp
  obtain ⟨e, he⟩ := exists_homeo half_convex half_compact hc (k := m + j) (by omega) cont
    (by
      rintro x ⟨h0, h1⟩
      push_cast at h1
      rw [mem_frontier_half, mem_half]
      rcases le_total x m with h | h
      · rw [halfBorder, ite_eq_left h, norm_arc]
        exact ⟨⟨le_rfl, arc_im_nonneg hm ⟨h0, h⟩⟩, Or.inl rfl⟩
      · rw [halfBorder_line hm h, Complex.norm_real, Complex.ofReal_im, Real.norm_eq_abs, abs_le]
        exact ⟨⟨line h h1, le_rfl⟩, Or.inr rfl⟩)
    (by
      intro b hb
      obtain ⟨hb, h⟩ := mem_frontier_half.mp hb
      obtain ⟨h1, h2⟩ := mem_half.mp hb
      rcases h with h | h
      · obtain ⟨x, hx, rfl⟩ := arc_surj hm h h2
        exact ⟨x, ⟨hx.1, by push_cast; linarith [hx.2]⟩, by rw [halfBorder, ite_eq_left hx.2]⟩
      · obtain ⟨t, rfl⟩ : ∃ t : ℝ, b = t := ⟨b.re, Complex.ext rfl (by simp [h])⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
        have hx : 0 ≤ j * (t + 1) / 2 := by have := h1.1; have : 0 ≤ t + 1 := by linarith
                                            positivity
        have hx' : j * (t + 1) / 2 ≤ j := by
          have := mul_le_mul_of_nonneg_left (show t + 1 ≤ 2 by linarith [h1.2]) j0.le
          linarith
        refine ⟨m + j * (t + 1) / 2, ⟨by linarith, by push_cast; linarith⟩, ?_⟩
        rw [halfBorder_line hm (by linarith)]
        congr 1; field_simp; ring)
    (by
      rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ e
      push_cast at hx1 hy1
      have mix {x y : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) (hy : m < y) (hy' : y < m + j)
          (e : halfBorder m j x = halfBorder m j y) : False := by
        rw [halfBorder, ite_eq_left hxm, halfBorder_line hm hy.le] at e
        have := congrArg norm e
        rw [norm_arc, Complex.norm_real, Real.norm_eq_abs] at this
        have a : |2 / j * (y - m) - 1| < 1 := by
          rw [abs_lt]
          have : 0 < 2 / j * (y - m) := mul_pos (by positivity) (by linarith)
          have : 2 / j * (y - m) < 2 / j * j :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
          rw [div_mul_cancel₀ _ j0.ne'] at this
          constructor <;> linarith
        linarith
      rcases le_or_gt x m with h | h <;> rcases le_or_gt y m with h' | h'
      · rw [halfBorder, halfBorder, ite_eq_left h, ite_eq_left h'] at e
        exact arc_inj hm ⟨hx0, h⟩ ⟨hy0, h'⟩ e
      · exact (mix hx0 h h' hy1 e).elim
      · exact (mix hy0 h' h hx1 e.symm).elim
      · rw [halfBorder_line hm h.le, halfBorder_line hm h'.le, Complex.ofReal_inj] at e
        have : (2 / j : ℝ) ≠ 0 := by positivity
        have := mul_left_cancel₀ this (sub_left_injective e)
        linarith)
    (by
      rw [halfBorder_line hm (by push_cast; linarith), halfBorder, ite_eq_left m0.le, arc_zero]
      push_cast; field_simp; ring)
  refine ⟨e, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he x ⟨hx.1, by push_cast; linarith [hx.2]⟩, halfBorder, ite_eq_left hx.2]
  · rw [he x ⟨by linarith [hx.1], by push_cast; exact hx.2⟩, halfBorder_line hm hx.1]

/-- The disc with `m + n` sides, moved such that the first `m` sides are the upper half circle and the
other `n` sides are the lower one. -/
lemma whole_homeo {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ e : Disc ≃ₜ Disc, (∀ x ∈ Icc 0 (m : ℝ), (e (circ (m + n) x) : ℂ) = arc m x) ∧
      ∀ x ∈ Icc 0 (n : ℝ), (e (circ (m + n) (m + x)) : ℂ) = - arc n x := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let β : ℝ → ℂ := fun x => if x ≤ m then arc m x else - arc n (x - m)
  have β2 {x : ℝ} (hx : m ≤ x) : β x = - arc n (x - m) := by
    change (if x ≤ m then arc m x else - arc n (x - m)) = _
    split_ifs with h
    · obtain rfl := le_antisymm h hx
      rw [arc_self hm, sub_self, arc_zero]
    · rfl
  have β1 {x : ℝ} (hx : x ≤ m) : β x = arc m x := ite_eq_left hx
  have cont : Continuous β := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro x rfl
    rw [arc_self hm, sub_self, arc_zero]
  have hc : (0 : ℂ) ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
    rw [interior_closedBall _ one_ne_zero]; simp
  obtain ⟨e, he⟩ := exists_homeo (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _) hc
    (k := m + n) (by omega) cont
    (by
      intro x _
      rw [frontier_disc, mem_sphere_zero_iff_norm]
      rcases le_total x m with h | h
      · rw [β1 h, norm_arc]
      · rw [β2 h, norm_neg, norm_arc])
    (by
      intro b hb
      rw [frontier_disc, mem_sphere_zero_iff_norm] at hb
      rcases le_total 0 b.im with h | h
      · obtain ⟨x, hx, rfl⟩ := arc_surj hm hb h
        exact ⟨x, ⟨hx.1, by push_cast; linarith [hx.2]⟩, β1 hx.2⟩
      · obtain ⟨x, hx, e⟩ := arc_surj hn (z := -b) (by rwa [norm_neg]) (by simpa using h)
        refine ⟨m + x, ⟨by linarith [hx.1], by push_cast; linarith [hx.2]⟩, ?_⟩
        rw [β2 (by linarith [hx.1]), add_sub_cancel_left, e, neg_neg])
    (by
      rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ e
      push_cast at hx1 hy1
      have mix {x y : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) (hy : m < y) (hy' : y < m + n)
          (e : β x = β y) : False := by
        rw [β1 hxm, β2 hy.le] at e
        have a := arc_im_nonneg hm ⟨hx, hxm⟩
        have b := arc_im_pos hn (x := y - m) ⟨by linarith, by linarith⟩
        rw [e, neg_im] at a; linarith
      rcases le_or_gt x m with h | h <;> rcases le_or_gt y m with h' | h'
      · rw [β1 h, β1 h'] at e
        exact arc_inj hm ⟨hx0, h⟩ ⟨hy0, h'⟩ e
      · exact (mix hx0 h h' hy1 e).elim
      · exact (mix hy0 h' h hx1 e.symm).elim
      · rw [β2 h.le, β2 h'.le] at e
        have := arc_inj hn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (neg_injective e)
        linarith)
    (by
      rw [β2 (by push_cast; linarith), β1 m0.le, arc_zero]
      push_cast; rw [add_sub_cancel_left, arc_self hn, neg_neg])
  refine ⟨e, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he x ⟨hx.1, by push_cast; linarith [hx.2]⟩, β1 hx.2]
  · rw [he _ ⟨by linarith [hx.1], by push_cast; linarith [hx.2]⟩, β2 (by linarith [hx.1]),
      add_sub_cancel_left]

end
end Arche.Lessons.SurfaceWords.HalfDiscs
