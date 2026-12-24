import Mathlib
import Arche.Lessons.Variations.BrachistochroneCurve
open Set Filter Real MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Brachistochrone
open Arche.Lessons.Variations.BrachistochroneCurve

/-- The admissible functions; `y` is measured downwards. -/
structure Admissible (b B : ℝ) (y : ℝ → ℝ) : Prop where
  cont : ContinuousOn y (Icc 0 b)
  smooth : ContDiffOn ℝ 1 y (Ioc 0 b)
  pos : ∀ x ∈ Ioc 0 b, 0 < y x
  start : y 0 = 0
  finish : y b = B

/-- The time of descent, which may be infinite. -/
def T (g b : ℝ) (y : ℝ → ℝ) : ENNReal :=
  ∫⁻ x in Ioo 0 b, ENNReal.ofReal √((1 + deriv y x ^ 2) / (2 * g * y x))

variable {b B g r : ℝ} {y : ℝ → ℝ}

def vel (b : ℝ) (y : ℝ → ℝ) := derivWithin y (Ioc 0 b)

lemma Admissible.velocity (h : Admissible b B y) :
    ContinuousOn (vel b y) (Ioc 0 b) ∧ ∀ x ∈ Ioo 0 b, HasDerivAt y (vel b y x) x := by
  refine ⟨h.smooth.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 b) le_rfl, fun x hx => ?_⟩
  exact ((h.smooth.differentiableOn one_ne_zero x (Ioo_subset_Ioc_self hx)).hasDerivWithinAt).hasDerivAt
    (Ioc_mem_nhds hx.1 hx.2)

/-- The idea: y = z² turns the integrand into L(z,z') = √(z⁻² + 4z'²). -/
lemma idea {y v : ℝ} (hy : 0 < y) : L √y (v / (2 * √y)) = √((1 + v ^ 2) / y) := by
  unfold L
  congr 1
  have s := sq_sqrt hy.le
  rw [inv_pow, div_pow, mul_pow, s]
  field_simp
  ring

lemma scaled {y v : ℝ} (hy : 0 < y) (hg : 0 < g) :
    √((1 + v ^ 2) / (2 * g * y)) = L √y (v / (2 * √y)) / √(2 * g) := by
  rw [idea hy, ← sqrt_div (by positivity)]
  congr 1
  field_simp

/-! ### Step 3: the cycloid -/

/-- The cycloid as a function of the place; `Θ` is its parameter. -/
def Y (hr : 0 < r) (x : ℝ) := r * (1 - cos (Θ hr x))
def M (hr : 0 < r) (x : ℝ) := 2 * cos (Θ hr x / 2)
def N (hr : 0 < r) (x : ℝ) := -(1 / (2 * r * sin (Θ hr x / 2)))
def slopeY (hr : 0 < r) (x : ℝ) := cos (Θ hr x / 2) / sin (Θ hr x / 2)

lemma dΘ (hr : 0 < r) {x : ℝ} (h : Θ hr x ∈ Ioo 0 (2 * π)) :
    HasDerivAt (fun x => Θ hr x) (Y hr x)⁻¹ x :=
  slopeOfInverse hr (T := fun x => Θ hr x) (Θ hr).continuous (param hr) h

lemma equation (hr : 0 < r) {x : ℝ} (h : Θ hr x ∈ Ioo 0 (2 * π)) :
    0 < Y hr x ∧ HasDerivAt (Y hr) (slopeY hr x) x ∧ HasDerivAt (M hr) (N hr x) x ∧
    L √(Y hr x) (slopeY hr x / (2 * √(Y hr x))) = √(2 * r) * (Y hr x)⁻¹ ∧
    4 * (slopeY hr x / (2 * √(Y hr x))) / L √(Y hr x) (slopeY hr x / (2 * √(Y hr x))) = M hr x ∧
    -1 / (√(Y hr x) ^ 3 * L √(Y hr x) (slopeY hr x / (2 * √(Y hr x)))) = N hr x := by
  have d := dΘ hr h
  have s := sinHalf h
  obtain ⟨e1, e2⟩ := half (Θ hr x)
  have k : 0 < √(2 * r) := by positivity
  have k2 : √(2 * r) ^ 2 = 2 * r := sq_sqrt (by positivity)
  have eY : Y hr x = 2 * r * sin (Θ hr x / 2) ^ 2 := by unfold Y; rw [e1]; ring
  have Y0 : 0 < Y hr x := by rw [eY]; positivity
  have root : √(Y hr x) = √(2 * r) * sin (Θ hr x / 2) := by
    rw [eY, sqrt_mul (by positivity), sqrt_sq s.le]
  have one := sin_sq_add_cos_sq (Θ hr x / 2)
  have eL : L √(Y hr x) (slopeY hr x / (2 * √(Y hr x))) = √(2 * r) * (Y hr x)⁻¹ := by
    rw [idea Y0, show (1 + slopeY hr x ^ 2) / Y hr x = (√(2 * r) * (Y hr x)⁻¹) ^ 2 by
      rw [mul_pow, k2, eY]
      unfold slopeY
      field_simp
      linarith, sqrt_sq (by positivity)]
  refine ⟨Y0, ?_, ?_, eL, ?_, ?_⟩
  · refine ((d.cos.const_sub 1).const_mul r).congr_deriv ?_
    rw [eY, e2]
    unfold slopeY
    field_simp
  · refine ((d.div_const 2).cos.const_mul 2).congr_deriv ?_
    rw [eY]
    unfold N
    field_simp
  · rw [eL, root, eY]
    unfold slopeY M
    generalize √(2 * r) = K at k k2 ⊢
    rw [← k2]
    field_simp
    ring
  · rw [eL, root, eY]
    unfold N
    generalize √(2 * r) = K at k k2 ⊢
    rw [← k2]
    field_simp

/-- What is known at the two ends and between them. -/
structure Arc (r b θ : ℝ) (hr : 0 < r) : Prop where
  left : Θ hr 0 = 0
  right : Θ hr b = θ
  mem : ∀ x ∈ Ioc 0 b, Θ hr x ∈ Ioo 0 (2 * π)

lemma arc (hr : 0 < r) {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) (e : X r θ = b) : Arc r b θ hr := by
  have l : Θ hr 0 = 0 := by simpa [X] using place hr 0
  have e' : Θ hr b = θ := by rw [← e]; exact place hr θ
  refine ⟨l, e', fun x hx => ⟨?_, ?_⟩⟩
  · rw [← l]; exact (Θ hr).strictMono hx.1
  · exact ((Θ hr).monotone hx.2).trans_lt (e' ▸ h.2)

lemma contΘ (hr : 0 < r) : Continuous fun x => Θ hr x := (Θ hr).continuous

lemma continuousSlope (hr : 0 < r) {θ : ℝ} (A : Arc r b θ hr) :
    ContinuousOn (slopeY hr) (Ioc 0 b) := by
  have c := contΘ hr
  exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun x hx => (sinHalf (A.mem x hx)).ne'

lemma cycloidAdmissible (hr : 0 < r) {θ : ℝ} (A : Arc r b θ hr)
    (eB : r * (1 - cos θ) = B) : Admissible b B (Y hr) := by
  have c := contΘ hr
  refine ⟨Continuous.continuousOn (by unfold Y; fun_prop), ?_,
    fun x hx => (equation hr (A.mem x hx)).1, by simp [Y, A.left], by simp [Y, A.right, eB]⟩
  have d (x) (hx : x ∈ Ioc 0 b) := (equation hr (A.mem x hx)).2.1
  have h : ContDiffOn ℝ (0 + 1) (Y hr) (Ioc 0 b) := by
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 b)]
    exact ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((continuousSlope hr A).congr fun x hx =>
        (d x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 b x hx))⟩
  simpa using h

/-- The time of the cycloid. -/
lemma cycloidTime (hg : 0 < g) (hr : 0 < r) (hb : 0 < b) {θ : ℝ} (A : Arc r b θ hr) :
    T g b (Y hr) = ENNReal.ofReal (√(2 * r) * θ / √(2 * g)) := by
  let f := fun x => √(2 * r) * (Y hr x)⁻¹ / √(2 * g)
  have d (x) (hx : x ∈ Ioo 0 b) :
      HasDerivAt (fun x => √(2 * r) * Θ hr x / √(2 * g)) (f x) x :=
    ((dΘ hr (A.mem x (Ioo_subset_Ioc_self hx))).const_mul _).div_const _
  have c : Continuous fun x => √(2 * r) * Θ hr x / √(2 * g) := by have := contΘ hr; fun_prop
  have nn (x) (hx : x ∈ Ioo 0 b) : 0 ≤ f x := by
    have := (equation hr (A.mem x (Ioo_subset_Ioc_self hx))).1
    positivity
  have i := integrableOn_deriv_of_nonneg c.continuousOn d nn
  have ftc := integral_eq_sub_of_hasDerivAt_of_le hb.le c.continuousOn d
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr i)
  rw [A.left, A.right, mul_zero, zero_div, sub_zero, integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo] at ftc
  rw [← ftc, ofReal_integral_eq_lintegral_ofReal (i.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall nn))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  obtain ⟨p, dy, _, eL, _⟩ := equation hr (A.mem x (Ioo_subset_Ioc_self hx))
  rw [dy.deriv, scaled p hg, eL]

/-! ### Step 4: comparison -/

def Lz (b : ℝ) (y : ℝ → ℝ) (x : ℝ) := L √(y x) (vel b y x / (2 * √(y x)))

/-- An antiderivative of the tangent plane: the time of the cycloid and L_v (z - z₀). -/
def G (hr : 0 < r) (y : ℝ → ℝ) (x : ℝ) :=
  √(2 * r) * Θ hr x + M hr x * (√(y x) - √(Y hr x))
def dG (hr : 0 < r) (b : ℝ) (y : ℝ → ℝ) (x : ℝ) :=
  √(2 * r) * (Y hr x)⁻¹ + (N hr x * (√(y x) - √(Y hr x)) +
    M hr x * (vel b y x / (2 * √(y x)) - slopeY hr x / (2 * √(Y hr x))))

lemma below (hr : 0 < r) {θ : ℝ} (A : Arc r b θ hr) (h : Admissible b B y) {x : ℝ}
    (hx : x ∈ Ioc 0 b) : dG hr b y x ≤ Lz b y x ∧ (y x ≠ Y hr x → dG hr b y x < Lz b y x) := by
  obtain ⟨p, _, _, eL, eM, eN⟩ := equation hr (A.mem x hx)
  have py := h.pos x hx
  have t := tangent (sqrt_pos.mpr p) (sqrt_pos.mpr py) (slopeY hr x / (2 * √(Y hr x)))
    (vel b y x / (2 * √(y x)))
  rw [eM, eN, eL] at t
  exact ⟨t.1, fun ne => t.2 fun e => ne ((sqrt_inj p.le py.le).mp e).symm⟩

lemma derivG (hr : 0 < r) {θ : ℝ} (A : Arc r b θ hr) (h : Admissible b B y) {x : ℝ}
    (hx : x ∈ Ioo 0 b) : HasDerivAt (G hr y) (dG hr b y x) x := by
  have hx' := Ioo_subset_Ioc_self hx
  obtain ⟨p, dY, dM, _⟩ := equation hr (A.mem x hx')
  exact ((dΘ hr (A.mem x hx')).const_mul _).add
    (dM.mul (((h.velocity.2 x hx).sqrt (h.pos x hx').ne').sub (dY.sqrt p.ne')))

lemma continuity (hr : 0 < r) {θ : ℝ} (A : Arc r b θ hr) (h : Admissible b B y) :
    ContinuousOn (dG hr b y) (Ioc 0 b) ∧ ContinuousOn (Lz b y) (Ioc 0 b) := by
  have c := contΘ hr
  have cv := h.velocity.1
  have cy : ContinuousOn (fun x => √(y x)) (Ioc 0 b) := (h.cont.mono Ioc_subset_Icc_self).sqrt
  have cY : Continuous (Y hr) := by unfold Y; fun_prop
  have cM : Continuous (M hr) := by unfold M; fun_prop
  have cN : ContinuousOn (N hr) (Ioc 0 b) :=
    (continuousOn_const.div (Continuous.continuousOn (by fun_prop)) fun x hx =>
      (mul_pos (mul_pos two_pos hr) (sinHalf (A.mem x hx))).ne').neg
  have ny (x) (hx : x ∈ Ioc 0 b) : √(y x) ≠ 0 := (sqrt_pos.mpr (h.pos x hx)).ne'
  have nY (x) (hx : x ∈ Ioc 0 b) : 0 < Y hr x := (equation hr (A.mem x hx)).1
  have cz : ContinuousOn (fun x => vel b y x / (2 * √(y x))) (Ioc 0 b) :=
    cv.div (continuousOn_const.mul cy) fun x hx => mul_ne_zero two_ne_zero (ny x hx)
  have cz0 : ContinuousOn (fun x => slopeY hr x / (2 * √(Y hr x))) (Ioc 0 b) :=
    (continuousSlope hr A).div (continuousOn_const.mul cY.sqrt.continuousOn) fun x hx =>
      mul_ne_zero two_ne_zero (sqrt_pos.mpr (nY x hx)).ne'
  constructor
  · exact (continuousOn_const.mul (cY.continuousOn.inv₀ fun x hx => (nY x hx).ne')).add
      ((cN.mul (cy.sub cY.sqrt.continuousOn)).add (cM.continuousOn.mul (cz.sub cz0)))
  · exact (((cy.inv₀ ny).pow 2).add (continuousOn_const.mul (cz.pow 2))).sqrt

/-- The time on [ε,b] is a lower bound of the time. -/
lemma truncated (hg : 0 < g) (hr : 0 < r) {θ : ℝ} (A : Arc r b θ hr) (h : Admissible b B y)
    {ε : ℝ} (hε : ε ∈ Ioo 0 b) :
    ENNReal.ofReal ((∫ x in ε..b, Lz b y x) / √(2 * g)) ≤ T g b y := by
  have sub : Icc ε b ⊆ Ioc 0 b := fun x hx => ⟨hε.1.trans_le hx.1, hx.2⟩
  have c := ((continuity hr A h).2.mono sub).div_const √(2 * g)
  have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.2.le).mp
    (c.intervalIntegrable_of_Icc (μ := volume) hε.2.le)
  rw [← intervalIntegral.integral_div, integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal i
      (.of_forall fun x => div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (Ioo_subset_Ioo_left hε.1.le))
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx' : x ∈ Ioo 0 b := ⟨hε.1.trans hx.1, hx.2⟩
  rw [(h.velocity.2 x hx').deriv, scaled (h.pos x (Ioo_subset_Ioc_self hx')) hg]
  rfl

lemma comparison (hg : 0 < g) (hr : 0 < r) {θ : ℝ} (hθ : 0 < θ) (A : Arc r b θ hr)
    (hY : Admissible b B (Y hr)) (h : Admissible b B y) (ne : ¬ EqOn y (Y hr) (Icc 0 b)) :
    ENNReal.ofReal (√(2 * r) * θ / √(2 * g)) < T g b y := by
  have : ∃ x₁ ∈ Ioo 0 b, y x₁ ≠ Y hr x₁ := by
    by_contra! all
    refine ne fun x hx => ?_
    rcases hx.1.eq_or_lt with rfl | l
    · rw [h.start, hY.start]
    rcases hx.2.eq_or_lt with rfl | u
    · rw [h.finish, hY.finish]
    exact all x ⟨l, u⟩
  obtain ⟨x₁, h₁, ne₁⟩ := this
  obtain ⟨cG, cL⟩ := continuity hr A h
  let D := fun x => Lz b y x - dG hr b y x
  have cD : ContinuousOn D (Ioc 0 b) := cL.sub cG
  have D0 (x) (hx : x ∈ Ioc 0 b) : 0 ≤ D x := sub_nonneg.mpr (below hr A h hx).1
  have sub {ε : ℝ} (hε : 0 < ε) : Icc ε b ⊆ Ioc 0 b := fun x hx => ⟨hε.trans_le hx.1, hx.2⟩
  let δ := ∫ x in x₁..b, D x
  have δ0 : 0 < δ := intervalIntegral.integral_pos h₁.2 (cD.mono (sub h₁.1))
    (fun x hx => D0 x ⟨h₁.1.trans hx.1, hx.2⟩)
    ⟨x₁, left_mem_Icc.mpr h₁.2.le, sub_pos.mpr ((below hr A h (Ioo_subset_Ioc_self h₁)).2 ne₁)⟩
  -- integrate from ε to b
  have bound (ε) (hε : ε ∈ Ioo 0 x₁) :
      ENNReal.ofReal ((√(2 * r) * θ - G hr y ε + δ) / √(2 * g)) ≤ T g b y := by
    have hb : ε < b := hε.2.trans h₁.2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (truncated hg hr A h ⟨hε.1, hb⟩)
    refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
    have iG := (cG.mono (sub hε.1)).intervalIntegrable_of_Icc (μ := volume) hb.le
    have iL := (cL.mono (sub hε.1)).intervalIntegrable_of_Icc (μ := volume) hb.le
    have cont : ContinuousOn (G hr y) (Icc ε b) := by
      have c := contΘ hr
      have cy := (h.cont.mono (Icc_subset_Icc hε.1.le le_rfl)).sqrt
      have cY : Continuous (Y hr) := by unfold Y; fun_prop
      have cM : Continuous (M hr) := by unfold M; fun_prop
      exact (continuous_const.mul c).continuousOn.add
        (cM.continuousOn.mul (cy.sub cY.sqrt.continuousOn))
    have ftc := integral_eq_sub_of_hasDerivAt_of_le hb.le cont
      (fun x hx => derivG hr A h ⟨hε.1.trans hx.1, hx.2⟩) iG
    have Gb : G hr y b = √(2 * r) * θ := by simp [G, h.finish, hY.finish, A.right]
    have diff := intervalIntegral.integral_sub iL iG
    have split := integral_add_adjacent_intervals
      ((cD.mono ((Icc_subset_Icc_right h₁.2.le).trans (sub hε.1))).intervalIntegrable_of_Icc
        (μ := volume) hε.2.le)
      ((cD.mono (sub h₁.1)).intervalIntegrable_of_Icc (μ := volume) h₁.2.le)
    have first : 0 ≤ ∫ x in ε..x₁, D x := intervalIntegral.integral_nonneg hε.2.le
      fun x hx => D0 x ⟨hε.1.trans_le hx.1, hx.2.trans h₁.2.le⟩
    change ∫ x in ε..b, D x = _ at diff
    rw [ftc, Gb] at diff
    change _ + δ = _ at split
    linarith
  -- let ε tend to 0; |L_v| ≤ 2 and z(0) = z₀(0) = 0
  have Glimit : Tendsto (G hr y) (𝓝[>] 0) (𝓝 0) := by
    have hb : 0 < b := h₁.1.trans h₁.2
    have near : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 b] 0 := by
      rw [nhdsWithin_Icc_eq_nhdsGE hb]
      exact nhdsWithin_mono _ Ioi_subset_Ici_self
    have t1 : Tendsto (fun x => √(y x)) (𝓝[>] 0) (𝓝 0) := by
      have := (h.cont 0 (left_mem_Icc.mpr hb.le)).sqrt.mono_left near
      simpa [h.start] using this
    have t2 : Tendsto (fun x => √(Y hr x)) (𝓝[>] 0) (𝓝 0) := by
      have := (hY.cont 0 (left_mem_Icc.mpr hb.le)).sqrt.mono_left near
      simpa [hY.start] using this
    have t3 : Tendsto (fun x => √(2 * r) * Θ hr x) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const.mul (contΘ hr)).tendsto (0 : ℝ) (f := fun x =>
        √(2 * r) * Θ hr x)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [A.left] using this
    have t4 : Tendsto (fun x => M hr x * (√(y x) - √(Y hr x))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x => 2 * |√(y x) - √(Y hr x)|) (fun x => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        unfold M
        rw [abs_mul, abs_two]
        linarith [abs_cos_le_one (Θ hr x / 2)]
      · simpa using ((t1.sub t2).abs.const_mul 2)
    have t := t3.add t4
    rw [add_zero] at t
    exact t
  have limit := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := √(2 * r) * θ)).sub
    Glimit).add_const δ |>.div_const √(2 * g))
  have le := le_of_tendsto limit (Filter.eventually_of_mem (Ioo_mem_nhdsGT h₁.1) bound)
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_) le
  · rw [sub_zero]
    positivity
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- ana.variations.brachistochrone.proof. Exactly one arc of a cycloid ends in (b,B); it is the
graph of an admissible function, its time is θ √(r/g), and every other admissible function needs
strictly more time. -/
theorem brachistochrone (hg : 0 < g) (hb : 0 < b) (hB : 0 < B) :
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ioo 0 (2 * π) ∧
      p.1 * (p.2 - sin p.2) = b ∧ p.1 * (1 - cos p.2) = B) ∧
    ∀ r θ : ℝ, 0 < r → θ ∈ Ioo 0 (2 * π) → r * (θ - sin θ) = b → r * (1 - cos θ) = B →
      ∃ y₀, Admissible b B y₀ ∧
        (fun t => r * (t - sin t)) '' Icc 0 θ = Icc 0 b ∧
        (∀ t ∈ Icc 0 θ, y₀ (r * (t - sin t)) = r * (1 - cos t)) ∧
        T g b y₀ = ENNReal.ofReal (θ * √(r / g)) ∧
        ∀ y, Admissible b B y → ¬ EqOn y y₀ (Icc 0 b) → T g b y₀ < T g b y := by
  refine ⟨endpoint hb hB, fun r θ hr hθ e1 e2 => ?_⟩
  have A := arc hr hθ e1
  have hY := cycloidAdmissible hr A e2
  have time := cycloidTime hg hr hb A
  refine ⟨Y hr, hY, ?_, fun t _ => ?_, ?_, fun y h ne => ?_⟩
  · have c : Continuous (X r) := by unfold X; fun_prop
    have := c.image_Icc_of_strictMono (monoX hr) (a := 0) (b := θ)
    rw [show X r 0 = 0 by simp [X], show X r θ = b from e1] at this
    exact this
  · unfold Y
    rw [show Θ hr (r * (t - sin t)) = t from place hr t]
  · rw [time]
    congr 1
    rw [mul_comm √(2 * r), mul_div_assoc, ← sqrt_div (by positivity)]
    congr 2
    field_simp
  · rw [time]
    exact comparison hg hr hθ.1 A hY h ne

end Arche.Lessons.Variations.Brachistochrone
