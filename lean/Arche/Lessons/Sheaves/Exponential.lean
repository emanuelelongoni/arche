import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Arche.Lessons.Conformal.Star
import Arche.Lessons.Sheaves.Tools
import Arche.Lessons.Sheaves.Exact

/-! # The exponential sequence -/

open TopologicalSpace Topology Filter Set Complex
open scoped Real
noncomputable section
namespace Arche.Lessons.Sheaves.Exponential

/-! ## Step 2: the winding number -/

/-- Holomorphic without zeros on `ℂ ∖ 0`. -/
def Good (h : ℂ → ℂ) : Prop := ∀ z ≠ 0, DifferentiableAt ℂ h z ∧ h z ≠ 0

lemma circle_ne (t : ℝ) : circleMap 0 1 t ≠ 0 := circleMap_ne_center one_ne_zero

lemma deriv_diff {h : ℂ → ℂ} (H : ∀ z ≠ 0, DifferentiableAt ℂ h z) :
    DifferentiableOn ℂ (deriv h) {0}ᶜ :=
  DifferentiableOn.deriv (fun z hz => (H z hz).differentiableWithinAt) isOpen_compl_singleton

lemma quot_diff {h : ℂ → ℂ} (H : Good h) : DifferentiableOn ℂ (fun z => deriv h z / h z) {0}ᶜ :=
  (deriv_diff fun z hz => (H z hz).1).div (fun z hz => (H z hz).1.differentiableWithinAt)
    fun z hz => (H z hz).2

/-- The integrand of `∫_γ q dz` is continuous. -/
lemma integrand {q : ℂ → ℂ} (hq : ContinuousOn q {0}ᶜ) :
    Continuous fun t : ℝ => circleMap 0 1 t * I * q (circleMap 0 1 t) :=
  ((continuous_circleMap 0 1).mul continuous_const).mul
    (hq.comp_continuous (continuous_circleMap 0 1) circle_ne)

lemma integral_eq (q : ℂ → ℂ) : (∮ z in C(0, 1), q z) =
    ∫ t in (0 : ℝ)..2 * π, circleMap 0 1 t * I * q (circleMap 0 1 t) := by
  simp [circleIntegral, smul_eq_mul]

/-- `n(h) = 1 / (2πi) ∫_γ h'/h dz`. -/
def winding (h : ℂ → ℂ) : ℂ := (2 * π * I)⁻¹ * ∮ z in C(0, 1), deriv h z / h z

/-- `n(h)` is an integer: the derivative of `h(γ(t)) e^{-ℓ(t)}` is `0`. -/
lemma winding_int {h : ℂ → ℂ} (H : Good h) : ∃ n : ℤ, winding h = n := by
  let j : ℝ → ℂ := fun t => circleMap 0 1 t * I * (deriv h (circleMap 0 1 t) / h (circleMap 0 1 t))
  have hj : Continuous j := integrand (quot_diff H).continuousOn
  let l : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, j s
  have dl (t : ℝ) : HasDerivAt l (j t) t := intervalIntegral.integral_hasDerivAt_right
    (hj.intervalIntegrable _ _) hj.stronglyMeasurable.stronglyMeasurableAtFilter hj.continuousAt
  have dk (t : ℝ) : HasDerivAt (fun t => h (circleMap 0 1 t) * exp (-l t)) 0 t := by
    have h1 : HasDerivAt (fun t => h (circleMap 0 1 t))
        (deriv h (circleMap 0 1 t) * (circleMap 0 1 t * I)) t :=
      (H _ (circle_ne t)).1.hasDerivAt.comp t (hasDerivAt_circleMap 0 1 t)
    convert h1.mul (dl t).neg.cexp using 1
    have := (H _ (circle_ne t)).2
    simp only [j]
    field_simp
    ring
  have const := is_const_of_deriv_eq_zero (fun t => (dk t).differentiableAt)
    (fun t => (dk t).deriv) (2 * π) 0
  have l0 : l 0 = 0 := intervalIntegral.integral_same
  have per : circleMap 0 1 (2 * π) = circleMap 0 1 0 := by simp [circleMap]
  simp only [per, l0, neg_zero, exp_zero, mul_one] at const
  have one : exp (-l (2 * π)) = 1 := mul_left_cancel₀ (H _ (circle_ne 0)).2 (const.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 one
  refine ⟨-n, ?_⟩
  have e : (∮ z in C(0, 1), deriv h z / h z) = l (2 * π) := integral_eq _
  rw [winding, e, ← neg_neg (l _), hn]
  have := Complex.two_pi_I_ne_zero
  field_simp
  push_cast
  ring

/-- `n(hk) = n(h) + n(k)`. -/
lemma winding_mul {h k : ℂ → ℂ} (H : Good h) (K : Good k) :
    winding (fun z => h z * k z) = winding h + winding k := by
  have cont {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q {0}ᶜ) : CircleIntegrable q 0 1 :=
    (hq.continuousOn.mono fun z hz => by
      rintro rfl; simp at hz).circleIntegrable zero_le_one
  rw [winding, winding, winding, ← mul_add, ← circleIntegral.integral_add
    (cont (quot_diff H)) (cont (quot_diff K))]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have := (H z z0).2
  have := (K z z0).2
  have d : deriv (fun z => h z * k z) z = deriv h z * k z + h z * deriv k z :=
    ((H z z0).1.hasDerivAt.mul (K z z0).1.hasDerivAt).deriv
  rw [d]
  field_simp

/-! ## Step 3: the quotient -/

lemma good_id : Good fun z => z := fun _ hz => ⟨differentiableAt_id, hz⟩

lemma winding_id : winding (fun z => z) = 1 := by
  have := circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
  simp only [sub_zero] at this
  simp only [winding, deriv_id'', one_div, this]
  exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero

lemma good_exp {f : ℂ → ℂ} (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) : Good fun z => exp (f z) :=
  fun z hz => ⟨(hf z hz).cexp, exp_ne_zero _⟩

lemma winding_exp {f : ℂ → ℂ} (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) :
    winding (fun z => exp (f z)) = 0 := by
  have ne {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := by rintro rfl; simp at hz
  have : (∮ z in C(0, 1), deriv (fun z => exp (f z)) z / exp (f z)) = ∮ z in C(0, 1), deriv f z :=
    circleIntegral.integral_congr zero_le_one fun z hz => by
      rw [(hf z (ne hz)).hasDerivAt.cexp.deriv]
      field_simp [exp_ne_zero]
  rw [winding, this, circleIntegral.integral_eq_zero_of_hasDerivWithinAt zero_le_one
    (f := f) fun z hz => (hf z (ne hz)).hasDerivAt.hasDerivWithinAt, mul_zero]

lemma good_zpow {h : ℂ → ℂ} (H : Good h) (n : ℤ) : Good fun z => h z ^ n := fun z hz =>
  ⟨(H z hz).1.zpow (Or.inl (H z hz).2), zpow_ne_zero _ (H z hz).2⟩

lemma winding_congr {h k : ℂ → ℂ} (e : ∀ z ≠ 0, h z = k z) : winding h = winding k := by
  rw [winding, winding]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have : h =ᶠ[𝓝 z] k := by
    filter_upwards [isOpen_compl_singleton.mem_nhds z0] with w hw using e w hw
  simp only [this.deriv_eq, e z z0]

lemma winding_one : winding (fun _ => 1) = 0 := by simp [winding, circleIntegral]

lemma winding_zpow (n : ℤ) : winding (fun z => z ^ n) = n := by
  induction n using Int.induction_on with
  | zero => simpa using winding_one
  | succ n ih =>
    rw [winding_congr (k := fun z => z ^ (n : ℤ) * z) fun z hz => zpow_add_one₀ hz _,
      winding_mul (good_zpow good_id _) good_id, ih, winding_id]
    push_cast; ring
  | pred n ih =>
    have := winding_mul (good_zpow good_id (-(n : ℤ) - 1)) good_id
    rw [winding_congr (k := fun z => z ^ (-(n : ℤ))) fun z hz => by
      rw [← zpow_add_one₀ hz]; congr 1; ring, ih, winding_id] at this
    push_cast at this ⊢
    linear_combination -this

/-- A holomorphic function on `ℂ ∖ 0` with the integral `0` over the unit circle has a primitive:
primitives on two slit planes are compared in the upper and in the lower half plane. -/
lemma primitive {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q {0}ᶜ) (h0 : (∮ z in C(0, 1), q z) = 0) :
    ∃ F : ℂ → ℂ, ∀ z ≠ 0, HasDerivAt F (q z) z := by
  let B : Set ℂ := {z | -z ∈ slitPlane}
  have oB : IsOpen B := isOpen_slitPlane.preimage continuous_neg
  have A0 {z : ℂ} (hz : z ∈ slitPlane) : z ≠ 0 := slitPlane_ne_zero hz
  have B0 {z : ℂ} (hz : z ∈ B) : z ≠ 0 := neg_ne_zero.1 (slitPlane_ne_zero hz)
  have sB : StarConvex ℝ (-1) B := fun z hz a b ha hb hab => by
    have := starConvex_one_slitPlane hz ha hb hab
    change -(a • (-1 : ℂ) + b • z) ∈ slitPlane
    simpa [neg_add, add_comm] using this
  obtain ⟨F₁, d₁, e₁⟩ := (Conformal.Star.star isOpen_slitPlane one_mem_slitPlane
    starConvex_one_slitPlane (hq.mono fun z hz => A0 hz)).1
  obtain ⟨F₂, d₂, e₂⟩ := (Conformal.Star.star oB (by simp [B]) sB (hq.mono fun z hz => B0 hz)).1
  have D₁ (z) (hz : z ∈ slitPlane) : HasDerivAt F₁ (q z) z :=
    e₁ z hz ▸ (d₁.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have D₂ (z) (hz : z ∈ B) : HasDerivAt F₂ (q z) z :=
    e₂ z hz ▸ (d₂.differentiableAt (oB.mem_nhds hz)).hasDerivAt
  -- the difference is constant on both half planes
  have cst (S : Set ℂ) (oS : IsOpen S) (cS : Convex ℝ S) (hS : ∀ z ∈ S, z.im ≠ 0) (z w : ℂ)
      (hz : z ∈ S) (hw : w ∈ S) : F₁ z - F₂ z = F₁ w - F₂ w := by
    have D (z) (hz : z ∈ S) : HasDerivAt (fun z => F₁ z - F₂ z) 0 z := by
      have := (D₁ z (Or.inr (hS z hz))).sub (D₂ z (Or.inr (by simpa using hS z hz)))
      rw [sub_self] at this
      exact this
    exact oS.is_const_of_deriv_eq_zero cS.isPreconnected
      (fun x hx => (D x hx).differentiableAt.differentiableWithinAt) (fun {x} hx => (D x hx).deriv) hz hw
  have up (z : ℂ) (hz : 0 < z.im) : F₁ z - F₂ z = F₁ I - F₂ I :=
    cst {z | 0 < z.im} (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt 0)
      (fun z hz => ne_of_gt hz) z I hz (by simp)
  have low (z : ℂ) (hz : z.im < 0) : F₁ z - F₂ z = F₁ (-I) - F₂ (-I) :=
    cst {z | z.im < 0} (isOpen_lt continuous_im continuous_const) (convex_halfSpace_im_lt 0)
      (fun z hz => ne_of_lt hz) z (-I) hz (by simp)
  -- the integral over the circle is the difference of the two constants
  have part (F : ℂ → ℂ) (a b : ℝ) (h : ∀ t ∈ uIcc a b, HasDerivAt F (q (circleMap 0 1 t))
      (circleMap 0 1 t)) : (∫ t in a..b, circleMap 0 1 t * I * q (circleMap 0 1 t)) =
      F (circleMap 0 1 b) - F (circleMap 0 1 a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (circleMap 0 1 t))
      (fun t ht => ?_) ((integrand hq.continuousOn).intervalIntegrable _ _)
    rw [mul_comm]
    exact (h t ht).comp t (hasDerivAt_circleMap 0 1 t)
  have re (t : ℝ) : (circleMap 0 1 t).re = Real.cos t := by simp [circleMap, exp_ofReal_mul_I_re]
  have im (t : ℝ) : (circleMap 0 1 t).im = Real.sin t := by simp [circleMap, exp_ofReal_mul_I_im]
  have pi := Real.pi_pos
  have c0 : circleMap 0 1 0 = 1 := by simp [circleMap]
  have c4 : circleMap 0 1 (2 * π) = 1 := by simp [circleMap]
  have c1 : circleMap 0 1 (π / 2) = I := by
    apply Complex.ext <;> simp [re, im]
  have e3 : 3 * π / 2 = π + π / 2 := by ring
  have c3 : circleMap 0 1 (3 * π / 2) = -I := by
    apply Complex.ext
    · rw [re, e3, Real.cos_add]; simp
    · rw [im, e3, Real.sin_add]; simp
  have p1 := part F₁ 0 (π / 2) fun t ht => D₁ _ (by
    rw [uIcc_of_le (by positivity)] at ht
    rcases ht.1.eq_or_lt with rfl | h
    · rw [c0]; exact one_mem_slitPlane
    · exact Or.inr (by rw [im]; exact (Real.sin_pos_of_pos_of_lt_pi h (by linarith [ht.2])).ne'))
  have p2 := part F₂ (π / 2) (3 * π / 2) fun t ht => D₂ _ (by
    rw [uIcc_of_le (by linarith)] at ht
    by_cases h : Real.sin t = 0
    · refine Or.inl ?_
      rw [neg_re, re, neg_pos]
      refine lt_of_le_of_ne (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])) ?_
      intro h'
      have := Real.sin_sq_add_cos_sq t
      rw [h, h'] at this; norm_num at this
    · exact Or.inr (by rw [neg_im, im]; exact neg_ne_zero.2 h))
  have p3 := part F₁ (3 * π / 2) (2 * π) fun t ht => D₁ _ (by
    rw [uIcc_of_le (by linarith)] at ht
    rcases ht.2.eq_or_lt with rfl | h
    · rw [c4]; exact one_mem_slitPlane
    · refine Or.inr ?_
      rw [im, ← Real.sin_sub_two_pi]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.1])).ne)
  have ii (a b : ℝ) := (integrand hq.continuousOn).intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [integral_eq, ← intervalIntegral.integral_add_adjacent_intervals (ii 0 (π / 2)) (ii _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (π / 2) (3 * π / 2)) (ii _ _),
    p1, p2, p3, c0, c1, c3, c4] at h0
  have same (z : ℂ) (hz : z.im ≠ 0) : F₁ z = F₂ z + (F₁ I - F₂ I) := by
    rcases hz.lt_or_gt with h | h
    · linear_combination low z h - h0
    · linear_combination up z h
  -- the two primitives fit together
  classical
  refine ⟨fun z => if z ∈ slitPlane then F₁ z else F₂ z + (F₁ I - F₂ I), fun z hz => ?_⟩
  by_cases h : z ∈ slitPlane
  · refine (D₁ z h).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_slitPlane.mem_nhds h] with w hw
    simp only [hw, ite_true]
  · have hB : z ∈ B := by
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
      refine Or.inl ?_
      rw [neg_re, neg_pos]
      exact lt_of_le_of_ne h.1 fun h' => hz (Complex.ext h' h.2)
    refine ((D₂ z hB).add_const (F₁ I - F₂ I)).congr_of_eventuallyEq ?_
    filter_upwards [oB.mem_nhds hB] with w hw
    split_ifs with hA
    · refine same w fun h => ?_
      rcases hA with h' | h'
      · rcases hw with h'' | h''
        · rw [neg_re] at h''; linarith
        · exact h'' (by rw [neg_im, h, neg_zero])
      · exact h' h
    · rfl

/-- `h = z ^ n e ^ f` with `n = n(h)`. -/
lemma factor {h : ℂ → ℂ} (H : Good h) : ∃ (n : ℤ) (f : ℂ → ℂ),
    (∀ z ≠ 0, DifferentiableAt ℂ f z) ∧ ∀ z ≠ 0, h z = z ^ n * exp (f z) := by
  obtain ⟨n, hn⟩ := winding_int H
  let k : ℂ → ℂ := fun z => h z * z ^ (-n)
  have K : Good k := fun z hz => ⟨(H z hz).1.mul (good_zpow good_id (-n) z hz).1,
    mul_ne_zero (H z hz).2 (good_zpow good_id (-n) z hz).2⟩
  have k0 : (∮ z in C(0, 1), deriv k z / k z) = 0 := by
    have : winding k = 0 := by
      rw [winding_mul H (good_zpow good_id (-n)), hn, winding_zpow]; push_cast; ring
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero Complex.two_pi_I_ne_zero)
  obtain ⟨f, hf⟩ := primitive (quot_diff K) k0
  have D (z : ℂ) (hz : z ≠ 0) : HasDerivAt (fun z => k z * exp (-f z)) 0 z := by
    convert (K z hz).1.hasDerivAt.mul (hf z hz).neg.cexp using 1
    have := (K z hz).2
    field_simp
    ring
  have const (z : ℂ) (hz : z ≠ 0) : k z * exp (-f z) = k 1 * exp (-f 1) :=
    isOpen_compl_singleton.is_const_of_deriv_eq_zero (s := {(0 : ℂ)}ᶜ)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
      (fun x hx => (D x hx).differentiableAt.differentiableWithinAt) (fun {x} hx => (D x hx).deriv)
      hz one_ne_zero
  have c0 : k 1 * exp (-f 1) ≠ 0 := mul_ne_zero (K 1 one_ne_zero).2 (exp_ne_zero _)
  refine ⟨n, fun z => f z + log (k 1 * exp (-f 1)),
    fun z hz => (hf z hz).differentiableAt.add_const _, fun z hz => ?_⟩
  rw [exp_add, exp_log c0, ← const z hz, exp_neg]
  have := exp_ne_zero (f z)
  have := zpow_ne_zero n hz
  simp only [k, zpow_neg]
  field_simp

/-- The exponent is unique. -/
lemma exponent {f : ℂ → ℂ} (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) {h : ℂ → ℂ} {n : ℤ}
    (e : ∀ z ≠ 0, h z = z ^ n * exp (f z)) : winding h = n := by
  rw [winding_congr e, winding_mul (good_zpow good_id n) (good_exp hf), winding_zpow,
    winding_exp hf, add_zero]

/-! ## The morphisms -/

variable (X : Opens ℂ)

lemma emb : IsOpenEmbedding (Subtype.val : X → ℂ) := X.2.isOpenEmbedding_subtypeVal

/-- `n ↦ 2πi n`. -/
def period : Hom (constantSheaf X ℤ) (holomorphic X) where
  app U := AddMonoidHom.mk' (fun n => ⟨fun x => 2 * π * I * (n.1 x : ℂ), fun x => by
      obtain ⟨V, oV, hV, h⟩ := IsLocallyConstant.exists_open n.2 x
      refine (differentiableAt_const (2 * π * I * (n.1 x : ℂ))).congr_of_eventuallyEq ?_
      have := near (emb X) (U := ⟨_, U.2.isOpenMap_subtypeVal V oV⟩) (x := x.1) ⟨x, hV, rfl⟩
        (p := fun y => ext Subtype.val (fun x : U => 2 * π * I * (n.1 x : ℂ)) y =
          2 * π * I * (n.1 x : ℂ))
      refine this ?_
      rintro ⟨-, u, hu, rfl⟩
      rw [ext_apply (emb X), h u hu]⟩) fun a b => Subtype.ext (funext fun x => by
        change 2 * π * I * ((a.1 x + b.1 x : ℤ) : ℂ) = _
        push_cast; exact mul_add _ _ _)
  naturality _ _ := rfl

/-- The number `e ^ a ≠ 0`. -/
def expUnit (a : ℂ) : Additive ℂˣ := .ofMul (Units.mk0 (exp a) (exp_ne_zero a))

lemma expUnit_add (a b : ℂ) : expUnit (a + b) = expUnit a + expUnit b :=
  congrArg Additive.ofMul (Units.ext (exp_add a b))

lemma expUnit_eq_zero {a : ℂ} : expUnit a = 0 ↔ exp a = 1 :=
  ⟨fun h => congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) h,
    fun h => congrArg Additive.ofMul (Units.ext h)⟩

/-- `f ↦ e ^ f`. -/
def expo : Hom (holomorphic X) (holomorphicUnits X) where
  app U := AddMonoidHom.mk' (fun f => ⟨fun x => expUnit (f.1 x),
    good_of (emb X) (g := fun z => expUnit (ext Subtype.val f.1 z))
      (fun u => by rw [ext_apply (emb X)]) fun u => (f.2 u).cexp⟩)
    fun _ _ => Subtype.ext (funext fun _ => expUnit_add _ _)
  naturality _ _ := rfl

/-! ## Step 1: exactness -/

/-- The kernel: a holomorphic function with `e ^ f = 1` has values in `2πiℤ`, so it is locally
constant. -/
lemma kernel {U : Opens X} (f : (holomorphic X).sec U) (hf : (expo X).app U f = 0) :
    ∃ n, (period X).app U n = f := by
  have h (x : U) : ∃ n : ℤ, f.1 x = n * (2 * π * I) :=
    exp_eq_one_iff.1 (expUnit_eq_zero.1 (congrFun (congrArg Subtype.val hf) x))
  choose n hn using h
  have cf : Continuous f.1 := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have := (f.2 x).continuousAt.comp (f := fun u : U => u.1.1)
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt
    exact this.congr (Eventually.of_forall fun u => ext_apply (emb X) f.1 u)
  have cn : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have : Continuous fun x => (f.1 x / (2 * π * I)).re :=
      continuous_re.comp (cf.div_const _)
    refine this.congr fun x => ?_
    rw [hn, mul_div_assoc, div_self Complex.two_pi_I_ne_zero, mul_one, intCast_re]
    rfl
  refine ⟨⟨n, (IsLocallyConstant.iff_continuous n).2 cn⟩, Subtype.ext (funext fun x => ?_)⟩
  exact (mul_comm _ _).trans (hn x).symm

lemma period_injective (U : Opens X) : Function.Injective ((period X).app U) := fun _ _ h =>
  Subtype.ext (funext fun x => Int.cast_injective
    (mul_left_cancel₀ Complex.two_pi_I_ne_zero (congrFun (congrArg Subtype.val h) x)))

/-- On a disc in `U` a section without zeros is an exponential. -/
lemma local_log {U : Opens X} (h : (holomorphicUnits X).sec U) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (_ : x ∈ W) (k : W ≤ U) (f : (holomorphic X).sec W),
      (expo X).app W f = (holomorphicUnits X).res k h := by
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.1 ((emb X).isOpenMap _ U.2) x.1 ⟨x, hx, rfl⟩
  let g : ℂ → ℂ := fun z => ((ext Subtype.val h.1 z).toMul : ℂ)
  have dg : DifferentiableOn ℂ g (Metric.ball x.1 r) := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hU hz
    exact (h.2 ⟨u, hu⟩).differentiableWithinAt
  obtain ⟨f, _, df, _, hf⟩ := (Conformal.Star.star Metric.isOpen_ball (Metric.mem_ball_self hr)
    ((convex_ball x.1 r).starConvex (Metric.mem_ball_self hr)) dg).2 fun _ _ => Units.ne_zero _
  let W : Opens X := ⟨Subtype.val ⁻¹' Metric.ball x.1 r, Metric.isOpen_ball.preimage
    continuous_subtypeVal⟩
  have k : W ≤ U := fun y hy => by
    obtain ⟨u, hu, e⟩ := hU hy
    exact Subtype.ext e ▸ hu
  refine ⟨W, Metric.mem_ball_self hr, k, ⟨fun u => f u.1.1, good_of (emb X) (g := f)
    (fun _ => rfl) fun u => df.differentiableAt (Metric.isOpen_ball.mem_nhds u.2)⟩,
    Subtype.ext (funext fun u => ?_)⟩
  refine congrArg Additive.ofMul (Units.ext ((hf u.1.1 u.2).1.symm.trans ?_))
  exact congrArg (fun a : Additive ℂˣ => (a.toMul : ℂ)) (ext_apply (emb X) h.1 ⟨u.1, k u.2⟩)

/-- Part (a). -/
theorem exact : Exact.ShortExact (period X) (expo X) where
  inj := Stalks.stalk_injective _ (period_injective X)
  mid x g := by
    constructor
    · intro hg
      obtain ⟨U, hU, f, rfl⟩ := (holomorphic X).exists_germ g
      rw [Hom.stalk_germ, Presheaf.germ_eq_zero_iff] at hg
      obtain ⟨W, hW, k, e⟩ := hg
      rw [← Hom.naturality] at e
      obtain ⟨n, hn⟩ := kernel X _ e
      exact ⟨(constantSheaf X ℤ).germ hW n, by rw [Hom.stalk_germ, hn, Presheaf.germ_res]⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨U, hU, n, rfl⟩ := (constantSheaf X ℤ).exists_germ n
      rw [Hom.stalk_germ, Hom.stalk_germ]
      refine (congrArg ((holomorphicUnits X).germ hU) ?_).trans (map_zero _)
      refine Subtype.ext (funext fun u => expUnit_eq_zero.2 (exp_eq_one_iff.2 ⟨n.1 u, ?_⟩))
      exact mul_comm _ _
  surj x g := by
    obtain ⟨U, hU, h, rfl⟩ := (holomorphicUnits X).exists_germ g
    exact (Stalks.mem_range_stalk _ hU h).2 (local_log X h hU)

/-! ## Part (b) -/

/-- The punctured plane `ℂ ∖ 0`. -/
def Plane : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The value of a section of `𝒪*(ℂ ∖ 0)`. -/
def value (h : (holomorphicUnits Plane).sec ⊤) (z : Plane) : ℂ :=
  ((h.1 ⟨z, trivial⟩).toMul : ℂ)

/-- The section `z` of `𝒪*(ℂ ∖ 0)`. -/
def coordinate : (holomorphicUnits Plane).sec ⊤ :=
  ⟨fun z => .ofMul (Units.mk0 z.1.1 z.1.2), by
    classical
    refine good_of (emb Plane) (g := fun z => if h : z = 0 then 0 else .ofMul (Units.mk0 z h))
      (fun u => dite_eq_right u.1.2) fun u => ?_
    refine differentiableAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds u.1.2] with w hw
    exact congrArg (fun a : Additive ℂˣ => (a.toMul : ℂ)) (dite_eq_right (c := w = 0) hw)⟩

lemma section_good (h : (holomorphicUnits Plane).sec ⊤) :
    Good fun z => ((ext Subtype.val h.1 z).toMul : ℂ) := fun z hz =>
  ⟨h.2 ⟨⟨z, hz⟩, trivial⟩, Units.ne_zero _⟩

lemma section_diff (f : (holomorphic Plane).sec ⊤) (z : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℂ (ext Subtype.val f.1) z := f.2 ⟨⟨z, hz⟩, trivial⟩

/-- `h = z ^ n e ^ f` in `𝒪*(ℂ ∖ 0)`, written additively. -/
def Writes (h : (holomorphicUnits Plane).sec ⊤) (n : ℤ) (f : (holomorphic Plane).sec ⊤) : Prop :=
  h = n • coordinate + (expo Plane).app ⊤ f

lemma writes_iff (h : (holomorphicUnits Plane).sec ⊤) (n : ℤ) (f : (holomorphic Plane).sec ⊤) :
    Writes h n f ↔ ∀ z : Plane, value h z = (z : ℂ) ^ n * exp (f.1 ⟨z, trivial⟩) := by
  have v (z : Plane) : value (n • coordinate + (expo Plane).app ⊤ f) z =
      (z : ℂ) ^ n * exp (f.1 ⟨z, trivial⟩) := by
    let ev : (holomorphicUnits Plane).sec ⊤ →+ Additive ℂˣ :=
      AddMonoidHom.mk' (fun g => g.1 ⟨z, trivial⟩) fun _ _ => rfl
    change ((ev (n • coordinate + (expo Plane).app ⊤ f)).toMul : ℂ) = _
    rw [map_add, map_zsmul, toMul_add, toMul_zsmul, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rfl
  constructor
  · rintro rfl; exact v
  · intro e
    exact Subtype.ext (funext fun z => congrArg Additive.ofMul
      (Units.ext ((e z.1).trans (v z.1).symm)))

/-- For every `h` there is exactly one `n` with `h = z ^ n e ^ f`. -/
lemma exists_unique_exponent (h : (holomorphicUnits Plane).sec ⊤) : ∃! n : ℤ, ∃ f, Writes h n f := by
  obtain ⟨n, f, df, hf⟩ := factor (section_good h)
  have val (z : Plane) : ((ext Subtype.val h.1 z.1).toMul : ℂ) = value h z :=
    congrArg (fun a : Additive ℂˣ => (a.toMul : ℂ)) (ext_apply (emb Plane) h.1 ⟨z, trivial⟩)
  refine ⟨n, ⟨⟨fun z => f z.1.1, good_of (emb Plane) (g := f) (fun _ => rfl)
    fun u => df _ u.1.2⟩, (writes_iff _ _ _).2 fun z => ?_⟩, ?_⟩
  · exact (val z).symm.trans (hf z.1 z.2)
  · rintro m ⟨g, hg⟩
    have h₁ := exponent df hf
    have h₂ := exponent (section_diff g) (h := fun z => ((ext Subtype.val h.1 z).toMul : ℂ)) (n := m)
      fun z hz => (val ⟨z, hz⟩).trans (((writes_iff _ _ _).1 hg ⟨z, hz⟩).trans (by
        rw [← ext_apply (emb Plane) g.1 ⟨⟨z, hz⟩, trivial⟩]))
    exact_mod_cast h₂.symm.trans h₁

/-- The function `z` is not an exponential. -/
lemma coordinate_not_exp : ¬ ∃ f, (expo Plane).app ⊤ f = coordinate := by
  rintro ⟨f, hf⟩
  have h₁ : ∃ f, Writes coordinate 1 f := ⟨0, by rw [Writes, map_zero, add_zero, one_smul]⟩
  have h₀ : ∃ f, Writes coordinate 0 f := ⟨f, by rw [Writes, hf, zero_smul, zero_add]⟩
  exact one_ne_zero ((exists_unique_exponent coordinate).unique h₁ h₀)

/-- The cokernel is `ℤ`, generated by the class of `z`. -/
lemma cokernel : ∃ e : ((holomorphicUnits Plane).sec ⊤ ⧸ ((expo Plane).app ⊤).range) ≃+ ℤ,
    e (QuotientAddGroup.mk coordinate) = 1 := by
  let φ : ℤ →+ (holomorphicUnits Plane).sec ⊤ ⧸ ((expo Plane).app ⊤).range :=
    (QuotientAddGroup.mk' _).comp (zmultiplesHom _ coordinate)
  have hφ (n : ℤ) : φ n = QuotientAddGroup.mk (n • coordinate) := rfl
  have bij : Function.Bijective φ := by
    constructor
    · intro n m e
      rw [hφ, hφ, QuotientAddGroup.eq] at e
      obtain ⟨f, hf⟩ := e
      refine (exists_unique_exponent (m • coordinate)).unique (y₁ := n) (y₂ := m)
        ⟨f, ?_⟩ ⟨0, by rw [Writes, map_zero, add_zero]⟩
      rw [Writes, hf]; abel
    · intro c
      obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨n, ⟨f, hf⟩, -⟩ := exists_unique_exponent h
      refine ⟨n, ?_⟩
      rw [hφ, QuotientAddGroup.eq]
      exact ⟨f, by rw [show h = _ from hf]; abel⟩
  refine ⟨(AddEquiv.ofBijective φ bij).symm, (AddEquiv.symm_apply_eq _).2 ?_⟩
  exact (congrArg _ (one_smul ℤ coordinate).symm)

/-- top.sheaves.exponential.proof. -/
theorem exponential_sequence :
    (∀ X : Opens ℂ, (constantSheaf X ℤ).IsSheaf ∧ (holomorphic X).IsSheaf ∧
      (holomorphicUnits X).IsSheaf ∧ Exact.ShortExact (period X) (expo X)) ∧
    (¬ ∃ f, (expo Plane).app ⊤ f = coordinate) ∧
    (∀ h : (holomorphicUnits Plane).sec ⊤, ∃! n : ℤ, ∃ f : (holomorphic Plane).sec ⊤,
      ∀ z : Plane, value h z = (z : ℂ) ^ n * exp (f.1 ⟨z, trivial⟩)) ∧
    ∃ e : ((holomorphicUnits Plane).sec ⊤ ⧸ ((expo Plane).app ⊤).range) ≃+ ℤ,
      e (QuotientAddGroup.mk coordinate) = 1 := by
  refine ⟨fun X => ⟨functions_isSheaf _, functions_isSheaf _, functions_isSheaf _, exact X⟩,
    coordinate_not_exp, fun h => ?_, cokernel⟩
  simpa only [writes_iff] using exists_unique_exponent h

end Arche.Lessons.Sheaves.Exponential
