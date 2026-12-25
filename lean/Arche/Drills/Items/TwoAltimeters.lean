import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.ana.linearise.antiderivatives.two-altimeters.yaml`.

The plane is `ℂ` as a real normed space: `pt x y` is the point `(x, y)`, and its norm is the usual
length `√(x² + y²)` (`norm_pt`). Only real multiples are used in derivatives, so a derivative is a
map `ℂ →L[ℝ] ℝ`, and its norm is the norm of a linear map for the usual length. A function on an open
set `U` is a function on the whole space whose values outside `U` are never used.
-/

namespace Arche.Drills.Items.TwoAltimeters

open Set Filter Topology

/-- The point `(x, y)` of the plane. -/
def pt (x y : ℝ) : ℂ := ⟨x, y⟩

/-- The norm of the plane is the usual length. -/
theorem norm_pt (x y : ℝ) : ‖pt x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, pt, sq, sq]

/-- The linear map that takes the step `(h, k)` to the number `a h + b k`. -/
noncomputable def form (a b : ℝ) : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM

theorem form_apply (a b h k : ℝ) : form a b (pt h k) = a * h + b * k := by
  simp [form, pt]

/-! ### As far as the road allows -/

/-- The functions of the drill `how-far`: differentiable everywhere, with a derivative of norm at most
`3`, and with the value `2` at `(0, 0)`. -/
def Admitted (f : ℂ → ℝ) : Prop :=
  Differentiable ℝ f ∧ (∀ z, ‖fderiv ℝ f z‖ ≤ 3) ∧ f (pt 0 0) = 2

/-- The function `2 + s (3x + 4y) / 5`, which changes at the pace `s` in the direction from `(0, 0)`
to `(3, 4)`. -/
noncomputable def slope (s : ℝ) (z : ℂ) : ℝ := 2 + s * ((3 * z.re + 4 * z.im) / 5)

theorem slope_admitted {s : ℝ} (hs : |s| ≤ 3) : Admitted (slope s) := by
  have hd : ∀ z, HasFDerivAt (slope s) (form (s * (3 / 5)) (s * (4 / 5))) z := by
    intro z
    have h := ((form (s * (3 / 5)) (s * (4 / 5))).hasFDerivAt (x := z)).const_add 2
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [slope, form, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
    ring
  refine ⟨fun z => (hd z).differentiableAt, fun z => ?_, by simp [slope, pt]⟩
  rw [(hd z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have hw : |(3 * w.re + 4 * w.im) / 5| ≤ ‖w‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg w)
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (4 * w.re - 3 * w.im)]
  have e : form (s * (3 / 5)) (s * (4 / 5)) w = s * ((3 * w.re + 4 * w.im) / 5) := by
    simp only [form, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  rw [e, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hs hw (abs_nonneg _) (by norm_num)

/-- `how-far`: among all admitted functions the largest value at `(3, 4)` is `17` and the smallest is
`-13`. The points have the distance `5`, the values differ by at most `15`, and the two bounds are
reached by the functions that rise and fall at the pace `3` in the direction from `(0, 0)` to
`(3, 4)`. -/
theorem how_far :
    IsGreatest {v | ∃ f, Admitted f ∧ f (pt 3 4) = v} 17 ∧
    IsLeast {v | ∃ f, Admitted f ∧ f (pt 3 4) = v} (-13) ∧
    ‖pt 3 4 - pt 0 0‖ = 5 ∧
    (∀ f, Admitted f → |f (pt 3 4) - f (pt 0 0)| ≤ 3 * 5) ∧
    (Admitted (slope 3) ∧ slope 3 (pt 3 4) = 17) ∧
    (Admitted (slope (-3)) ∧ slope (-3) (pt 3 4) = -13) := by
  have hdist : ‖pt 3 4 - pt 0 0‖ = 5 := by
    have e : pt 3 4 - pt 0 0 = pt 3 4 := by apply Complex.ext <;> simp [pt]
    rw [e, norm_pt, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have key : ∀ f, Admitted f → |f (pt 3 4) - f (pt 0 0)| ≤ 3 * 5 := by
    rintro f ⟨hd, hb, -⟩
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (fun z _ => hd z) (fun z _ => hb z) (mem_univ (pt 0 0)) (mem_univ (pt 3 4))
    rwa [hdist] at h
  have up : Admitted (slope 3) ∧ slope 3 (pt 3 4) = 17 :=
    ⟨slope_admitted (by norm_num), by norm_num [slope, pt]⟩
  have down : Admitted (slope (-3)) ∧ slope (-3) (pt 3 4) = -13 :=
    ⟨slope_admitted (by norm_num), by norm_num [slope, pt]⟩
  refine ⟨⟨⟨_, up⟩, ?_⟩, ⟨⟨_, down⟩, ?_⟩, hdist, key, up, down⟩
  · rintro v ⟨f, hf, rfl⟩
    have h := (abs_le.1 (key f hf)).2
    rw [hf.2.2] at h
    linarith
  · rintro v ⟨f, hf, rfl⟩
    have h := (abs_le.1 (key f hf)).1
    rw [hf.2.2] at h
    linarith

/-- The derivative of `f` has at every point of `U` a norm of at most `1`. -/
def Gentle (U : Set ℂ) (f : ℂ → ℝ) : Prop :=
  ∀ z ∈ U, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ 1

/-- The statement in the drill `which-sets` about a set `U`. -/
def BoundHolds (U : Set ℂ) : Prop :=
  ∀ f : ℂ → ℝ, Gentle U f → ∀ a ∈ U, ∀ b ∈ U, |f b - f a| ≤ ‖b - a‖

/-- If `U` contains with two points the segment between them, the statement is true for `U`. -/
theorem boundHolds_of_convex {U : Set ℂ} (hU : Convex ℝ U) : BoundHolds U := by
  intro f hf a ha b hb
  have h := hU.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun z hz => (hf z hz).1) (fun z hz => (hf z hz).2) ha hb
  rwa [one_mul] at h

/-- The third set: all points at a distance of more than `1` from `0`, without those on the negative
half of the `x`-axis. -/
def cutOutside : Set ℂ := {z | 1 < ‖z‖} \ {z | z.im = 0 ∧ z.re < 0}

theorem cutOutside_slit {z : ℂ} (hz : z ∈ cutOutside) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  rw [not_or, not_lt, not_not] at h
  rcases h.1.lt_or_eq with h1 | h1
  · exact hz.2 ⟨h.2, h1⟩
  · have h0 : z = 0 := Complex.ext h1 h.2
    have h2 : 1 < ‖z‖ := hz.1
    rw [h0, norm_zero] at h2
    linarith

/-- Away from the cut the angle is differentiable, and at the distance `r` from `0` its derivative has
the norm `1 / r`. -/
theorem angle_derivative {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℝ Complex.arg z ∧ ‖fderiv ℝ Complex.arg z‖ = 1 / ‖z‖ := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlog := (Complex.hasStrictDerivAt_log hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h : HasFDerivAt Complex.arg _ z :=
    (Complex.imCLM.hasFDerivAt.comp z hlog).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [Complex.log_im])
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have e : ‖w * z⁻¹‖ = 1 / ‖z‖ * ‖w‖ := by rw [norm_mul, norm_inv]; ring
    rw [← e]
    simpa using Complex.abs_im_le_norm (w * z⁻¹)
  · rw [div_le_iff₀ (norm_pos_iff.2 hz0)]
    have h1 := ContinuousLinearMap.le_opNorm (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)) (Complex.I * z)
    have e : (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)) (Complex.I * z) = 1 := by
      simp [hz0]
    rw [e] at h1
    simpa using h1

/-- On the two sides of the cut there are points of the third set as close together as one likes,
whose angles differ by as nearly `2π` as one likes. -/
theorem across_the_cut {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ cutOutside, ∃ b ∈ cutOutside,
    ‖b - a‖ < ε ∧ 2 * Real.pi - ε < Complex.arg b - Complex.arg a := by
  have hre : (pt (-2) 0).re < 0 := by norm_num [pt]
  have hup := Metric.tendsto_nhdsWithin_nhds.1
    (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre rfl) (ε / 2) (half_pos hε)
  have hdown := Metric.tendsto_nhdsWithin_nhds.1
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre rfl) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hup⟩ := hup
  obtain ⟨δ', hδ', hdown⟩ := hdown
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min (half_pos hε) (lt_min hδ hδ'))
  obtain ⟨ht1, ht2, ht3⟩ : t < ε / 2 ∧ t < δ ∧ t < δ' := by simpa [lt_min_iff] using ht
  have hmem : ∀ s : ℝ, s ≠ 0 → pt (-2) s ∈ cutOutside := by
    refine fun s hs => ⟨?_, fun h => hs h.1⟩
    have h := Complex.abs_re_le_norm (pt (-2) s)
    have h2 : |(pt (-2) s).re| = 2 := by norm_num [pt]
    rw [h2] at h
    exact lt_of_lt_of_le one_lt_two h
  have hvert : ∀ s s' : ℝ, ‖pt (-2) s - pt (-2) s'‖ = |s - s'| := by
    intro s s'
    have e : pt (-2) s - pt (-2) s' = pt 0 (s - s') := by apply Complex.ext <;> simp [pt]
    rw [e, norm_pt, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  refine ⟨pt (-2) (-t), hmem _ (neg_ne_zero.2 ht0.ne'), pt (-2) t, hmem _ ht0.ne', ?_, ?_⟩
  · rw [hvert, sub_neg_eq_add, abs_of_pos (by linarith)]
    linarith
  · have h1 := hup (x := pt (-2) t) ht0.le
      (by rw [dist_eq_norm, hvert, sub_zero, abs_of_pos ht0]; exact ht2)
    have h2 := hdown (x := pt (-2) (-t)) (neg_lt_zero.2 ht0)
      (by rw [dist_eq_norm, hvert, sub_zero, abs_neg, abs_of_pos ht0]; exact ht3)
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith [h1.1, h2.2]

open Classical in
/-- The function with the value `0` on `A` and `K` elsewhere. -/
noncomputable def twoValues (A : Set ℂ) (K : ℝ) (z : ℂ) : ℝ := if z ∈ A then 0 else K

/-- On two open sets without a common point this function has the derivative `0`. -/
theorem twoValues_derivative {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B)
    (K : ℝ) : ∀ z ∈ A ∪ B, HasFDerivAt (twoValues A K) (0 : ℂ →L[ℝ] ℝ) z := by
  rintro z (hz | hz)
  · refine (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq ?_
    filter_upwards [hA.mem_nhds hz] with w hw using ite_eq_left hw
  · refine (hasFDerivAt_const K z).congr_of_eventuallyEq ?_
    filter_upwards [hB.mem_nhds hz] with w hw using ite_eq_right (disjoint_right.1 hd hw)

/-- `which-sets`: the statement is true for the disc and for the half plane, and false for the third
set and for any two open discs without a common point. The disc and the half plane contain with two
points the segment between them. In the third set the angle, between `-π` and `π`, is a
counterexample: its derivative has at the distance `r` the norm `1 / r < 1`, and there are points as
close as one likes whose angles differ by nearly `2π`. On two discs the function with the value `0` on
one and `K` on the other has the derivative `0`, and it is a counterexample as soon as `K` is more than
the distance of the centres. -/
theorem which_sets :
    BoundHolds {z | ‖z‖ < 1} ∧
    BoundHolds {z | 0 < z.im} ∧
    ¬ BoundHolds cutOutside ∧
    (∀ (p q : ℂ) (r s : ℝ), 0 < r → 0 < s → Disjoint (Metric.ball p r) (Metric.ball q s) →
      ¬ BoundHolds (Metric.ball p r ∪ Metric.ball q s)) ∧
    -- the segments
    (∀ a ∈ {z : ℂ | ‖z‖ < 1}, ∀ b ∈ {z : ℂ | ‖z‖ < 1}, segment ℝ a b ⊆ {z | ‖z‖ < 1}) ∧
    (∀ a ∈ {z : ℂ | 0 < z.im}, ∀ b ∈ {z : ℂ | 0 < z.im}, segment ℝ a b ⊆ {z | 0 < z.im}) ∧
    -- the angle
    (∀ z ∈ cutOutside, DifferentiableAt ℝ Complex.arg z ∧
      ‖fderiv ℝ Complex.arg z‖ = 1 / ‖z‖ ∧ 1 / ‖z‖ < 1 ∧
      -Real.pi < Complex.arg z ∧ Complex.arg z < Real.pi) ∧
    (∀ ε > 0, ∃ a ∈ cutOutside, ∃ b ∈ cutOutside,
      ‖b - a‖ < ε ∧ 2 * Real.pi - ε < Complex.arg b - Complex.arg a) ∧
    -- two values on two discs
    (∀ (p q : ℂ) (r s K : ℝ), 0 < r → 0 < s → Disjoint (Metric.ball p r) (Metric.ball q s) →
      ‖q - p‖ < K →
      (∀ z ∈ Metric.ball p r ∪ Metric.ball q s,
        HasFDerivAt (twoValues (Metric.ball p r) K) (0 : ℂ →L[ℝ] ℝ) z) ∧
      (∀ z ∈ Metric.ball p r, twoValues (Metric.ball p r) K z = 0) ∧
      (∀ z ∈ Metric.ball q s, twoValues (Metric.ball p r) K z = K) ∧
      ‖q - p‖ < |twoValues (Metric.ball p r) K q - twoValues (Metric.ball p r) K p|) := by
  have hdisc : Convex ℝ {z : ℂ | ‖z‖ < 1} := by
    have e : {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp
    rw [e]
    exact convex_ball 0 1
  have hhalf : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have hangle : ∀ z ∈ cutOutside, DifferentiableAt ℝ Complex.arg z ∧
      ‖fderiv ℝ Complex.arg z‖ = 1 / ‖z‖ ∧ 1 / ‖z‖ < 1 ∧
      -Real.pi < Complex.arg z ∧ Complex.arg z < Real.pi := by
    intro z hz
    have hs := cutOutside_slit hz
    have h1 : 1 < ‖z‖ := hz.1
    exact ⟨(angle_derivative hs).1, (angle_derivative hs).2,
      (div_lt_one (by linarith)).2 h1, Complex.neg_pi_lt_arg z,
      lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hs).1⟩
  have htwo : ∀ (p q : ℂ) (r s K : ℝ), 0 < r → 0 < s →
      Disjoint (Metric.ball p r) (Metric.ball q s) → ‖q - p‖ < K →
      (∀ z ∈ Metric.ball p r ∪ Metric.ball q s,
        HasFDerivAt (twoValues (Metric.ball p r) K) (0 : ℂ →L[ℝ] ℝ) z) ∧
      (∀ z ∈ Metric.ball p r, twoValues (Metric.ball p r) K z = 0) ∧
      (∀ z ∈ Metric.ball q s, twoValues (Metric.ball p r) K z = K) ∧
      ‖q - p‖ < |twoValues (Metric.ball p r) K q - twoValues (Metric.ball p r) K p| := by
    intro p q r s K hr hs hd hK
    have h0 : ∀ z ∈ Metric.ball p r, twoValues (Metric.ball p r) K z = 0 := fun z hz => ite_eq_left hz
    have h1 : ∀ z ∈ Metric.ball q s, twoValues (Metric.ball p r) K z = K :=
      fun z hz => ite_eq_right (disjoint_right.1 hd hz)
    refine ⟨twoValues_derivative Metric.isOpen_ball Metric.isOpen_ball hd K, h0, h1, ?_⟩
    rw [h0 p (Metric.mem_ball_self hr), h1 q (Metric.mem_ball_self hs), sub_zero]
    exact hK.trans_le (le_abs_self K)
  refine ⟨boundHolds_of_convex hdisc, boundHolds_of_convex hhalf, ?_, ?_,
    fun a ha b hb => hdisc.segment_subset ha hb, fun a ha b hb => hhalf.segment_subset ha hb,
    hangle, fun ε hε => across_the_cut hε, htwo⟩
  · intro h
    obtain ⟨a, ha, b, hb, hab, harg⟩ := across_the_cut one_pos
    have h1 := h Complex.arg
      (fun z hz => ⟨(hangle z hz).1, (hangle z hz).2.1.trans_le (hangle z hz).2.2.1.le⟩) a ha b hb
    have h2 := le_abs_self (Complex.arg b - Complex.arg a)
    linarith [Real.two_le_pi]
  · intro p q r s hr hs hd h
    obtain ⟨h0, -, -, h1⟩ := htwo p q r s (‖q - p‖ + 1) hr hs hd (lt_add_one _)
    refine absurd (h _ (fun z hz => ⟨(h0 z hz).differentiableAt, ?_⟩) p
      (Or.inl (Metric.mem_ball_self hr)) q (Or.inr (Metric.mem_ball_self hs))) (not_le.2 h1)
    rw [(h0 z hz).fderiv, norm_zero]
    exact zero_le_one

/-! ### How many constants? -/

section Pieces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Whoever knows the derivative of `f` at every point of `U`, and the values of `f` at the points of
`S`, knows `f` on `U`: each function on `U` with the same derivative and the same values at the points
of `S` is `f`. -/
def Determines (U : Set E) (f : E → ℝ) (S : Set E) : Prop :=
  ∀ g : E → ℝ, (∀ x ∈ U, DifferentiableAt ℝ g x ∧ fderiv ℝ g x = fderiv ℝ f x) →
    (∀ x ∈ S, g x = f x) → ∀ x ∈ U, g x = f x

/-- `U` consists of the pieces `V i`: they are open, not empty and connected, and no two of them have
a common point. -/
structure Pieces {ι : Type*} (U : Set E) (V : ι → Set E) : Prop where
  isOpen : ∀ i, IsOpen (V i)
  nonempty : ∀ i, (V i).Nonempty
  connected : ∀ i, IsPreconnected (V i)
  disjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j)
  union : ⋃ i, V i = U

variable {ι : Type*} {U : Set E} {V : ι → Set E} {f : E → ℝ}

/-- One value for each piece is necessary, and it is enough. -/
theorem determines_iff (hV : Pieces U V) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (S : Set E) :
    Determines U f S ↔ ∀ i, ∃ x ∈ S, x ∈ V i := by
  classical
  have hsub : ∀ i, V i ⊆ U := fun i => hV.union ▸ subset_iUnion V i
  constructor
  · intro h i
    by_contra hS
    push Not at hS
    -- add `1` on the piece without a point of `S`
    let g : E → ℝ := fun x => if x ∈ V i then f x + 1 else f x
    have hg : ∀ x ∈ U, HasFDerivAt g (fderiv ℝ f x) x := by
      intro x hx
      have hfx := (hf x hx).hasFDerivAt
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hV.union.ge hx)
      by_cases hij : i = j
      · subst hij
        refine (hfx.add_const 1).congr_of_eventuallyEq ?_
        filter_upwards [(hV.isOpen i).mem_nhds hj] with y hy using ite_eq_left hy
      · refine hfx.congr_of_eventuallyEq ?_
        filter_upwards [(hV.isOpen j).mem_nhds hj] with y hy
        exact ite_eq_right (disjoint_right.1 (hV.disjoint i j hij) hy)
    obtain ⟨x, hx⟩ := hV.nonempty i
    have key := h g (fun x hx => ⟨(hg x hx).differentiableAt, (hg x hx).fderiv⟩)
      (fun x hx => ite_eq_right (hS x hx)) x (hsub i hx)
    have hgx : g x = f x + 1 := ite_eq_left hx
    linarith
  · intro h g hg hgS x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.union.ge hx)
    obtain ⟨y, hyS, hy⟩ := h i
    exact (hV.isOpen i).eqOn_of_fderiv_eq (hV.connected i)
      (fun z hz => (hg z (hsub i hz)).1.differentiableWithinAt)
      (fun z hz => (hf z (hsub i hz)).differentiableWithinAt)
      (fun z hz => (hg z (hsub i hz)).2) hy (hgS y hyS) hi

/-- The least number of points is the number of pieces. -/
theorem least_number [Fintype ι] (hV : Pieces U V) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    IsLeast {n | ∃ S : Finset E, (S : Set E) ⊆ U ∧ S.card = n ∧ Determines U f S}
      (Fintype.card ι) := by
  classical
  -- points in different pieces are different
  have hinj : ∀ c : ι → E, (∀ i, c i ∈ V i) → Function.Injective c := by
    intro c hc i j hij
    by_contra hne
    exact disjoint_left.1 (hV.disjoint i j hne) (hc i) (hij ▸ hc j)
  constructor
  · choose c hc using hV.nonempty
    refine ⟨Finset.univ.image c, ?_, ?_, (determines_iff hV hf _).2 fun i => ⟨c i, by simp, hc i⟩⟩
    · intro x hx
      obtain ⟨i, rfl⟩ : ∃ i, c i = x := by simpa using hx
      exact hV.union ▸ mem_iUnion.2 ⟨i, hc i⟩
    · rw [Finset.card_image_of_injective _ (hinj c hc), Finset.card_univ]
  · rintro n ⟨S, -, rfl, hS⟩
    choose c hcS hc using (determines_iff hV hf _).1 hS
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ (hinj c hc)]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨i, rfl⟩ : ∃ i, c i = x := by simpa using hx
    exact hcS i

end Pieces

/-- All real numbers except `1`, `2` and `3`. -/
def lineWithout : Set ℝ := {x | x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3}

/-- Its four pieces. -/
def linePiece : Fin 4 → Set ℝ := ![Iio 1, Ioo 1 2, Ioo 2 3, Ioi 3]

/-- The plane without the two circles of radius `1` and `2` around `0`. -/
def planeWithout : Set ℂ := {z | ‖z‖ ≠ 1 ∧ ‖z‖ ≠ 2}

/-- Its three pieces: the inner disc, the ring between the circles, and everything outside. -/
def planePiece : Fin 3 → Set ℂ := ![{z | ‖z‖ < 1}, {z | 1 < ‖z‖ ∧ ‖z‖ < 2}, {z | 2 < ‖z‖}]

theorem line_pieces : Pieces lineWithout linePiece where
  isOpen i := by fin_cases i <;> simp [linePiece, isOpen_Iio, isOpen_Ioo, isOpen_Ioi]
  nonempty i := by
    fin_cases i
    · exact ⟨0, by norm_num [linePiece]⟩
    · exact ⟨3 / 2, by norm_num [linePiece]⟩
    · exact ⟨5 / 2, by norm_num [linePiece]⟩
    · exact ⟨4, by norm_num [linePiece]⟩
  connected i := by
    fin_cases i
    · exact isPreconnected_Iio
    · exact isPreconnected_Ioo
    · exact isPreconnected_Ioo
    · exact isPreconnected_Ioi
  disjoint i j hij := by
    rw [disjoint_left]
    intro x hi hj
    fin_cases i <;> fin_cases j <;> simp [linePiece] at hij hi hj <;> linarith
  union := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> fin_cases i <;> norm_num [linePiece] at hi
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · exact ⟨0, h1⟩
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · exact ⟨1, h1, h2⟩
      rcases lt_or_gt_of_ne h3 with h3 | h3
      · exact ⟨2, h2, h3⟩
      · exact ⟨3, h3⟩

/-- The points whose distance from `0` lies in an interval of positive numbers are one piece. -/
theorem ring_connected {I : Set ℝ} (hI : I.OrdConnected) (hpos : ∀ r ∈ I, 0 < r) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ I} := by
  have e : {z : ℂ | ‖z‖ ∈ I} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (I ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      simpa [abs_of_pos (hpos r hr)] using hr
  rw [e]
  exact (hI.isPreconnected.prod isPreconnected_univ).image _
    (by fun_prop : Continuous _).continuousOn

theorem plane_pieces : Pieces planeWithout planePiece where
  isOpen i := by
    fin_cases i
    · exact isOpen_lt continuous_norm continuous_const
    · change IsOpen ({z : ℂ | 1 < ‖z‖} ∩ {z : ℂ | ‖z‖ < 2})
      exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    · exact isOpen_lt continuous_const continuous_norm
  nonempty i := by
    fin_cases i
    · refine ⟨0, ?_⟩
      change ‖(0 : ℂ)‖ < 1
      rw [norm_zero]
      exact one_pos
    · refine ⟨((3 / 2 : ℝ) : ℂ), ?_⟩
      change 1 < ‖((3 / 2 : ℝ) : ℂ)‖ ∧ ‖((3 / 2 : ℝ) : ℂ)‖ < 2
      rw [Complex.norm_real]
      norm_num
    · refine ⟨((3 : ℝ) : ℂ), ?_⟩
      change 2 < ‖((3 : ℝ) : ℂ)‖
      rw [Complex.norm_real]
      norm_num
  connected i := by
    fin_cases i
    · have e : {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp
      change IsPreconnected {z : ℂ | ‖z‖ < 1}
      rw [e]
      exact (convex_ball 0 1).isPreconnected
    · exact ring_connected ordConnected_Ioo fun r (hr : r ∈ Ioo (1 : ℝ) 2) => by linarith [hr.1]
    · exact ring_connected ordConnected_Ioi fun r (hr : r ∈ Ioi (2 : ℝ)) => by
        linarith [mem_Ioi.1 hr]
  disjoint i j hij := by
    rw [disjoint_left]
    intro x hi hj
    fin_cases i <;> fin_cases j <;> simp [planePiece] at hij hi hj <;> linarith
  union := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨?_, ?_⟩ <;> intro h <;> fin_cases i <;> simp [planePiece, h] at hi
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · exact ⟨0, h1⟩
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · exact ⟨1, h1, h2⟩
      · exact ⟨2, h2⟩

/-- `count-the-pieces`: for every function `f` that is differentiable on `U`, the least number of
points of `U` at which one must learn the value of `f`, besides its derivative, is `4` for the line
without three points and `3` for the plane without two circles. The four and the three pieces are
given, and the values at the points of a set `S` are enough exactly when `S` has a point in each
piece. -/
theorem count_the_pieces :
    (∀ f : ℝ → ℝ, (∀ x ∈ lineWithout, DifferentiableAt ℝ f x) →
      IsLeast {n | ∃ S : Finset ℝ, (S : Set ℝ) ⊆ lineWithout ∧ S.card = n ∧
        Determines lineWithout f S} 4 ∧
      ∀ S : Set ℝ, Determines lineWithout f S ↔ ∀ i, ∃ x ∈ S, x ∈ linePiece i) ∧
    (∀ f : ℂ → ℝ, (∀ z ∈ planeWithout, DifferentiableAt ℝ f z) →
      IsLeast {n | ∃ S : Finset ℂ, (S : Set ℂ) ⊆ planeWithout ∧ S.card = n ∧
        Determines planeWithout f S} 3 ∧
      ∀ S : Set ℂ, Determines planeWithout f S ↔ ∀ i, ∃ z ∈ S, z ∈ planePiece i) ∧
    Pieces lineWithout linePiece ∧ Pieces planeWithout planePiece :=
  ⟨fun _ hf => ⟨least_number line_pieces hf, determines_iff line_pieces hf⟩,
    fun _ hf => ⟨least_number plane_pieces hf, determines_iff plane_pieces hf⟩,
    line_pieces, plane_pieces⟩

/-- Two functions with the same slopes on an open interval differ there by a constant. -/
theorem same_slopes {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {f F g : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (g x) x) (hF : ∀ x ∈ I, HasDerivAt F (g x) x) :
    ∃ c, ∀ x ∈ I, f x = F x + c :=
  hI.exists_eq_add_of_fderiv_eq hc
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
    fun x hx => by rw [(hf x hx).hasFDerivAt.fderiv, (hF x hx).hasFDerivAt.fderiv]

/-- `1 / x` has the slope `-1 / x²`. -/
theorem inverse_slope {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
  simpa only [one_div] using hasDerivAt_inv hx

/-- The conditions of the drill `two-sides`. -/
def TwoSided (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, x ≠ 0 → HasDerivAt f (-(1 / x ^ 2)) x) ∧ f 1 = 5 ∧ f (-1) = 5

/-- `two-sides`: each such function has the values `6` and `4` at `1/2` and `-1/2`. It is `1/x + 4` for
`x > 0` and `1/x + 6` for `x < 0`. The function `1/x` has the given slope, and there is a function with
all the conditions. -/
theorem two_sides :
    (∀ f, TwoSided f → f (1 / 2) = 6 ∧ f (-(1 / 2)) = 4) ∧
    (∀ f, TwoSided f → (∀ x > 0, f x = 1 / x + 4) ∧ ∀ x < 0, f x = 1 / x + 6) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x) ∧
    ∃ f, TwoSided f := by
  have key : ∀ f, TwoSided f → (∀ x > 0, f x = 1 / x + 4) ∧ ∀ x < 0, f x = 1 / x + 6 := by
    rintro f ⟨hf, h1, h2⟩
    obtain ⟨c, hc⟩ := same_slopes isOpen_Ioi (isPreconnected_Ioi (a := (0 : ℝ)))
      (fun x hx => hf x (ne_of_gt hx)) fun x hx => inverse_slope (ne_of_gt hx)
    obtain ⟨d, hd⟩ := same_slopes isOpen_Iio (isPreconnected_Iio (a := (0 : ℝ)))
      (fun x hx => hf x (ne_of_lt hx)) fun x hx => inverse_slope (ne_of_lt hx)
    have hc1 := hc 1 (mem_Ioi.2 one_pos)
    have hd1 := hd (-1) (mem_Iio.2 (by norm_num))
    norm_num [h1] at hc1
    norm_num [h2] at hd1
    obtain rfl : c = 4 := by linarith
    obtain rfl : d = 6 := by linarith
    exact ⟨hc, hd⟩
  refine ⟨fun f hf => ?_, key, fun x hx => inverse_slope hx,
    fun x => if 0 < x then 1 / x + 4 else 1 / x + 6, fun x hx => ?_, by norm_num, by norm_num⟩
  · rw [(key f hf).1 _ (by norm_num), (key f hf).2 _ (by norm_num)]
    norm_num
  · rcases lt_or_gt_of_ne hx with h | h
    · refine ((inverse_slope hx).add_const 6).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy using ite_eq_right (not_lt.2 (le_of_lt hy))
    · refine ((inverse_slope hx).add_const 4).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds h] with y hy
      exact ite_eq_left (mem_Ioi.1 hy)

/-! ### What does not depend on the choice -/

/-- `f` is an antiderivative of the function `g` on the line. -/
def Anti (g f : ℝ → ℝ) : Prop := ∀ x, HasDerivAt f (g x) x

/-- The number `e f` is the same for all antiderivatives `f` of `g`, whichever continuous function `g`
is. -/
def SameForAll (e : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → ∀ f₁ f₂, Anti g f₁ → Anti g f₂ → e f₁ = e f₂

/-- `same-for-all`: the first and the third number are the same for all antiderivatives, the second and
the fourth are not. The antiderivatives of `g` are the functions `f + c`, if `f` is one of them, and
each continuous `g` has one. The constant cancels in the first number, it appears twice in the second
and `1 - 2 + 1 = 0` times in the third. The antiderivatives of `0` are the constant functions, and for
them the fourth number is `c²`. -/
theorem same_for_all :
    SameForAll (fun f => f 3 - f 1) ∧
    ¬ SameForAll (fun f => f 3 + f 1) ∧
    SameForAll (fun f => f 3 - 2 * f 2 + f 1) ∧
    ¬ SameForAll (fun f => f 1 * f 3) ∧
    (∀ g f₁, Anti g f₁ → ∀ f₂, Anti g f₂ ↔ ∃ c, f₂ = fun x => f₁ x + c) ∧
    (∀ g, Continuous g → ∃ f, Anti g f) ∧
    (∀ (f : ℝ → ℝ) (c : ℝ), (f 3 + c) - (f 1 + c) = f 3 - f 1 ∧
      (f 3 + c) + (f 1 + c) = f 3 + f 1 + 2 * c ∧
      (f 3 + c) - 2 * (f 2 + c) + (f 1 + c) = f 3 - 2 * f 2 + f 1 + (1 - 2 + 1) * c ∧
      ((1 : ℝ) - 2 + 1 = 0)) ∧
    ((∀ f, Anti (fun _ => 0) f ↔ ∃ c, f = fun _ => c) ∧
      ∀ c : ℝ, (fun _ : ℝ => c) 1 * (fun _ : ℝ => c) 3 = c ^ 2) := by
  have shift : ∀ g f₁, Anti g f₁ → ∀ f₂, Anti g f₂ ↔ ∃ c, f₂ = fun x => f₁ x + c := by
    intro g f₁ h₁ f₂
    constructor
    · intro h₂
      obtain ⟨c, hc⟩ := same_slopes isOpen_univ isPreconnected_univ
        (fun x _ => h₂ x) fun x _ => h₁ x
      exact ⟨c, funext fun x => hc x (mem_univ x)⟩
    · rintro ⟨c, rfl⟩ x
      exact (h₁ x).add_const c
  have hconst : ∀ c : ℝ, Anti (fun _ => 0) fun _ => c := fun c x => hasDerivAt_const x c
  refine ⟨?_, ?_, ?_, ?_, shift, ?_, ?_, fun f => ?_, fun c => by ring⟩
  · intro g _ f₁ f₂ h₁ h₂
    obtain ⟨c, rfl⟩ := (shift g f₁ h₁ f₂).1 h₂
    ring
  · intro h
    have := h _ continuous_const _ _ (hconst 0) (hconst 1)
    norm_num at this
  · intro g _ f₁ f₂ h₁ h₂
    obtain ⟨c, rfl⟩ := (shift g f₁ h₁ f₂).1 h₂
    ring
  · intro h
    have := h _ continuous_const _ _ (hconst 0) (hconst 1)
    norm_num at this
  · exact fun g hg => ⟨fun x => ∫ t in (0 : ℝ)..x, g t, fun x =>
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt⟩
  · exact fun f c => ⟨by ring, by ring, by ring, by ring⟩
  · rw [shift _ _ (hconst 0) f]
    simp only [zero_add]

/-- `f` has at each point `(x, y)` the derivative that takes the step `(h, k)` to
`a(x, y) h + b(x, y) k`. -/
def HasDerivative (a b : ℝ → ℝ → ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ x y, HasFDerivAt f (form (a x y) (b x y)) (pt x y)

/-- A sum `p(x) + q(y)` has the derivative `p'(x) h + q'(y) k`. -/
theorem sum_derivative {p q p' q' : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (p' x) x)
    (hq : ∀ y, HasDerivAt q (q' y) y) :
    HasDerivative (fun x _ => p' x) (fun _ y => q' y) fun z => p z.re + q z.im := by
  intro x y
  have h1 : HasFDerivAt (fun z : ℂ => p z.re) (p' x • Complex.reCLM) (pt x y) :=
    (hp x).comp_hasFDerivAt (pt x y) Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => q z.im) (q' y • Complex.imCLM) (pt x y) :=
    (hq y).comp_hasFDerivAt (pt x y) Complex.imCLM.hasFDerivAt
  exact h1.add h2

theorem half_square (x : ℝ) : HasDerivAt (fun x : ℝ => 1 / 2 * x ^ 2) x x := by
  have h := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
  convert h using 1
  norm_num
  ring

/-- Two functions on the plane with the same derivative differ by a constant. -/
theorem same_derivative {a b : ℝ → ℝ → ℝ} {f F : ℂ → ℝ} (hf : HasDerivative a b f)
    (hF : HasDerivative a b F) : ∃ c, ∀ z, f z = F z + c := by
  obtain ⟨c, hc⟩ := isOpen_univ.exists_eq_add_of_fderiv_eq (𝕜 := ℝ) isPreconnected_univ
    (f := f) (g := F)
    (fun z _ => (hf z.re z.im).differentiableAt.differentiableWithinAt)
    (fun z _ => (hF z.re z.im).differentiableAt.differentiableWithinAt)
    fun z _ => ((hf z.re z.im).fderiv.trans (hF z.re z.im).fderiv.symm :)
  exact ⟨c, fun z => hc (mem_univ z)⟩

/-- `find-it`: each function whose derivative at `(x, y)` takes `(h, k)` to `2xh + 3k` has the
difference `7`, and the value `6` at `(0, 0)` if it has the value `10` at `(1, 1)`. It is
`x² + 3y + c`. All these functions have this derivative, so the one with `c = 6` meets the
conditions. -/
theorem find_it :
    (∀ x h k : ℝ, form (2 * x) 3 (pt h k) = 2 * x * h + 3 * k) ∧
    (∀ f, HasDerivative (fun x _ => 2 * x) (fun _ _ => 3) f →
      f (pt 2 1) - f (pt 0 0) = 7 ∧ (f (pt 1 1) = 10 → f (pt 0 0) = 6) ∧
      ∃ c, ∀ x y, f (pt x y) = x ^ 2 + 3 * y + c) ∧
    (∀ c : ℝ, HasDerivative (fun x _ => 2 * x) (fun _ _ => 3)
      fun z => z.re ^ 2 + 3 * z.im + c) ∧
    (fun z : ℂ => z.re ^ 2 + 3 * z.im + 6) (pt 1 1) = 10 := by
  have hF : ∀ c : ℝ, HasDerivative (fun x _ => 2 * x) (fun _ _ => 3)
      fun z => z.re ^ 2 + 3 * z.im + c := by
    intro c x y
    exact (sum_derivative (p := fun x => x ^ 2) (q := fun y => 3 * y)
      (fun x => by simpa using hasDerivAt_pow 2 x)
      (fun y => by simpa using (hasDerivAt_id y).const_mul 3) x y).add_const c
  refine ⟨fun x h k => form_apply _ _ h k, fun f hf => ?_, hF, by norm_num [pt]⟩
  obtain ⟨c, hc⟩ := same_derivative hf (hF 0)
  have hc' : ∀ x y, f (pt x y) = x ^ 2 + 3 * y + c := fun x y => by
    rw [hc]; simp [pt]
  refine ⟨?_, fun h => ?_, c, hc'⟩
  · rw [hc', hc']; ring
  · rw [hc'] at h ⊢; linarith

/-- What is gained from `(0, 0)` to `(1, 1)`, first to the right and then up. -/
noncomputable def rightUp (a b : ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, a t 0) + ∫ t in (0 : ℝ)..1, b 1 t

/-- What is gained from `(0, 0)` to `(1, 1)`, first up and then to the right. -/
noncomputable def upRight (a b : ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, b 0 t) + ∫ t in (0 : ℝ)..1, a t 1

/-- If a function has the prescribed derivative, then on both ways one gains the difference of its
values at `(1, 1)` and `(0, 0)`. -/
theorem gains {a b : ℝ → ℝ → ℝ} (ha : ∀ y, Continuous fun x => a x y)
    (hb : ∀ x, Continuous fun y => b x y) {f : ℂ → ℝ} (hf : HasDerivative a b f) :
    rightUp a b = f (pt 1 1) - f (pt 0 0) ∧ upRight a b = f (pt 1 1) - f (pt 0 0) := by
  have right : ∀ y, ∫ t in (0 : ℝ)..1, a t y = f (pt 1 y) - f (pt 0 y) := by
    intro y
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (pt t y))
      (fun t _ => ?_) ((ha y).intervalIntegrable 0 1)
    have hl : HasDerivAt (fun t : ℝ => pt t y) (pt 1 0) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (pt 0 y)
      convert h using 1
      · funext s; apply Complex.ext <;> simp [pt]
      · apply Complex.ext <;> simp [pt]
    simpa [form_apply, Function.comp_def] using (hf t y).comp_hasDerivAt t hl
  have up : ∀ x, ∫ t in (0 : ℝ)..1, b x t = f (pt x 1) - f (pt x 0) := by
    intro x
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (pt x t))
      (fun t _ => ?_) ((hb x).intervalIntegrable 0 1)
    have hl : HasDerivAt (fun t : ℝ => pt x t) (pt 0 1) t := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).add_const (pt x 0)
      convert h using 1
      · funext s; apply Complex.ext <;> simp [pt]
      · apply Complex.ext <;> simp [pt]
    simpa [form_apply, Function.comp_def] using (hf x t).comp_hasDerivAt t hl
  rw [rightUp, upRight, right, right, up, up]
  constructor <;> ring

/-- `is-it-a-derivative`: `yh + xk` and `xh + yk` are the derivatives of functions on the plane, namely
of `xy` and of `x²/2 + y²/2`. For `yh` and `2yh + xk` there is no function. On the two ways from
`(0, 0)` to `(1, 1)` one gains `0` and `1` for `yh`, and `1` and `2` for `2yh + xk`, but for a
derivative both gains are the difference of the values of the function. -/
theorem is_it_a_derivative :
    (∃ f, HasDerivative (fun _ y => y) (fun x _ => x) f) ∧
    (¬ ∃ f, HasDerivative (fun _ y => y) (fun _ _ => 0) f) ∧
    (∃ f, HasDerivative (fun x _ => x) (fun _ y => y) f) ∧
    (¬ ∃ f, HasDerivative (fun _ y => 2 * y) (fun x _ => x) f) ∧
    HasDerivative (fun _ y => y) (fun x _ => x) (fun z => z.re * z.im) ∧
    HasDerivative (fun x _ => x) (fun _ y => y) (fun z => 1 / 2 * z.re ^ 2 + 1 / 2 * z.im ^ 2) ∧
    (rightUp (fun _ y => y) (fun _ _ => 0) = 0 ∧ upRight (fun _ y => y) (fun _ _ => 0) = 1) ∧
    (rightUp (fun _ y => 2 * y) (fun x _ => x) = 1 ∧
      upRight (fun _ y => 2 * y) (fun x _ => x) = 2) ∧
    (∀ a b : ℝ → ℝ → ℝ, (∀ y, Continuous fun x => a x y) → (∀ x, Continuous fun y => b x y) →
      ∀ f, HasDerivative a b f →
        rightUp a b = f (pt 1 1) - f (pt 0 0) ∧ upRight a b = f (pt 1 1) - f (pt 0 0)) := by
  have h1 : HasDerivative (fun _ y => y) (fun x _ => x) (fun z => z.re * z.im) := by
    intro x y
    have h := (Complex.reCLM.hasFDerivAt (x := pt x y)).mul Complex.imCLM.hasFDerivAt
    refine h.congr_fderiv ?_
    simp [form, pt, add_comm]
  have h3 : HasDerivative (fun x _ => x) (fun _ y => y)
      (fun z => 1 / 2 * z.re ^ 2 + 1 / 2 * z.im ^ 2) := sum_derivative half_square half_square
  have g2 : rightUp (fun _ y => y) (fun _ _ => 0) = 0 ∧
      upRight (fun _ y => y) (fun _ _ => 0) = 1 := by
    constructor <;> simp [rightUp, upRight]
  have g4 : rightUp (fun _ y => 2 * y) (fun x _ => x) = 1 ∧
      upRight (fun _ y => 2 * y) (fun x _ => x) = 2 := by
    constructor <;> simp [rightUp, upRight]
  refine ⟨⟨_, h1⟩, ?_, ⟨_, h3⟩, ?_, h1, h3, g2, g4, fun a b ha hb f hf => gains ha hb hf⟩
  · rintro ⟨f, hf⟩
    have h := gains (a := fun _ y => y) (b := fun _ _ => 0)
      (fun _ => continuous_const) (fun _ => continuous_const) hf
    linarith [g2.1, g2.2, h.1, h.2]
  · rintro ⟨f, hf⟩
    have h := gains (a := fun _ y => 2 * y) (b := fun x _ => x)
      (fun _ => continuous_const) (fun _ => continuous_const) hf
    linarith [g4.1, g4.2, h.1, h.2]

end Arche.Drills.Items.TwoAltimeters
