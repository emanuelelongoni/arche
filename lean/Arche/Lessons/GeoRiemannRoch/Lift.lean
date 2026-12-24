import Arche.Lessons.GeoRiemannRoch.Residues
import Arche.Lessons.GeoRiemannRoch.Dbar

/-! Functions that live in small discs of charts, carried to the surface, and the theorem on the
sum of the residues. Used in `geo.riemann-roch.principal-parts.proof`. -/

open MeasureTheory Set Topology Filter Complex Metric
open scoped ContDiff Manifold Real ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Lift
open Shared Integral Energy Potential Forms Dbar Residues

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The chart at `x`. -/
abbrev ph (x : X) : Chart X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
/-- The coordinate of `x` in it. -/
abbrev pt (x : X) : ℂ := chartAt ℂ x x

lemma pt_mem (x : X) : pt x ∈ (ph x).1.target := (ph x).1.map_source (mem_chart_source ℂ x)
@[simp] lemma pt_symm (x : X) : (ph x).1.symm (pt x) = x := (ph x).1.left_inv (mem_chart_source ℂ x)

open Classical in
/-- A function `u` of the coordinate of `φ`, read in the chart `e`, and `0` outside `φ`. -/
def lift (φ : Chart X) (u : ℂ → ℂ) (e : Chart X) (z : ℂ) : ℂ :=
  if e.1.symm z ∈ φ.1.source then u (tr e φ z) else 0

lemma lift_in {φ e : Chart X} {u : ℂ → ℂ} {z : ℂ} (h : e.1.symm z ∈ φ.1.source) :
    lift φ u e z = u (tr e φ z) := ite_eq_left h
lemma lift_out {φ e : Chart X} {u : ℂ → ℂ} {z : ℂ} (h : e.1.symm z ∉ φ.1.source) :
    lift φ u e z = 0 := ite_eq_right h

lemma lift_self {φ : Chart X} {u : ℂ → ℂ} {z : ℂ} (h : z ∈ φ.1.target) : lift φ u φ z = u z := by
  rw [lift_in (φ.1.map_target h), tr, φ.1.right_inv h]

/-- `u` is `0` outside a compact part of the image of `φ`. -/
def Lives (φ : Chart X) (u : ℂ → ℂ) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ φ.1.target ∧ ∀ w ∉ K, u w = 0

variable [IsManifold 𝓘(ℂ) 1 X]

lemma lift_change {φ e e' : Chart X} {u : ℂ → ℂ} {z : ℂ} (hz : z ∈ ov e e') :
    lift φ u e' (tr e e' z) = lift φ u e z := by
  have t := tr_symm hz
  by_cases h : e.1.symm z ∈ φ.1.source
  · rw [lift_in h, lift_in (by rw [t]; exact h)]
    change u (φ.1 (e'.1.symm (tr e e' z))) = u (φ.1 (e.1.symm z)); rw [t]
  · rw [lift_out h, lift_out (by rw [t]; exact h)]

lemma lift_near {φ e : Chart X} {u : ℂ → ℂ} {z : ℂ} (hz : z ∈ ov e φ) :
    lift φ u e =ᶠ[𝓝 z] u ∘ tr e φ := by
  filter_upwards [(ov_open e φ).mem_nhds hz] with y hy using lift_in (mem_ov.1 hy).2

variable [T2Space X]

lemma lift_zero {φ e : Chart X} {u : ℂ → ℂ} {K : Set ℂ} (cK : IsCompact K) (sK : K ⊆ φ.1.target)
    (hu : ∀ w ∉ K, u w = 0) {z : ℂ} (hz : z ∈ e.1.target) (h : e.1.symm z ∉ φ.1.symm '' K) :
    lift φ u e =ᶠ[𝓝 z] fun _ => 0 := by
  have cl : IsClosed (φ.1.symm '' K) :=
    (cK.image_of_continuousOn (φ.1.continuousOn_symm.mono sK)).isClosed
  filter_upwards [(e.1.continuousAt_symm hz).eventually (cl.isOpen_compl.mem_nhds h)] with y hy
  by_cases hs : e.1.symm y ∈ φ.1.source
  · rw [lift_in hs]
    exact hu _ fun k => hy ⟨_, k, φ.1.left_inv hs⟩
  · exact lift_out hs

lemma lift_away {φ e : Chart X} {u : ℂ → ℂ} (hu : Lives φ u) {z : ℂ} (hz : z ∈ e.1.target)
    (h : e.1.symm z ∉ φ.1.source) : lift φ u e =ᶠ[𝓝 z] fun _ => 0 := by
  obtain ⟨K, cK, sK, hK⟩ := hu
  refine lift_zero cK sK hK hz ?_
  rintro ⟨w, hw, e⟩
  exact h (e ▸ φ.1.map_target (sK hw))

lemma lift_dbar {φ e : Chart X} {u : ℂ → ℂ} (hu : Lives φ u) {z : ℂ} (hz : z ∈ e.1.target)
    (d : e.1.symm z ∈ φ.1.source → DifferentiableAt ℝ u (tr e φ z)) :
    DifferentiableAt ℝ (lift φ u e) z ∧
      dbar (lift φ u e) z = conj (deriv (tr e φ) z) * lift φ (dbar u) e z := by
  by_cases h : e.1.symm z ∈ φ.1.source
  · have hz' : z ∈ ov e φ := mem_ov.2 ⟨hz, h⟩
    have n := lift_near (u := u) hz'
    refine ⟨((d h).comp z ((tr_deriv hz').differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq n,
      ?_⟩
    rw [dbar_eq n, dbar_comp (d h) (tr_deriv hz'), lift_in h]
  · have n := lift_away hu hz h
    refine ⟨(differentiableAt_const (0:ℂ)).congr_of_eventuallyEq n, ?_⟩
    rw [dbar_eq n, lift_out h]; simp [dbar]

lemma lift_smooth {φ : Chart X} {u : ℂ → ℂ} (hu : Lives φ u) (su : ContDiff ℝ ∞ u) (e : Chart X)
    {k : ℂ → ℂ} (hk : ContDiffOn ℝ ∞ k (ov e φ)) :
    ContDiffOn ℝ ∞ (fun z => k z * lift φ u e z) e.1.target := fun z hz => by
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : e.1.symm z ∈ φ.1.source
  · have hz' : z ∈ ov e φ := mem_ov.2 ⟨hz, h⟩
    have near := (ov_open e φ).mem_nhds hz'
    exact (hk.contDiffAt near).mul ((su.contDiffAt.comp z
      ((tr_smooth e φ).contDiffAt near)).congr_of_eventuallyEq (lift_near hz'))
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [lift_away hu hz h] with y hy; rw [hy, mul_zero]

/-- Smooth functions in discs of finitely many charts. -/
structure Pieces (S : Finset X) where
  q : X → ℂ → ℂ
  smooth : ∀ x ∈ S, ContDiff ℝ ∞ (q x)
  lives : ∀ x ∈ S, Lives (ph x) (q x)

lemma dtr_c (e e' : Chart X) : ContDiffOn ℝ ∞ (fun z => deriv (tr e e') z) (ov e e') := fun z hz =>
  ((((tr_analytic e e') z hz).deriv.contDiffAt (n := ∞)).restrict_scalars ℝ).contDiffWithinAt

variable {S : Finset X}

/-- The form `∑ q_x dz̄_x` of type `(0,1)`. -/
def Pieces.one (P : Pieces S) : Form1 X where
  a _ _ := 0
  b e z := ∑ x ∈ S, conj (deriv (tr e (ph x)) z) * lift (ph x) (P.q x) e z
  sa _ := contDiffOn_const
  sb e := ContDiffOn.sum fun x hx => lift_smooth (P.lives x hx) (P.smooth x hx) e
    (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (dtr_c e (ph x)))
  ca _ _ _ _ := by simp
  cb e e' z hz := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lift_change hz]
    by_cases h : e.1.symm z ∈ (ph x).1.source
    · rw [tr_comp hz (mem_ov.2 ⟨(mem_ov.1 hz).1, h⟩), map_mul]; ring
    · rw [lift_out h]; simp

/-- The form `q_x dx ∧ dy` of degree two. -/
def Pieces.two (P : Pieces S) (x : X) (hx : x ∈ S) : Form2 X ℂ where
  den e z := ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) * lift (ph x) (P.q x) e z
  smooth e := lift_smooth (P.lives x hx) (P.smooth x hx) e
    (ofRealCLM.contDiff.comp_contDiffOn (dtr_smooth e (ph x)))
  change e e' z hz := by
    rw [lift_change hz, real_smul]
    by_cases h : e.1.symm z ∈ (ph x).1.source
    · rw [tr_comp hz (mem_ov.2 ⟨(mem_ov.1 hz).1, h⟩), norm_mul]; push_cast; ring
    · rw [lift_out h]; simp

variable [CompactSpace X] (c : Cutoff X)

lemma int_two (P : Pieces S) (x : X) (hx : x ∈ S) : c.integral (P.two x hx) = ∫ z, P.q x z := by
  borelize X
  have off : ∀ y ∉ (ph x).1.source, quot c (P.two x hx) y = 0 := fun y hy => by
    obtain ⟨e, z, hz, rfl⟩ := chart_of y
    refine cancel c hz ?_
    rw [← quot_spec c _ e hz, smul_zero]
    simp [Pieces.two, lift_out hy]
  rw [Integral.integral_eq, int_chart c (ph x) (quot_smooth c _).continuous.aestronglyMeasurable off]
  obtain ⟨K, -, sK, hK⟩ := P.lives x hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ph x).1.target)
    fun z hz => hK z fun h => hz (sK h)]
  refine setIntegral_congr_fun (ph x).1.open_target.measurableSet fun z hz => ?_
  change c.sden (ph x) z • quot c (P.two x hx) ((ph x).1.symm z) = _
  rw [← quot_spec c _ (ph x) hz]
  simp only [Pieces.two, lift_self hz, tr_self hz]; simp

/-- The integral of a sum of such forms. -/
lemma int_pieces (P : Pieces S) (k : ℂ) {ρ : Form2 X ℂ} (h : ∀ e : Chart X, ∀ z ∈ e.1.target,
    ρ.den e z = k * ∑ x ∈ S, ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) * lift (ph x) (P.q x) e z) :
    c.integral ρ = k * ∑ x ∈ S, ∫ z, P.q x z := by
  borelize X
  have e : ∑ x ∈ S, ∫ z, P.q x z = ∑ x : S, ∫ y, quot c (P.two x.1 x.2) y ∂(μ c) := by
    rw [← Finset.sum_attach S fun x => ∫ z, P.q x z]
    exact Finset.sum_congr rfl fun x _ => by rw [← int_two c P x.1 x.2, Integral.integral_eq]
  rw [Integral.integral_eq, e]
  rw [← integral_finsetSum (f := fun (x : S) => quot c (P.two x.1 x.2)) _
      fun x _ => integrable c (quot_smooth c _).continuous,
    ← integral_const_mul]
  congr 1; ext y
  obtain ⟨e, z, hz, rfl⟩ := chart_of y
  refine cancel c hz ?_
  rw [← quot_spec c _ e hz, h e z hz, real_smul, mul_left_comm]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_attach S
    fun x => ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) * lift (ph x) (P.q x) e z]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (quot_spec c (P.two x.1 x.2) e hz).trans real_smul

/-! ### Discs around the points of `S` -/

/-- Discs around the points of `S`. Each of them contains no other point of `S`, and the function
`a x` is holomorphic in the disc except at `x`. -/
structure Discs (S : Finset X) (a : X → ℂ → ℂ) where
  R : X → ℝ
  pos : ∀ x ∈ S, 0 < R x
  sub : ∀ x ∈ S, ball (pt x) (2 * R x) ⊆ (ph x).1.target
  holo : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * R x), z ≠ pt x → DifferentiableAt ℂ (a x) z
  only : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * R x), (ph x).1.symm z ∈ S → z = pt x

lemma exists_discs (S : Finset X) {a : X → ℂ → ℂ}
    (h : ∀ x ∈ S, ∀ᶠ z in 𝓝[≠] (pt x), DifferentiableAt ℂ (a x) z) : Nonempty (Discs S a) := by
  classical
  have : ∀ x : X, ∃ r : ℝ, x ∈ S → 0 < r ∧ ball (pt x) (2 * r) ⊆ (ph x).1.target ∧
      (∀ z ∈ ball (pt x) (2 * r), z ≠ pt x → DifferentiableAt ℂ (a x) z) ∧
      ∀ z ∈ ball (pt x) (2 * r), (ph x).1.symm z ∈ S → z = pt x := fun x => by
    by_cases hx : x ∈ S
    · have n1 := (ph x).1.open_target.mem_nhds (pt_mem x)
      have cl : IsClosed ((S.erase x : Finset X) : Set X) := (Finset.finite_toSet _).isClosed
      have n2 := ((ph x).1.continuousAt_symm (pt_mem x)).eventually
        (cl.isOpen_compl.mem_nhds (by simp))
      have n3 := eventually_nhdsWithin_iff.1 (h x hx)
      obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem n1 (inter_mem n2 n3))
      refine ⟨r / 2, fun _ => ⟨by positivity, ?_⟩⟩
      rw [show 2 * (r / 2) = r by ring]
      refine ⟨fun z hz => (hr hz).1, fun z hz hne => (hr hz).2.2 hne, fun z hz hS => ?_⟩
      have k : (ph x).1.symm z ∉ ((S.erase x : Finset X) : Set X) := (hr hz).2.1
      have k' : (ph x).1.symm z = x := by
        by_contra ne; exact k (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨ne, hS⟩))
      exact (ph x).1.symm.injOn (hr hz).1 (pt_mem x) (k'.trans (pt_symm x).symm)
    · exact ⟨0, fun h => absurd h hx⟩
  choose R hR using this
  exact ⟨⟨R, fun x hx => (hR x hx).1, fun x hx => (hR x hx).2.1, fun x hx => (hR x hx).2.2.1,
    fun x hx => (hR x hx).2.2.2⟩⟩

namespace Discs
variable {a : X → ℂ → ℂ} (D : Discs S a)

/-- The cutoff `χ_x`. -/
def χ (x : X) : ℂ → ℂ := cutC (pt x) (D.R x)

lemma cb_sub {x : X} (hx : x ∈ S) : closedBall (pt x) (D.R x) ⊆ ball (pt x) (2 * D.R x) :=
  closedBall_subset_ball (by linarith [D.pos x hx])

lemma lives {x : X} (hx : x ∈ S) {u : ℂ → ℂ} (h : ∀ w ∉ closedBall (pt x) (D.R x), u w = 0) :
    Lives (ph x) u :=
  ⟨_, isCompact_closedBall _ _, (D.cb_sub hx).trans (D.sub x hx), h⟩

lemma χ_out {x : X} (hx : x ∈ S) {w : ℂ} (h : w ∉ closedBall (pt x) (D.R x)) : D.χ x w = 0 := by
  simp [χ, cutC, cut_zero (D.pos x hx) (not_le.1 h).le]

/-- The functions `(χ_x)_z̄ b_x`. -/
def pieces {b : X → ℂ → ℂ} (hb : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * D.R x), z ≠ pt x →
    DifferentiableAt ℂ (b x) z) : Pieces S where
  q x z := dbar (D.χ x) z * b x z
  smooth x hx := piece_smooth (D.pos x hx) isOpen_ball (D.cb_sub hx) (hb x hx)
  lives x hx := D.lives hx fun w hw => by simp [χ, dbar_far (D.pos x hx) hw]

/-- **Step 1** of `geo.riemann-roch.principal-parts.proof`. -/
lemma int_piece {b : X → ℂ → ℂ} (hb : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * D.R x), z ≠ pt x →
    DifferentiableAt ℂ (b x) z) {x : X} (hx : x ∈ S) :
    ∫ z, (D.pieces hb).q x z = - π * res (b x) (pt x) :=
  step_one (D.pos x hx) isOpen_ball (D.cb_sub hx) (hb x hx)

/-- A function that lives in the disc of `x` is `0` near the other points of `S`. -/
lemma other {x y : X} (hx : x ∈ S) (hy : y ∈ S) (ne : y ≠ x) {u : ℂ → ℂ}
    (h : ∀ w ∉ closedBall (pt x) (D.R x), u w = 0) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target)
    (ez : e.1.symm z = y) : lift (ph x) u e =ᶠ[𝓝 z] fun _ => 0 := by
  refine lift_zero (isCompact_closedBall _ _) ((D.cb_sub hx).trans (D.sub x hx)) h hz ?_
  rintro ⟨w, hw, k⟩
  have := D.only x hx w (D.cb_sub hx hw) (by rw [k, ez]; exact hy)
  rw [this, pt_symm, ez] at k; exact ne k.symm

/-- `(χ_x)_z̄` is `0` near all points of `S`. -/
lemma flat {x y : X} (hx : x ∈ S) (hy : y ∈ S) {u : ℂ → ℂ} {e : Chart X} {z : ℂ}
    (hz : z ∈ e.1.target) (ez : e.1.symm z = y) :
    lift (ph x) (fun w => dbar (D.χ x) w * u w) e =ᶠ[𝓝 z] fun _ => 0 := by
  by_cases ne : y = x
  · subst ne
    have hz' : z ∈ ov e (ph y) := mem_ov.2 ⟨hz, by rw [ez]; exact mem_chart_source ℂ y⟩
    have t : tr e (ph y) z = pt y := by simp only [tr, ez]
    have n := (tr_deriv hz').continuousAt.eventually
      (by rw [t]; exact dbar_near (p := pt y) (D.pos y hx))
    filter_upwards [lift_near (u := fun w => dbar (D.χ y) w * u w) hz', n] with w h1 h2
    rw [h1]; simp only [Function.comp, χ, h2, zero_mul]
  · exact D.other hx hy ne (fun w hw => by simp [χ, dbar_far (D.pos x hx) hw]) hz ez

/-- The derivative of `χ_x b_x` in the chart of `x`. -/
lemma prod_dbar {b : X → ℂ → ℂ} (hb : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * D.R x), z ≠ pt x →
    DifferentiableAt ℂ (b x) z) {x : X} (hx : x ∈ S) {w : ℂ} (hw : w ≠ pt x) :
    DifferentiableAt ℝ (fun w => D.χ x w * b x w) w ∧
      dbar (fun w => D.χ x w * b x w) w = dbar (D.χ x) w * b x w := by
  have d := (cutC_smooth (p := pt x) (R := D.R x)).differentiable (by simp) w
  by_cases h : w ∈ ball (pt x) (2 * D.R x)
  · have hb' := hb x hx w h hw
    have hr := hb'.restrictScalars ℝ
    refine ⟨d.mul hr, ?_⟩
    have := dbar_mul d hr
    rw [(holo_iff hr).1 hb', mul_zero, add_zero] at this; exact this
  · have h' : w ∉ closedBall (pt x) (D.R x) := fun k => h (D.cb_sub hx k)
    have n : (fun w => D.χ x w * b x w) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h'] with y hy
      rw [D.χ_out hx hy, zero_mul]
    refine ⟨(differentiableAt_const (0:ℂ)).congr_of_eventuallyEq n, ?_⟩
    rw [dbar_eq n, χ, dbar_far (D.pos x hx) h']; simp [dbar]

/-- The same in any chart, outside `S`. -/
lemma lift_prod {b : X → ℂ → ℂ} (hb : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * D.R x), z ≠ pt x →
    DifferentiableAt ℂ (b x) z) {x : X} (hx : x ∈ S) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target)
    (hS : e.1.symm z ∉ S) :
    DifferentiableAt ℝ (lift (ph x) (fun w => D.χ x w * b x w) e) z ∧
      dbar (lift (ph x) (fun w => D.χ x w * b x w) e) z =
        conj (deriv (tr e (ph x)) z) * lift (ph x) (fun w => dbar (D.χ x) w * b x w) e z := by
  have ne : e.1.symm z ∈ (ph x).1.source → tr e (ph x) z ≠ pt x := fun h k => by
    have := congrArg (ph x).1.symm k
    rw [tr, (ph x).1.left_inv h, pt_symm] at this
    exact hS (this ▸ hx)
  obtain ⟨h1, h2⟩ := lift_dbar (D.lives hx fun w hw => by rw [D.χ_out hx hw, zero_mul]) hz
    fun h => (D.prod_dbar hb hx (ne h)).1
  refine ⟨h1, h2.trans ?_⟩
  by_cases h : e.1.symm z ∈ (ph x).1.source
  · rw [lift_in h, lift_in h, (D.prod_dbar hb hx (ne h)).2]
  · rw [lift_out h, lift_out h]

/-- The sum `∑ χ_x b_x` agrees with `b_y` near the point `y` of `S`. -/
lemma sum_near {b : X → ℂ → ℂ} {y : X} (hy : y ∈ S) {k : X → ℂ → ℂ} (hk : ∀ z ∈ (ph y).1.target,
    k y z = 1) : (fun z => ∑ x ∈ S, k x z * lift (ph x) (fun w => D.χ x w * b x w) (ph y) z)
      =ᶠ[𝓝 (pt y)] b y := by
  classical
  have h1 : ∀ x ∈ S.erase y, lift (ph x) (fun w => D.χ x w * b x w) (ph y) =ᶠ[𝓝 (pt y)]
      fun _ => 0 := fun x hx => by
    have hx := Finset.mem_erase.1 hx
    exact D.other hx.2 hy hx.1.symm (fun w hw => by rw [D.χ_out hx.2 hw, zero_mul]) (pt_mem y)
      (pt_symm y)
  filter_upwards [(Filter.eventually_all_finset _).2 h1, near_one (p := pt y) (D.pos y hy),
    (ph y).1.open_target.mem_nhds (pt_mem y)] with z h2 h3 hz
  rw [← Finset.add_sum_erase _ _ hy, Finset.sum_eq_zero fun x hx => by rw [h2 x hx, mul_zero],
    add_zero, hk z hz, lift_self hz]
  simp only [χ, h3, one_mul]
end Discs

end Arche.Lessons.GeoRiemannRoch.Lift
