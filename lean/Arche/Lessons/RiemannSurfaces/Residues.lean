import Arche.Lessons.RiemannSurfaces.ResiduesPlane
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.Order.Disjointed

/-!
The residues of a meromorphic one-form on a compact Riemann surface add up to zero. The constant
function `1` is a sum of functions `χ` that live in one chart. The integral of `χ_{\bar z} g dx dy`
does not depend on the chart, so it is defined on the surface and is linear in `χ`.
-/

open Set Filter Metric Function MeasureTheory
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Residues
open Shared Functions Forms ResiduesPlane
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {e e₁ : OpenPartialHomeomorph X ℂ} {w : Form X} {χ : X → ℂ} {p : X}

/-- The function is continuously differentiable, in the real sense, near `y`. -/
def C1At {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : X → E) (y : X) : Prop :=
  ∀ e ∈ Charts X, y ∈ e.source → ContDiffAt ℝ 1 (fun z => χ (e.symm z)) (e y)

/-- The function `χ_{\bar z} g`, where the form is `g dz` in the chart. -/
def dens (w : Form X) (χ : X → ℂ) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) : ℂ :=
  dbar (fun z => χ (e.symm z)) z * coef w e z

/-- The part of the chart that belongs to `A`. -/
def part (e : OpenPartialHomeomorph X ℂ) (A : Set X) : Set ℂ := e.target ∩ e.symm ⁻¹' A

/-- All parts of `A` in charts are measurable. -/
def Nice (A : Set X) : Prop := ∀ e ∈ Charts X, MeasurableSet (part e A)

lemma nice_open {A : Set X} (hA : IsOpen A) : Nice A := fun e _ =>
  (e.isOpen_inter_preimage_symm hA).measurableSet

lemma nice_inter {A B : Set X} (hA : Nice A) (hB : Nice B) : Nice (A ∩ B) := by
  intro e he
  have : part e (A ∩ B) = part e A ∩ part e B := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  rw [this]
  exact (hA e he).inter (hB e he)

lemma nice_sdiff {A B : Set X} (hA : Nice A) (hB : Nice B) : Nice (A \ B) := by
  intro e he
  have : part e (A \ B) = part e A \ part e B := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun k => h.2.2 k.2⟩, fun h => ⟨h.1.1, h.1.2, fun k => h.2 ⟨h.1.1, k⟩⟩⟩
  rw [this]
  exact (hA e he).diff (hB e he)

/-! ### Step 2 -/

lemma change_at (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) {z : ℂ} (hz : z ∈ e.target)
    (hq : e.symm z ∈ e₁.source) : AnalyticAt ℂ (fun z => e₁ (e.symm z)) z := by
  have := change_analytic he he₁ (e.map_target hz) hq
  rwa [e.right_inv hz] at this

/-- `χ_{\bar w} h = |τ'|² χ_{\bar z} g`. -/
lemma dens_change (w : Form X) (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hχ : ∀ y, C1At χ y)
    {z : ℂ} (hz : z ∈ e.target) (hq : e.symm z ∈ e₁.source) :
    dens w χ e z = (Complex.normSq (deriv (fun z => e₁ (e.symm z)) z) : ℂ) *
      dens w χ e₁ (e₁ (e.symm z)) := by
  have hτ := (change_at he he₁ hz hq).differentiableAt
  have hd := (hχ _ e₁ he₁ hq).differentiableAt (by simp)
  have ev : (fun z => χ (e.symm z)) =ᶠ[𝓝 z] fun z => χ (e₁.symm (e₁ (e.symm z))) := by
    filter_upwards [(e.symm.continuousAt hz).eventually_mem (e₁.open_source.mem_nhds hq)]
      with y hy
    rw [e₁.left_inv hy]
  rw [dens, dens, coef_change w he he₁ hz hq, dbar_congr ev,
    dbar_comp (h := fun z => χ (e₁.symm z)) (τ := fun z => e₁ (e.symm z)) hd hτ,
    Complex.normSq_eq_conj_mul_self]
  ring

lemma part_image {A : Set X} (hA : A ⊆ e.source ∩ e₁.source) :
    (fun z => e₁ (e.symm z)) '' part e A = part e₁ A := by
  ext v
  constructor
  · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
    have hs := (hA hzA).2
    exact ⟨e₁.map_source hs, by simpa only [mem_preimage, e₁.left_inv hs] using hzA⟩
  · rintro ⟨hv, hvA⟩
    have hs := (hA hvA).1
    refine ⟨e (e₁.symm v), ⟨e.map_source hs, ?_⟩, ?_⟩
    · simpa only [mem_preimage, e.left_inv hs] using hvA
    · simp only [e.left_inv hs, e₁.right_inv hv]

lemma det_mul (L : ℂ →L[ℂ] ℂ) : (L.restrictScalars ℝ).det = Complex.normSq (L 1) := by
  have h : ((L.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ (L 1) := by
    ext x
    have := L.map_smul x 1
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans (mul_comm _ _)
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_complex_apply]
  rfl

/-- Step 2. The integral over a part that lies in two charts has the same value in both. -/
theorem stepTwo (w : Form X) (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hχ : ∀ y, C1At χ y)
    {A : Set X} (hA : A ⊆ e.source ∩ e₁.source) (hn : Nice A) :
    (IntegrableOn (dens w χ e₁) (part e₁ A) ↔ IntegrableOn (dens w χ e) (part e A)) ∧
      ∫ z in part e₁ A, dens w χ e₁ z = ∫ z in part e A, dens w χ e z := by
  let τ := fun z => e₁ (e.symm z)
  have d : ∀ z ∈ part e A, HasFDerivWithinAt τ ((fderiv ℂ τ z).restrictScalars ℝ) (part e A) z :=
    fun z hz => ((change_at he he₁ hz.1 (hA hz.2).2).differentiableAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have inj : InjOn τ (part e A) := fun x hx y hy h =>
    e.symm.injOn hx.1 hy.1 (e₁.injOn (hA hx.2).2 (hA hy.2).2 h)
  have c : EqOn (fun z => |((fderiv ℂ τ z).restrictScalars ℝ).det| • dens w χ e₁ (τ z))
      (dens w χ e) (part e A) := fun z hz => by
    change _ • _ = _
    rw [dens_change w he he₁ hχ hz.1 (hA hz.2).2, det_mul, abs_of_nonneg (Complex.normSq_nonneg _),
      Complex.real_smul]
    rfl
  rw [← part_image hA]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hn e he) d inj]
    exact integrableOn_congr_fun c (hn e he)
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hn e he) d inj]
    exact setIntegral_congr_fun (hn e he) c

lemma dens_zero {z : ℂ} (hz : z ∈ e.target) (h : ∀ᶠ y in 𝓝 (e.symm z), χ y = 0) :
    dens w χ e z = 0 := by
  rw [dens, dbar_zero (p := 0) ((e.symm.continuousAt hz).eventually h), zero_mul]

/-- The integral for a function that lives in the chart `e` is the sum of the integrals over
disjoint pieces that lie in charts. -/
lemma pieces (w : Form X) {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph X ℂ}
    (hc : ∀ i, c i ∈ Charts X) {A : ι → Set X} (hA : ∀ i, A i ⊆ (c i).source)
    (nA : ∀ i, Nice (A i)) (dA : Pairwise (Disjoint on A)) (uA : ⋃ i, A i = univ)
    (he : e ∈ Charts X) (hχ : ∀ y, C1At χ y) (h0 : ∀ y, y ∉ e.source → ∀ᶠ x in 𝓝 y, χ x = 0)
    (hi : IntegrableOn (dens w χ e) e.target) :
    (∀ i, IntegrableOn (dens w χ (c i)) (part (c i) (A i))) ∧
      ∫ z in e.target, dens w χ e z = ∑ i, ∫ z in part (c i) (A i), dens w χ (c i) z := by
  let B := fun i => A i ∩ e.source
  have nB (i) : Nice (B i) := nice_inter (nA i) (nice_open e.open_source)
  have hB (i) : B i ⊆ e.source ∩ (c i).source := fun y hy => ⟨hy.2, hA i hy.1⟩
  have u : e.target = ⋃ i, part e (B i) := by
    ext z
    simp only [part, B, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (uA ▸ mem_univ (e.symm z))
      exact ⟨i, hz, hi, e.map_target hz⟩
    · rintro ⟨i, hz, -⟩; exact hz
  have dB : Pairwise (Disjoint on fun i => part e (B i)) := fun i j hij => by
    refine Set.disjoint_left.mpr fun z h1 h2 => ?_
    exact Set.disjoint_left.mp (dA hij) h1.2.1 h2.2.1
  have iB (i) : IntegrableOn (dens w χ e) (part e (B i)) := hi.mono_set inter_subset_left
  have sub (i) : part (c i) (B i) ⊆ part (c i) (A i) := fun z hz => ⟨hz.1, hz.2.1⟩
  have z0 (i) : ∀ z ∈ part (c i) (A i) \ part (c i) (B i), dens w χ (c i) z = 0 := by
    rintro z ⟨h1, h2⟩
    exact dens_zero h1.1 (h0 _ fun h => h2 ⟨h1.1, h1.2, h⟩)
  have k (i) := stepTwo w he (hc i) hχ (hB i) (nB i)
  refine ⟨fun i => ((k i).1.mpr (iB i)).of_forall_sdiff_eq_zero (nA i _ (hc i)) (z0 i), ?_⟩
  conv_lhs => rw [u]
  rw [integral_iUnion_fintype (fun i => nB i e he) dB iB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (k i).2, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (nA i _ (hc i)) (sub i) (z0 i)]

/-! ### Step 3 -/

/-- The form is holomorphic at the point. -/
def Reg (w : Form X) (p : X) : Prop := AnalyticAt ℂ (coef w (chartAt ℂ p)) (chartAt ℂ p p)

lemma coef_analytic (w : Form X) (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hp : p ∈ e.source)
    (hq : p ∈ e₁.source) (h : AnalyticAt ℂ (coef w e₁) (e₁ p)) : AnalyticAt ℂ (coef w e) (e p) := by
  have τ := change_analytic he he₁ hp hq
  refine AnalyticAt.congr ?_ ((coef_change_ev w he he₁ hp hq).mono fun z hz => hz.symm)
  refine AnalyticAt.mul (f := fun z => coef w e₁ (e₁ (e.symm z))) ?_ τ.deriv
  exact AnalyticAt.comp (g := coef w e₁) (f := fun z => e₁ (e.symm z))
    (by rw [e.left_inv hp]; exact h) τ

lemma finite_bad [CompactSpace X] (hw : MeroForm w) : {p | ¬ Reg w p}.Finite := by
  refine finite_of_near fun p => ?_
  have hX (x : X) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hp := mem_chart_source ℂ p
  have h1 := (hw p).eventually_analyticAt
  have h2 : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), Reg w ((chartAt ℂ p).symm z) := by
    filter_upwards [h1, nhdsWithin_le_nhds
      ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hp))] with z hz ht
    refine coef_analytic w (hX _) (hX p) (mem_chart_source ℂ _) ((chartAt ℂ p).map_target ht) ?_
    rwa [(chartAt ℂ p).right_inv ht]
  filter_upwards [of_near_chart_ne hp h2] with x hx
  exact not_not.mpr hx

lemma cut_nonneg (R t : ℝ) : 0 ≤ cut R t := Real.smoothTransition.nonneg _

lemma cut_pos {R t : ℝ} (hR : 0 < R) (ht : t < R ^ 2) : 0 < cut R t := by
  refine Real.smoothTransition.pos_of_pos ?_
  have : t / R ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact ht
  rw [mul_div_assoc]; linarith

open Classical in
/-- The function `β` that lives in the disc with the radius `R` around `x` in the chart at `x`. -/
def bump (x : X) (R : ℝ) (y : X) : ℝ :=
  if y ∈ (chartAt ℂ x).source then cut R (‖chartAt ℂ x y - chartAt ℂ x x‖ ^ 2) else 0

variable {x : X} {R : ℝ}

/-- The closed disc. -/
def disc (x : X) (R : ℝ) : Set X := (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) R

lemma disc_closed [T2Space X] (hR : closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target) :
    IsClosed (disc x R) :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ x).symm.continuousOn.mono hR)).isClosed

lemma bump_off (h0 : 0 < R) {y : X} (hy : y ∉ disc x R) : bump x R y = 0 := by
  unfold bump
  split_ifs with hs
  · refine cut_zero h0 (pow_le_pow_left₀ h0.le ?_ 2)
    by_contra h
    exact hy ⟨chartAt ℂ x y, mem_closedBall_iff_norm.mpr (not_le.mp h).le, (chartAt ℂ x).left_inv hs⟩
  · rfl

lemma bump_nonneg (y : X) : 0 ≤ bump x R y := by
  unfold bump; split_ifs
  · exact cut_nonneg _ _
  · exact le_rfl

lemma bump_c1 [T2Space X] (h0 : 0 < R)
    (hR : closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target) (y : X) : C1At (bump x R) y := by
  intro e he hy
  by_cases hs : y ∈ (chartAt ℂ x).source
  · have a := change_analytic he (IsManifold.chart_mem_maximalAtlas x) hy hs
    have b : ContDiffAt ℝ 1 (fun z => cut R (‖chartAt ℂ x (e.symm z) - chartAt ℂ x x‖ ^ 2)) (e y) :=
      cut_diff.contDiffAt.comp (e y)
        (((a.contDiffAt.restrict_scalars ℝ).sub contDiffAt_const).norm_sq ℝ)
    refine b.congr_of_eventuallyEq ?_
    filter_upwards [near_chart hy ((chartAt ℂ x).open_source.mem_nhds hs)] with z hz
    exact ite_eq_left hz
  · have : y ∈ (disc x R)ᶜ := by
      rintro ⟨z, hz, rfl⟩
      exact hs ((chartAt ℂ x).map_target (hR hz))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [near_chart hy ((disc_closed hR).isOpen_compl.mem_nhds this)] with z hz
    exact bump_off h0 hz

/-- Step 3. The residues add up to zero. -/
theorem stepThree [T2Space X] [CompactSpace X] (hw : MeroForm w) :
    ∑ᶠ p, residue w p = 0 := by
  classical
  have hX (x : X) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hs (x : X) := mem_chart_source ℂ x
  -- the discs
  have ex (x : X) : ∃ R > 0, closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target ∧
      ∀ z ∈ closedBall (chartAt ℂ x x) R, z ≠ chartAt ℂ x x →
        AnalyticAt ℂ (coef w (chartAt ℂ x)) z := by
    have h1 := eventually_nhdsWithin_iff.mp (hw x).eventually_analyticAt
    have h2 := (chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (hs x))
    obtain ⟨R, h0, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (h1.and h2)
    exact ⟨R, h0, fun z hz => (h hz).2, fun z hz => (h hz).1⟩
  choose R h0 hR ha using ex
  let β := fun x => bump x (R x)
  have βc (x y : X) : C1At (β x) y := bump_c1 (h0 x) (hR x) y
  -- a point where the form is not holomorphic lies only in its own disc
  have own {x p : X} (hp : ¬ Reg w p) (hx : p ∈ disc x (R x)) : x = p := by
    obtain ⟨z, hz, rfl⟩ := hx
    by_contra hn
    have ht := hR x hz
    have hn : z ≠ chartAt ℂ x x := fun h => hn (by rw [h, (chartAt ℂ x).left_inv (hs x)])
    refine hp (coef_analytic w (hX _) (hX x) (hs _) ((chartAt ℂ x).map_target ht) ?_)
    rw [(chartAt ℂ x).right_inv ht]
    exact ha x z hz hn
  have β0 {x y : X} (h : y ∉ disc x (R x)) : ∀ᶠ y' in 𝓝 y, β x y' = 0 := by
    filter_upwards [(disc_closed (hR x)).isOpen_compl.mem_nhds h] with y' hy
    exact bump_off (h0 x) hy
  -- finitely many of them cover the surface
  have pos (x : X) : ∀ᶠ y in 𝓝 x, 0 < β x y := by
    have c : ContinuousAt (fun y => ‖chartAt ℂ x y - chartAt ℂ x x‖ ^ 2) x :=
      ((((chartAt ℂ x).continuousAt (hs x)).sub continuousAt_const).norm).pow 2
    have h1 : ‖chartAt ℂ x x - chartAt ℂ x x‖ ^ 2 < R x ^ 2 := by
      rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact pow_pos (h0 x) 2
    filter_upwards [c.eventually_lt continuousAt_const h1,
      (chartAt ℂ x).open_source.mem_nhds (hs x)] with y h2 h3
    simp only [β, bump, h3, ite_true]
    exact cut_pos (h0 x) h2
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | 0 < β x y})
    fun x _ => pos x
  let B := fun y => ∑ x ∈ t, β x y
  have Bpos (y : X) : 0 < B y := by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact Finset.sum_pos' (fun x _ => bump_nonneg y) ⟨x, hx, hy⟩
  let χ := fun (x y : X) => ((β x y / B y : ℝ) : ℂ)
  have χc (x y : X) : C1At (χ x) y := fun e he hy => by
    have h1 : ContDiffAt ℝ 1 (fun z => β x (e.symm z) / B (e.symm z)) (e y) :=
      (βc x y e he hy).div (ContDiffAt.sum fun x _ => βc x y e he hy) (Bpos _).ne'
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (e y) h1
  have χ1 (y : X) : ∑ x ∈ t, χ x y = 1 := by
    simp only [χ]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self (Bpos y).ne', Complex.ofReal_one]
  have χ0 {x y : X} (h : y ∉ disc x (R x)) : ∀ᶠ y' in 𝓝 y, χ x y' = 0 := by
    filter_upwards [β0 h] with y' hy
    simp [χ, hy]
  have χ0' {x y : X} (h : y ∉ (chartAt ℂ x).source) : ∀ᶠ y' in 𝓝 y, χ x y' = 0 := by
    refine χ0 ?_
    rintro ⟨z, hz, rfl⟩
    exact h ((chartAt ℂ x).map_target (hR x hz))
  have bad_mem {p : X} (hp : ¬ Reg w p) : p ∈ t := by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    have : x = p := own hp (by
      by_contra h
      exact (lt_irrefl _ ((bump_off (h0 x) h) ▸ (show 0 < bump x (R x) p from hy))))
    exact this ▸ hx
  have χp {p : X} (hp : ¬ Reg w p) : ∀ᶠ y in 𝓝 p, χ p y = 1 := by
    have : ∀ᶠ y in 𝓝 p, ∀ x ∈ t, x ≠ p → β x y = 0 := by
      rw [Filter.eventually_all_finset]
      intro x _
      by_cases h : x = p
      · exact .of_forall fun y hn => absurd h hn
      · filter_upwards [β0 (x := x) (y := p) fun hh => h (own hp hh)] with y hy _
        exact hy
    filter_upwards [this, pos p] with y h1 h2
    have : B y = β p y := Finset.sum_eq_single p h1 fun h => absurd (bad_mem hp) h
    simp only [χ, this, div_self h2.ne', Complex.ofReal_one]
  -- the first step for each of the functions
  have one (x : X) : IntegrableOn (dens w (χ x) (chartAt ℂ x)) (chartAt ℂ x).target ∧
      ∫ z in (chartAt ℂ x).target, dens w (χ x) (chartAt ℂ x) z =
        -Real.pi * if Reg w x then 0 else residue w x := by
    set e := chartAt ℂ x with he
    let φ := fun z => if z ∈ e.target then χ x (e.symm z) else 0
    have φt {z : ℂ} (hz : z ∈ e.target) : φ =ᶠ[𝓝 z] fun z => χ x (e.symm z) := by
      filter_upwards [e.open_target.mem_nhds hz] with y hy
      simp only [φ, hy, ite_true]
    have φ0 {z : ℂ} (hz : z ∉ closedBall (e x) (R x)) : φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      simp only [φ]
      split_ifs with h
      · refine (χ0 (x := x) (y := e.symm y) ?_).self_of_nhds
        rintro ⟨v, hv, hh⟩
        exact hy (e.symm.injOn (hR x hv) h hh ▸ hv)
      · rfl
    have φs : tsupport φ ⊆ closedBall (e x) (R x) := fun z hz => by
      by_contra h
      exact notMem_tsupport_iff_eventuallyEq.mpr (φ0 h) hz
    have φc : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hz : z ∈ e.target
      · refine ContDiffAt.congr_of_eventuallyEq ?_ (φt hz)
        have := χc x (e.symm z) e (hX x) (e.map_target hz)
        rwa [e.right_inv hz] at this
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (φ0 fun h => hz (hR x h))
    have φk : HasCompactSupport φ :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure φs
    have dt : EqOn (fun z => dbar φ z * coef w e z) (dens w (χ x) e) e.target := fun z hz => by
      simp only [dens, dbar_congr (φt hz)]
    have d0 : ∀ z, z ∉ e.target → dbar φ z * coef w e z = 0 := fun z hz => by
      rw [dbar_zero (p := 0) (φ0 fun h => hz (hR x h)), zero_mul]
    have key : Integrable (fun z => dbar φ z * coef w e z) ∧
        ∫ z, dbar φ z * coef w e z = -Real.pi * if Reg w x then 0 else residue w x := by
      by_cases hx : Reg w x
      · have := no_poles φc φk (g := coef w e) fun z hz => by
          by_cases h : z = e x
          · exact h ▸ hx
          · exact ha x z (φs hz) h
        simpa only [hx, ite_true, mul_zero] using this
      · have hφ : φ =ᶠ[𝓝 (e x)] fun _ => 1 :=
          (φt (e.map_source (hs x))).trans (near_chart (hs x) (χp hx))
        have := stepOne φc φk {e x} (g := coef w e)
          (fun z hz h => ha x z (φs hz) (by simpa using h))
          (by simpa using hw x) (by simpa [hφ.self_of_nhds] using hφ)
        simp only [Finset.sum_singleton, hφ.self_of_nhds, one_mul] at this
        rw [ite_eq_right hx]
        exact this
    refine ⟨(integrableOn_congr_fun dt e.open_target.measurableSet).mp key.1.integrableOn, ?_⟩
    rw [← setIntegral_congr_fun e.open_target.measurableSet dt,
      setIntegral_eq_integral_of_forall_compl_eq_zero d0, key.2]
  -- disjoint pieces that lie in charts
  let c : Fin t.card → OpenPartialHomeomorph X ℂ := fun i => chartAt ℂ (t.equivFin.symm i : X)
  let A := disjointed fun i => (c i).source
  have hA (i) : A i ⊆ (c i).source := disjointed_subset _ i
  have nA (i) : Nice (A i) :=
    disjointedRec (p := Nice) (fun _ j h => nice_sdiff h (nice_open (c j).open_source))
      (nice_open (c i).open_source)
  have uA : ⋃ i, A i = univ := by
    rw [iUnion_disjointed, eq_univ_iff_forall]
    intro y
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    refine mem_iUnion.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simp only [c, Equiv.symm_apply_apply]
    by_contra h
    have hy : 0 < bump x (R x) y := hy
    simp [bump, h] at hy
  have P (x : X) := pieces w (fun i => hX _) hA nA (disjoint_disjointed _) uA (hX x) (χc x)
    (fun y => χ0') (one x).1
  -- the integral of the constant function
  have total : ∑ x ∈ t, ∫ z in (chartAt ℂ x).target, dens w (χ x) (chartAt ℂ x) z = 0 := by
    simp only [(P _).2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← integral_finsetSum _ fun x _ => (P x).1 i,
      ← integral_zero ℂ ℂ (μ := volume.restrict (part (c i) (A i)))]
    refine setIntegral_congr_fun (nA i _ (hX _)) fun z hz => ?_
    have hd (x : X) : DifferentiableAt ℝ (fun z => χ x ((c i).symm z)) z := by
      have := χc x ((c i).symm z) (c i) (hX _) ((c i).map_target hz.1)
      rw [(c i).right_inv hz.1] at this
      exact this.differentiableAt (by simp)
    simp only [dens]
    rw [← Finset.sum_mul, ← dbar_sum t fun x _ => hd x]
    simp only [χ1]
    rw [dbar_zero (p := 1) (.refl _ _), zero_mul]
  have reg {p : X} (hp : Reg w p) : residue w p = 0 :=
    resAt_regular (hw p) (AnalyticAt.meromorphicOrderAt_nonneg hp)
  rw [finsum_eq_sum_of_support_subset (s := t) _ fun p hp => bad_mem fun h => hp (reg h)]
  simp only [(one _).2, ← Finset.mul_sum] at total
  have h1 := (mul_eq_zero.mp total).resolve_left (by simp [Real.pi_ne_zero])
  rw [← h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · exact reg h
  · rfl

/-! ### Step 4 -/

/-- A function is holomorphic where it is analytic in a chart. -/
lemma holo_of_chart {h : X → ℂ} (he : e ∈ Charts X) {z : ℂ} (hz : z ∈ e.target)
    (ha : AnalyticAt ℂ (fun z => h (e.symm z)) z) : HoloAt h (e.symm z) := by
  have h1 : HoloAt e (e.symm z) := contMDiffAt_of_mem_maximalAtlas he (e.map_target hz)
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z => h (e.symm z)) (e (e.symm z)) := by
    rw [e.right_inv hz]; exact ha.contDiffAt.contMDiffAt
  refine (ContMDiffAt.comp (e.symm z) h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (e.map_target hz)] with y hy
  simp only [comp_apply, e.left_inv hy]

/-- The form `dh`, in the chart at `p`, near `p`. -/
lemma coef_diff_ev {h : X → ℂ} (hh : MeroAt h p) :
    coef (diff h) (chartAt ℂ p) =ᶠ[𝓝[≠] (chartAt ℂ p p)]
      deriv fun z => h ((chartAt ℂ p).symm z) := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  filter_upwards [MeromorphicAt.eventually_analyticAt hh, nhdsWithin_le_nhds
    ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))] with z h1 h2
  exact coef_diff hX h2 (holo_of_chart hX h2 h1)

lemma mero_diff {h : X → ℂ} (hh : Mero h) : MeroForm (diff h) := fun p =>
  (MeromorphicAt.deriv (hh p)).congr (coef_diff_ev (hh p)).symm

/-- The form `dh / h`. -/
def logForm (h : X → ℂ) : Form X := mulForm h⁻¹ (diff h)

lemma mero_log {h : X → ℂ} (hh : Mero h) : MeroForm (logForm h) :=
  mero_mul (fun p => (hh p).inv) (mero_diff hh)

/-- The residue of `dh / h` is the order of `h`. -/
lemma residue_log {h : X → ℂ} (hh : MeroAt h p) {n : ℤ} (hn : ord h p = n) :
    residue (logForm h) p = n := by
  have hr := resAt_logDeriv hh hn
  have hm : MeromorphicAt (fun z => (h ((chartAt ℂ p).symm z))⁻¹ *
      deriv (fun z => h ((chartAt ℂ p).symm z)) z) (chartAt ℂ p p) :=
    MeromorphicAt.mul (MeromorphicAt.inv hh) (MeromorphicAt.deriv hh)
  rw [← hr]
  refine resAt_eq ((resAt_spec hm).congr ?_)
  filter_upwards [coef_diff_ev hh] with z hz
  rw [logForm, coef_mul, hz]; rfl

/-- The orders of a meromorphic function that is not `0` have the sum `0`. -/
theorem sum_ord [T2Space X] [ConnectedSpace X] [CompactSpace X] {h : X → ℂ} (hh : Mero h)
    {q : X} (hq : ord h q ≠ ⊤) :
    {p | ord h p ≠ 0}.Finite ∧ ∑ᶠ p, (ord h p).untop₀ = 0 := by
  have ht := ord_top hh hq
  refine ⟨finite_of_near fun p => ?_, ?_⟩
  · filter_upwards [ord_near (hh p) (ht p)] with x hx
    exact not_not.mpr hx
  · have h1 := stepThree (mero_log hh)
    have h2 (p : X) : residue (logForm h) p = Int.castAddHom ℂ (ord h p).untop₀ :=
      residue_log (hh p) (WithTop.coe_untop₀_of_ne_top (ht p)).symm
    simp only [h2] at h1
    have hf : (support fun p => (ord h p).untop₀).Finite := by
      refine Set.Finite.subset (s := {p | ord h p ≠ 0}) (finite_of_near fun p => ?_) fun p hp h => ?_
      · filter_upwards [ord_near (hh p) (ht p)] with x hx
        exact not_not.mpr hx
      · exact hp (by simp [h])
    rw [← AddMonoidHom.map_finsum _ hf, Int.coe_castAddHom] at h1
    exact_mod_cast h1

/-- Atom `geo.riemann-surfaces.residues.proof`. On a compact Riemann surface the residues of a
meromorphic one-form add up to `0`; a meromorphic function that is not `0` has as many zeros as
poles, counted with orders; no form has exactly one pole of order one and no other pole.
The first clause says that the residue does not depend on the chart. -/
theorem residues [T2Space X] [ConnectedSpace X] [CompactSpace X] :
    (∀ w : Form X, MeroForm w → ∀ e ∈ Charts X, ∀ p ∈ e.source,
      resAt (coef w e) (e p) = residue w p) ∧
    (∀ w : Form X, MeroForm w → {p | residue w p ≠ 0}.Finite ∧ ∑ᶠ p, residue w p = 0) ∧
    (∀ h : X → ℂ, Mero h → (∃ q, ord h q ≠ ⊤) → {p | ord h p ≠ 0}.Finite ∧
      ∑ᶠ p, (ord h p).untop₀.toNat = ∑ᶠ p, (-(ord h p).untop₀).toNat) ∧
    ∀ w : Form X, MeroForm w → ¬ ∃ p, ford w p = (-1 : ℤ) ∧ ∀ q ≠ p, 0 ≤ ford w q := by
  refine ⟨fun w hw e he p hp => residue_eq hw he hp, fun w hw => ⟨?_, stepThree hw⟩, ?_, ?_⟩
  · refine (finite_bad hw).subset fun p hp hr => hp ?_
    exact resAt_regular (hw p) (AnalyticAt.meromorphicOrderAt_nonneg hr)
  · rintro h hh ⟨q, hq⟩
    obtain ⟨hf, h0⟩ := sum_ord hh hq
    refine ⟨hf, ?_⟩
    have f1 : (support fun p => ((ord h p).untop₀.toNat : ℤ)).Finite :=
      hf.subset fun p hp h => hp (by simp [h])
    have f2 : (support fun p => ((-(ord h p).untop₀).toNat : ℤ)).Finite :=
      hf.subset fun p hp h => hp (by simp [h])
    have f1' : (support fun p => (ord h p).untop₀.toNat).Finite :=
      hf.subset fun p hp h => hp (by simp [h])
    have f2' : (support fun p => (-(ord h p).untop₀).toNat).Finite :=
      hf.subset fun p hp h => hp (by simp [h])
    have e (p : X) : (ord h p).untop₀ =
        ((ord h p).untop₀.toNat : ℤ) - ((-(ord h p).untop₀).toNat : ℤ) := by omega
    rw [finsum_congr e, finsum_sub_distrib f1 f2, sub_eq_zero] at h0
    have k1 := (Nat.castAddMonoidHom ℤ).map_finsum f1'
    have k2 := (Nat.castAddMonoidHom ℤ).map_finsum f2'
    simp only [Nat.coe_castAddMonoidHom] at k1 k2
    rw [← k1, ← k2] at h0
    exact_mod_cast h0
  · rintro w hw ⟨p, hp, hq⟩
    have h := stepThree hw
    rw [finsum_eq_single _ p fun q hn =>
      show residue w q = 0 from resAt_regular (hw q) (hq q hn)] at h
    exact resAt_simple (hw p) hp h

end Arche.Lessons.RiemannSurfaces.Residues
