import Arche.Lessons.RiemannSurfaces.Functions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
Meromorphic one-forms on a Riemann surface, their orders and residues. A form gives at each point a
complex linear function on the tangent space. In a chart `z` it is `g dz`, where `g` is the value of
the form on the tangent vector `1`; then the rule for the change of coordinates is the chain rule.
The form is meromorphic if these functions `g` are; the values at the isolated poles do not matter.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Forms
open Shared Functions
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- One-forms, without any regularity. -/
def Form (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  ∀ x : X, TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ

/-- The function `g` such that the form is `g dz` in the chart `e` with the coordinate `z`. -/
def coef (w : Form X) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) : ℂ :=
  w (e.symm z) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z (1 : ℂ))

/-- The form is meromorphic. -/
def MeroForm (w : Form X) : Prop := ∀ p, MeromorphicAt (coef w (chartAt ℂ p)) (chartAt ℂ p p)

/-- The order of the form at a point. -/
def ford (w : Form X) (p : X) : WithTop ℤ := meromorphicOrderAt (coef w (chartAt ℂ p)) (chartAt ℂ p p)

/-- The form `f^* w`. -/
def pull (f : X → Y) (w : Form Y) : Form X := fun x => (w (f x)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x)

/-- The form `dh`. -/
def diff (h : X → ℂ) : Form X := fun x => mfderiv 𝓘(ℂ) 𝓘(ℂ) h x

/-- The form `h w`. -/
def mulForm (h : X → ℂ) (w : Form X) : Form X := fun x => h x • w x

variable {e e₁ : OpenPartialHomeomorph X ℂ} {c : OpenPartialHomeomorph Y ℂ} {p : X}

lemma mdiff_symm (he : e ∈ Charts X) {z : ℂ} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
  (contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp)

/-- The rule for the pull-back in charts: `f^*(g dz) = g(ψ) ψ' du`. -/
lemma coef_pull {f : X → Y} {w : Form Y} (he : e ∈ Charts X) (hc : c ∈ Charts Y) {z : ℂ}
    (hz : z ∈ e.target) (hf : HoloAt f (e.symm z)) (hq : f (e.symm z) ∈ c.source) :
    coef (pull f w) e z = coef w c (inCharts e c f z) * deriv (inCharts e c f) z := by
  let ψ := inCharts e c f
  have aψ : AnalyticAt ℂ ψ z := by
    have := hf.analytic he hc (e.map_target hz) hq
    rwa [e.right_inv hz] at this
  have mt : ψ z ∈ c.target := c.map_source hq
  have back : c.symm (ψ z) = f (e.symm z) := c.left_inv hq
  have ev : f ∘ e.symm =ᶠ[𝓝 z] c.symm ∘ ψ := by
    have := (hf.continuousAt.comp (e.symm.continuousAt hz)) (c.open_source.mem_nhds hq)
    filter_upwards [this] with y hy
    exact (c.left_inv hy).symm
  have h1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (f ∘ e.symm) z = (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm z)).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z) :=
    mfderiv_comp z (hf.mdifferentiableAt (by simp)) (mdiff_symm he hz)
  have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (c.symm ∘ ψ) z = (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (ψ z)).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ z) :=
    mfderiv_comp z (mdiff_symm hc mt) aψ.differentiableAt.mdifferentiableAt
  have h3 := ev.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
  have key : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm z) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z (1 : ℂ)) =
      deriv ψ z • (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (ψ z) (1 : ℂ) : ℂ) := by
    have e1 := DFunLike.congr_fun (h1.symm.trans (h3.trans h2)) (1 : ℂ)
    refine Eq.trans e1 ?_
    have e2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ z (1 : ℂ) = deriv ψ z • (1 : ℂ) := by
      rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]; rfl
    refine Eq.trans (congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (ψ z)) e2) ?_
    exact (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (ψ z)).map_smul _ _
  have base (y y' : Y) (h : y = y') (v : ℂ) : (w y : ℂ →L[ℂ] ℂ) v = (w y' : ℂ →L[ℂ] ℂ) v := by
    rw [h]
  have e3 : coef (pull f w) e z = (w (f (e.symm z)) : ℂ →L[ℂ] ℂ)
      (deriv ψ z • (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (ψ z) (1 : ℂ) : ℂ)) :=
    congrArg (w (f (e.symm z)) : ℂ →L[ℂ] ℂ) key
  refine e3.trans (((w (f (e.symm z)) : ℂ →L[ℂ] ℂ).map_smul _ _).trans ?_)
  refine (congrArg (deriv ψ z • ·) (base _ _ back.symm _)).trans ?_
  exact mul_comm _ _

lemma pull_id (w : Form X) : pull id w = w := by
  funext x
  have : mfderiv 𝓘(ℂ) 𝓘(ℂ) (id : X → X) x = ContinuousLinearMap.id ℂ _ := mfderiv_id
  refine (congrArg (fun L => (w x).comp L) this).trans ?_
  exact ContinuousLinearMap.comp_id _

/-- The rule for the change of coordinates: `h(w) = g(τ(w)) τ'(w)`. -/
lemma coef_change (w : Form X) (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) {z : ℂ}
    (hz : z ∈ e.target) (hq : e.symm z ∈ e₁.source) :
    coef w e z = coef w e₁ (e₁ (e.symm z)) * deriv (fun z => e₁ (e.symm z)) z := by
  have := coef_pull (f := id) (w := w) he he₁ hz contMDiffAt_id hq
  rwa [pull_id] at this

lemma coef_change_ev (w : Form X) (he : e ∈ Charts X) (he₁ : e₁ ∈ Charts X) (hp : p ∈ e.source)
    (hq : p ∈ e₁.source) : ∀ᶠ z in 𝓝 (e p), coef w e z =
      coef w e₁ (e₁ (e.symm z)) * deriv (fun z => e₁ (e.symm z)) z := by
  filter_upwards [near_chart hp (e₁.open_source.mem_nhds hq),
    e.open_target.mem_nhds (e.map_source hp)] with z h1 h2
  exact coef_change w he he₁ h2 h1

lemma mero_iff (w : Form X) (he : e ∈ Charts X) (hp : p ∈ e.source) :
    MeromorphicAt (coef w (chartAt ℂ p)) (chartAt ℂ p p) ↔ MeromorphicAt (coef w e) (e p) := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hs := mem_chart_source ℂ p
  have key {a b : OpenPartialHomeomorph X ℂ} (ha : a ∈ Charts X) (hb : b ∈ Charts X)
      (pa : p ∈ a.source) (pb : p ∈ b.source) (h : MeromorphicAt (coef w b) (b p)) :
      MeromorphicAt (coef w a) (a p) := by
    have τ := change_analytic ha hb pa pb
    refine MeromorphicAt.congr ?_
      (((coef_change_ev w ha hb pa pb).filter_mono nhdsWithin_le_nhds).mono fun z hz => hz.symm)
    refine MeromorphicAt.mul (f := fun z => coef w b (b (a.symm z))) ?_ τ.deriv.meromorphicAt
    exact MeromorphicAt.comp_analyticAt (g := fun z => b (a.symm z))
      (by rw [a.left_inv pa]; exact h) τ
  exact ⟨key he hX hp hs, key hX he hs hp⟩

/-- The order does not depend on the chart. -/
lemma ford_eq (w : Form X) (he : e ∈ Charts X) (hp : p ∈ e.source) :
    ford w p = meromorphicOrderAt (coef w e) (e p) := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hs := mem_chart_source ℂ p
  have τ := change_analytic he hX hp hs
  have τ' := change_deriv he hX hp hs
  rw [meromorphicOrderAt_congr ((coef_change_ev w he hX hp hs).filter_mono nhdsWithin_le_nhds)]
  have := meromorphicOrderAt_mul_of_ne_zero (f := fun z => coef w (chartAt ℂ p)
    (chartAt ℂ p (e.symm z))) τ.deriv τ'
  rw [mul_comm] at this
  refine Eq.trans ?_ this.symm
  have := meromorphicOrderAt_comp_of_deriv_ne_zero (f := coef w (chartAt ℂ p)) τ τ'
  rw [e.left_inv hp] at this
  exact this.symm

/-- In charts `dh` is `h'(z) dz`. -/
lemma coef_diff {h : X → ℂ} (he : e ∈ Charts X) {z : ℂ} (hz : z ∈ e.target)
    (hh : HoloAt h (e.symm z)) : coef (diff h) e z = deriv (fun z => h (e.symm z)) z := by
  have h1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (h ∘ e.symm) z = (mfderiv 𝓘(ℂ) 𝓘(ℂ) h (e.symm z)).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z) :=
    mfderiv_comp z (hh.mdifferentiableAt (by simp)) (mdiff_symm he hz)
  rw [mfderiv_eq_fderiv] at h1
  exact (DFunLike.congr_fun h1 (1 : ℂ)).symm

lemma coef_mul (h : X → ℂ) (w : Form X) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    coef (mulForm h w) e z = h (e.symm z) * coef w e z := rfl

lemma mero_mul {h : X → ℂ} {w : Form X} (hh : Mero h) (hw : MeroForm w) :
    MeroForm (mulForm h w) := by
  intro p
  have := MeromorphicAt.mul (hh p) (hw p)
  exact this.congr (.of_forall fun z => (coef_mul h w _ z).symm)

lemma ford_mul {h : X → ℂ} {w : Form X} (hh : MeroAt h p)
    (hw : MeromorphicAt (coef w (chartAt ℂ p)) (chartAt ℂ p p)) :
    ford (mulForm h w) p = ord h p + ford w p :=
  (meromorphicOrderAt_congr (.of_forall fun z => coef_mul h w _ z)).trans
    (meromorphicOrderAt_mul hh hw)

/-! ### Residues of functions of one variable -/

/-- The number `c` is the coefficient of `1 / (z - a)` in the Laurent expansion of `g` at `a`. -/
def IsResidue (g : ℂ → ℂ) (a c : ℂ) : Prop :=
  ∃ (m : ℕ) (b : ℕ → ℂ) (H : ℂ → ℂ), AnalyticAt ℂ H a ∧ b 0 = c ∧
    ∀ᶠ z in 𝓝[≠] a, g z = ∑ n ∈ Finset.range (m + 1), b n * (z - a) ^ (-(n + 1 : ℤ)) + H z

lemma laurent (n : ℕ) : ∀ (g h : ℂ → ℂ) (a : ℂ), AnalyticAt ℂ h a →
    (∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ (-(n : ℤ)) * h z) → ∃ c, IsResidue g a c := by
  induction n with
  | zero =>
    intro g h a ha hg
    exact ⟨0, 0, 0, h, ha, rfl, hg.mono fun z hz => by simpa using hz⟩
  | succ n ih =>
    intro g h a ha hg
    obtain ⟨-, m, b, H, hH, -, k⟩ := ih (fun z => (z - a) ^ (-(n : ℤ)) * dslope h a z)
      (dslope h a) a (by simpa using ha.dslope a) (.of_forall fun z => rfl)
    let b' : ℕ → ℂ := fun j => (if j ≤ m then b j else 0) + if j = n then h a else 0
    refine ⟨b' 0, m + n, b', H, hH, rfl, ?_⟩
    filter_upwards [hg, k, self_mem_nhdsWithin] with z h1 h2 h3
    have h3 : z - a ≠ 0 := sub_ne_zero.mpr h3
    have ds : h z = h a + (z - a) * dslope h a z := by
      have := sub_smul_dslope h a z
      rw [smul_eq_mul] at this; rw [this]; ring
    have s1 : ∑ j ∈ Finset.range (m + n + 1), (if j ≤ m then b j else 0) *
        (z - a) ^ (-(j + 1 : ℤ)) = ∑ j ∈ Finset.range (m + 1), b j * (z - a) ^ (-(j + 1 : ℤ)) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
      · simp only [Finset.mem_range] at hj ⊢; omega
      · simp only [Finset.mem_sdiff, Finset.mem_range] at hj
        rw [ite_eq_right (by omega), zero_mul]
      · simp only [Finset.mem_range] at hj
        rw [ite_eq_left (by omega)]
    have s2 : ∑ j ∈ Finset.range (m + n + 1), (if j = n then h a else 0) *
        (z - a) ^ (-(j + 1 : ℤ)) = h a * (z - a) ^ (-(n + 1 : ℤ)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hj; rw [ite_eq_right hj, zero_mul]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    simp only [b', add_mul, Finset.sum_add_distrib]
    rw [s1, s2, add_right_comm, ← h2, h1, ds]
    have : (z - a) ^ (-(n : ℤ)) = (z - a) ^ (-(n + 1 : ℤ)) * (z - a) := by
      rw [← zpow_add_one₀ h3]; congr 1; ring
    rw [this]; push_cast; ring

/-- Every meromorphic function has a Laurent expansion. -/
lemma residue_exists {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) : ∃ c, IsResidue g a c := by
  obtain ⟨n, hn⟩ := hg
  refine laurent n g _ a hn ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have : z - a ≠ 0 := sub_ne_zero.mpr hz
  rw [smul_eq_mul, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero n this)]

/-- The integral over a small circle around `a` is `2πi` times the residue. -/
lemma circle {g : ℂ → ℂ} {a c : ℂ} (h : IsResidue g a c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∮ z in C(a, r), g z) = 2 * Real.pi * Complex.I * c := by
  obtain ⟨m, b, H, hH, rfl, k⟩ := h
  have k' := eventually_nhdsWithin_iff.mp k
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp (k'.and hH.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨r0, rR⟩
  have sub : closedBall a r ⊆ ball a R := closedBall_subset_ball rR
  have ne {z} (hz : z ∈ sphere a r) : z - a ≠ 0 := by
    rw [mem_sphere_iff_norm] at hz
    exact norm_pos_iff.mp (hz ▸ r0)
  have e : (∮ z in C(a, r), g z) = ∮ z in C(a, r),
      (∑ n ∈ Finset.range (m + 1), b n * (z - a) ^ (-(n + 1 : ℤ)) + H z) :=
    circleIntegral.integral_congr r0.le fun z hz =>
      (hb z (sub (sphere_subset_closedBall hz))).1 (sub_ne_zero.mp (ne hz))
  have iP (n : ℕ) : CircleIntegrable (fun z => b n * (z - a) ^ (-(n + 1 : ℤ))) a r := by
    refine ContinuousOn.circleIntegrable r0.le (continuousOn_const.mul ?_)
    exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz => .inl (ne hz)
  have dH : DifferentiableOn ℂ H (closedBall a r) := fun z hz =>
    (hb z (sub hz)).2.differentiableAt.differentiableWithinAt
  have iH : CircleIntegrable H a r :=
    (dH.continuousOn.mono sphere_subset_closedBall).circleIntegrable r0.le
  have zH : (∮ z in C(a, r), H z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable r0.le countable_empty
      dH.continuousOn fun z hz => (hb z (sub (ball_subset_closedBall hz.1))).2.differentiableAt
  rw [e, circleIntegral.integral_add ?_ iH, zH, add_zero, circleIntegral.integral_fun_sum
    fun n _ => iP n, Finset.sum_eq_single 0]
  · rw [circleIntegral.integral_const_mul]
    have : (∮ z in C(a, r), (z - a) ^ (-(((0 : ℕ) : ℤ) + 1))) = 2 * Real.pi * Complex.I := by
      have := circleIntegral.integral_sub_center_inv a r0.ne'
      simpa using this
    rw [this]; ring
  · intro n _ hn
    rw [circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  · simp
  · have := CircleIntegrable.sum (Finset.range (m + 1)) fun n _ => iP n
    convert this using 1
    ext z; simp

lemma residue_unique {g : ℂ → ℂ} {a c d : ℂ} (h : IsResidue g a c) (h' : IsResidue g a d) :
    c = d := by
  obtain ⟨r, h1, h2⟩ := ((circle h).and (circle h')).exists
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (h1.symm.trans h2)

/-- The residue of `g` at `a`. -/
def resAt (g : ℂ → ℂ) (a : ℂ) : ℂ := Classical.epsilon (IsResidue g a)

lemma resAt_spec {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) : IsResidue g a (resAt g a) :=
  Classical.epsilon_spec (residue_exists hg)

lemma resAt_eq {g : ℂ → ℂ} {a c : ℂ} (h : IsResidue g a c) : resAt g a = c :=
  residue_unique (Classical.epsilon_spec ⟨c, h⟩) h

lemma IsResidue.congr {g g' : ℂ → ℂ} {a c : ℂ} (h : IsResidue g a c) (e : g =ᶠ[𝓝[≠] a] g') :
    IsResidue g' a c := by
  obtain ⟨m, b, H, hH, h0, k⟩ := h
  exact ⟨m, b, H, hH, h0, by filter_upwards [k, e] with z h1 h2; rw [← h2, h1]⟩

/-- Where the order is not negative, the residue is `0`. -/
lemma resAt_regular {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) (h : 0 ≤ meromorphicOrderAt g a) :
    resAt g a = 0 := by
  obtain ⟨H, hH, e⟩ := hg.meromorphicOrderAt_nonneg_iff.mp h
  exact resAt_eq ⟨0, 0, H, hH, rfl, e.mono fun z hz => by simpa using hz⟩

/-- At a pole of order one the residue is not `0`. -/
lemma resAt_simple {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a)
    (h : meromorphicOrderAt g a = (-1 : ℤ)) : resAt g a ≠ 0 := by
  obtain ⟨h, ha, h0, e⟩ := (meromorphicOrderAt_eq_int_iff hg).mp h
  rw [resAt_eq (c := h a) ⟨0, fun _ => h a, dslope h a, by simpa using ha.dslope a, rfl, ?_⟩]
  · exact h0
  · filter_upwards [e, self_mem_nhdsWithin] with z hz hn
    have hn : z - a ≠ 0 := sub_ne_zero.mpr hn
    have := sub_smul_dslope h a z
    rw [smul_eq_mul] at this
    rw [hz]; simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      zpow_neg_one, smul_eq_mul]
    field_simp
    linear_combination -this

/-- The residue of `g' / g` is the order of `g`. -/
lemma resAt_logDeriv {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) {n : ℤ}
    (h : meromorphicOrderAt g a = n) : resAt (fun z => (g z)⁻¹ * deriv g z) a = n := by
  obtain ⟨h, ha, h0, e⟩ := (meromorphicOrderAt_eq_int_iff hg).mp h
  refine resAt_eq ⟨0, fun _ => n, fun z => deriv h z / h z, ha.deriv.div ha h0, rfl, ?_⟩
  have e' := eventually_eventually_nhdsWithin.mpr e
  filter_upwards [e, e', self_mem_nhdsWithin, ha.eventually_analyticAt.filter_mono
    nhdsWithin_le_nhds, (ha.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds]
    with z h1 h2 hn h3 h4
  rw [isOpen_compl_singleton.nhdsWithin_eq hn] at h2
  have hn : z - a ≠ 0 := sub_ne_zero.mpr hn
  have d : HasDerivAt (fun z => (z - a) ^ n • h z)
      ((n * (z - a) ^ (n - 1)) * h z + (z - a) ^ n * deriv h z) z := by
    have d1 := (hasDerivAt_zpow n (z - a) (.inl hn)).comp z ((hasDerivAt_id z).sub_const a)
    rw [mul_one] at d1
    exact d1.mul h3.differentiableAt.hasDerivAt
  have h2 : g =ᶠ[𝓝 z] fun z => (z - a) ^ n • h z := h2
  rw [h2.deriv_eq, d.deriv, h1]
  have := zpow_ne_zero n hn
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, zpow_neg_one,
    smul_eq_mul]
  rw [zpow_sub_one₀ hn]
  field_simp

/-- The residue of a form at a point. -/
def residue (w : Form X) (p : X) : ℂ := resAt (coef w (chartAt ℂ p)) (chartAt ℂ p p)

/-! ### The residue does not depend on the chart -/

lemma small_circle {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ sphere a r, AnalyticAt ℂ g z := by
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hg.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨r0, rR⟩ z hz
  refine hb z (closedBall_subset_ball rR (sphere_subset_closedBall hz)) fun h => ?_
  rw [mem_singleton_iff.mp h, mem_sphere, dist_self] at hz
  exact r0.ne hz

lemma resAt_circle {g : ℂ → ℂ} {a c : ℂ} (hg : MeromorphicAt g a)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∮ z in C(a, r), g z) = 2 * Real.pi * Complex.I * c) :
    resAt g a = c := by
  obtain ⟨r, h1, h2⟩ := ((circle (resAt_spec hg)).and h).exists
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (h1.symm.trans h2)

lemma resAt_congr {g g' : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) (e : g =ᶠ[𝓝[≠] a] g') :
    resAt g' a = resAt g a := resAt_eq ((resAt_spec hg).congr e)

lemma resAt_add {g h : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) (hh : MeromorphicAt h a) :
    resAt (fun z => g z + h z) a = resAt g a + resAt h a := by
  refine resAt_circle (hg.add hh) ?_
  filter_upwards [circle (resAt_spec hg), circle (resAt_spec hh), small_circle hg,
    small_circle hh, self_mem_nhdsWithin] with r h1 h2 h3 h4 h5
  rw [circleIntegral.integral_add, h1, h2]
  · ring
  · exact ContinuousOn.circleIntegrable (le_of_lt h5) fun z hz =>
      (h3 z hz).continuousAt.continuousWithinAt
  · exact ContinuousOn.circleIntegrable (le_of_lt h5) fun z hz =>
      (h4 z hz).continuousAt.continuousWithinAt

lemma resAt_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {a : ℂ}
    (hg : ∀ i ∈ s, MeromorphicAt (g i) a) :
    MeromorphicAt (fun z => ∑ i ∈ s, g i z) a ∧
      resAt (fun z => ∑ i ∈ s, g i z) a = ∑ i ∈ s, resAt (g i) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨analyticAt_const.meromorphicAt, resAt_regular analyticAt_const.meromorphicAt
      analyticAt_const.meromorphicOrderAt_nonneg⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have h3 := hg i (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hi]
    exact ⟨h3.add h1, by rw [resAt_add h3 h1, h2]⟩

lemma resAt_const_mul {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) (c : ℂ) :
    resAt (fun z => c * g z) a = c * resAt g a := by
  refine resAt_circle (analyticAt_const.meromorphicAt.mul hg) ?_
  filter_upwards [circle (resAt_spec hg)] with r h
  rw [circleIntegral.integral_const_mul, h]; ring

/-- A derivative has the residue `0`. -/
lemma resAt_deriv {F : ℂ → ℂ} {a : ℂ} (hF : MeromorphicAt F a) : resAt (deriv F) a = 0 := by
  refine resAt_circle hF.deriv ?_
  filter_upwards [small_circle hF, self_mem_nhdsWithin] with r h h0
  rw [mul_zero]
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt (le_of_lt h0) fun z hz =>
    (h z hz).differentiableAt.hasDerivAt.hasDerivWithinAt

/-- The residue of `g(τ) τ'` is the residue of `g`. -/
lemma resAt_comp {g τ : ℂ → ℂ} {b : ℂ} (hτ : AnalyticAt ℂ τ b) (h0 : deriv τ b ≠ 0)
    (hg : MeromorphicAt g (τ b)) : resAt (fun z => g (τ z) * deriv τ z) b = resAt g (τ b) := by
  obtain ⟨m, k, H, hH, hk, ev⟩ := resAt_spec hg
  set a := τ b
  have inj : ∀ᶠ z in 𝓝[≠] b, τ z ≠ a := hτ.differentiableAt.hasDerivAt.eventually_ne h0
  have ten : Tendsto τ (𝓝[≠] b) (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr
    ⟨hτ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, inj⟩
  have aσ : AnalyticAt ℂ (fun z => τ z - a) b := hτ.sub analyticAt_const
  let T := fun (n : ℕ) (z : ℂ) => k n * ((τ z - a) ^ (-(n + 1 : ℤ)) * deriv τ z)
  have mT' (n : ℕ) : MeromorphicAt (fun z => (τ z - a) ^ (-(n + 1 : ℤ)) * deriv τ z) b :=
    (aσ.meromorphicAt.zpow _).mul hτ.deriv.meromorphicAt
  have mT (n : ℕ) : MeromorphicAt (T n) b := analyticAt_const.meromorphicAt.mul (mT' n)
  have aH : AnalyticAt ℂ (fun z => H (τ z) * deriv τ z) b :=
    (AnalyticAt.comp (g := H) (f := τ) hH hτ).mul hτ.deriv
  obtain ⟨m1, r1⟩ := resAt_sum (Finset.range (m + 1)) fun n _ => mT n
  have e : (fun z => ∑ n ∈ Finset.range (m + 1), T n z + H (τ z) * deriv τ z) =ᶠ[𝓝[≠] b]
      fun z => g (τ z) * deriv τ z := by
    filter_upwards [ten.eventually ev] with z hz
    rw [hz, add_mul, Finset.sum_mul]
    simp only [T, mul_assoc]
  refine (resAt_congr (m1.add aH.meromorphicAt) e).trans
    ((resAt_add m1 aH.meromorphicAt).trans ?_)
  rw [r1, resAt_regular aH.meromorphicAt aH.meromorphicOrderAt_nonneg, add_zero, Finset.sum_eq_single 0]
  · rw [resAt_const_mul (mT' 0), hk]
    have o : meromorphicOrderAt (fun z => τ z - a) b = (1 : ℤ) := by
      rw [aσ.meromorphicOrderAt_eq, hτ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero h0]
      rfl
    have r := resAt_logDeriv aσ.meromorphicAt o
    have : (fun z => (τ z - a) ^ (-(((0 : ℕ) : ℤ) + 1)) * deriv τ z) =
        fun z => (τ z - a)⁻¹ * deriv (fun z => τ z - a) z := by
      funext z; simp
    rw [this, r]; simp
  · intro n _ hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [resAt_const_mul (mT' n)]
    let F := fun z => (-(n : ℂ))⁻¹ * (τ z - a) ^ (-(n : ℤ))
    have mF : MeromorphicAt F b := analyticAt_const.meromorphicAt.mul (aσ.meromorphicAt.zpow _)
    have : deriv F =ᶠ[𝓝[≠] b] fun z => (τ z - a) ^ (-(n + 1 : ℤ)) * deriv τ z := by
      filter_upwards [inj, nhdsWithin_le_nhds hτ.eventually_analyticAt] with z h1 h2
      have d := ((hasDerivAt_zpow (-(n : ℤ)) (τ z - a) (.inl (sub_ne_zero.mpr h1))).comp z
        (h2.differentiableAt.hasDerivAt.sub_const a)).const_mul (-(n : ℂ))⁻¹
      refine d.deriv.trans ?_
      rw [show -(n : ℤ) - 1 = -(n + 1 : ℤ) by ring]
      push_cast
      field_simp
    rw [resAt_congr mF.deriv this, resAt_deriv mF, mul_zero]
  · simp

/-- The residue of a form can be computed in any chart. -/
theorem residue_eq {w : Form X} (hw : MeroForm w) (he : e ∈ Charts X) (hp : p ∈ e.source) :
    resAt (coef w e) (e p) = residue w p := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hs := mem_chart_source ℂ p
  have τ := change_analytic he hX hp hs
  have h0 := change_deriv he hX hp hs
  have t : (fun z => chartAt ℂ p (e.symm z)) (e p) = chartAt ℂ p p := by simp [e.left_inv hp]
  have hg : MeromorphicAt (coef w (chartAt ℂ p)) ((fun z => chartAt ℂ p (e.symm z)) (e p)) := by
    rw [t]; exact hw p
  have h1 := resAt_comp τ h0 hg
  simp only [e.left_inv hp] at h1
  rw [residue, ← h1]
  have m := (mero_iff w he hp).mp (hw p)
  exact (resAt_congr m ((coef_change_ev w he hX hp hs).filter_mono nhdsWithin_le_nhds)).symm

end Arche.Lessons.RiemannSurfaces.Forms
