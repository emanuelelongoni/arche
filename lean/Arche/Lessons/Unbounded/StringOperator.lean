import Arche.Lessons.Unbounded.Momentum
import Arche.Lessons.Unbounded.Resolvent
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The operator of the second derivative with fixed ends

Certificate for `x.ana.unbounded.string.solution`: solve the equation once.
-/

open MeasureTheory Set Filter Topology ComplexConjugate

noncomputable section

namespace Arche.Lessons.Unbounded.StringOperator

open LinearPMap Basics SelfAdjoint Arche.Lessons.Unbounded.Interval Momentum Resolvent
open Complex (I)

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The Hilbert space `L²(0,1)`. -/
abbrev H := L2 (Ioo (0 : ℝ) 1)

/-- The Lebesgue measure on `(0,1)`. -/
abbrev ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)

local notation "hU" => openInterval_unit

/-- The pairs `(u, -u'')` with `u ∈ W`, `u' ∈ W` and `u(0) = u(1) = 0`: `F` is the continuous
function of `u`, `g = u'`, `G` is the continuous function of `u'`, and `h = u''`. -/
def graphA : Submodule ℂ (H × H) where
  carrier := {p | ∃ F g G h, Prim (Ioo 0 1) F p.1 g ∧ Prim (Ioo 0 1) G g h ∧ F 0 = 0 ∧ F 1 = 0 ∧
    p.2 = -h}
  zero_mem' := ⟨_, 0, _, 0, Prim.zero hU, Prim.zero hU, rfl, rfl, by simp⟩
  add_mem' := by
    rintro p q ⟨F, g, G, h, a, b, c, d, e⟩ ⟨F', g', G', h', a', b', c', d', e'⟩
    exact ⟨_, _, _, _, a.add hU a', b.add hU b', by simp [c, c'], by simp [d, d'],
      by rw [Prod.snd_add, e, e', neg_add]⟩
  smul_mem' := by
    rintro c p ⟨F, g, G, h, a, b, c', d, e⟩
    exact ⟨_, _, _, _, a.smul hU c, b.smul hU c, by simp [c'], by simp [d],
      by rw [Prod.smul_snd, e, smul_neg]⟩

/-- `A u = -u''` with `D(A) = {u ∈ W : u' ∈ W, u(0) = u(1) = 0}`. -/
def A : H →ₗ.[ℂ] H := graphA.toLinearPMap

theorem A_graph : A.graph = graphA := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro ⟨f, k⟩ ⟨F, g, G, h, a, b, -, -, e⟩ (rfl : f = 0)
  change k = -h at e
  change k = 0
  obtain rfl := a.unique hU (Prim.zero hU)
  rw [e, b.unique hU (Prim.zero hU), neg_zero]

theorem mem_A {u k : H} : (u, k) ∈ A.graph ↔ ∃ F g G h, Prim (Ioo 0 1) F u g ∧
    Prim (Ioo 0 1) G g h ∧ F 0 = 0 ∧ F 1 = 0 ∧ k = -h := by
  rw [A_graph]; rfl

/-! ### Classes of continuous functions -/

/-- The class of a continuous function. -/
def cls (u : ℝ → ℂ) (hu : Continuous u) : H := (memLp_unit hu).toLp u

theorem cls_ae {u : ℝ → ℂ} (hu : Continuous u) : cls u hu =ᵐ[ν] u := (memLp_unit hu).coeFn_toLp

theorem prim_cls {F F' : ℝ → ℂ} (h : ∀ x, HasDerivAt F (F' x) x) (hF : Continuous F)
    (h' : Continuous F') : Prim (Ioo 0 1) F (cls F hF) (cls F' h') :=
  Prim.of_memLp hU hF.continuousOn (memLp_unit hF) (memLp_unit h') fun x _ y _ _ =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (h'.intervalIntegrable x y)).symm

/-- Twice continuously differentiable functions that are `0` at both ends are in `D(A)`. -/
theorem smooth_mem {F F' F'' : ℝ → ℂ} (h : ∀ x, HasDerivAt F (F' x) x)
    (h' : ∀ x, HasDerivAt F' (F'' x) x) (hF : Continuous F) (hF' : Continuous F')
    (hF'' : Continuous F'') (h0 : F 0 = 0) (h1 : F 1 = 0) :
    (cls F hF, -cls F'' hF'') ∈ A.graph :=
  mem_A.2 ⟨F, _, F', _, prim_cls h hF hF', prim_cls h' hF' hF'', h0, h1, rfl⟩

theorem norm_le_of_bound {f : H} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  have := Lp.norm_le_of_ae_bound hC h
  simpa [measureUnivNNReal] using this

theorem inner_cls {u : ℝ → ℂ} (hu : Continuous u) (f : H) :
    ⟪cls u hu, f⟫ = ∫ t in Ioo (0 : ℝ) 1, conj (u t) * f t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cls_ae hu] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

/-! ### Step 1: symmetric and positive -/

/-- `⟨A u, v⟩ = ∫ u' v̄'`, for `u ∈ D(A)` and `v ∈ W` with `v(0) = v(1) = 0`. -/
theorem inner_deriv {F G K : ℝ → ℂ} {u g h v k : H} (_hF : Prim (Ioo 0 1) F u g)
    (hG : Prim (Ioo 0 1) G g h) (hK : Prim (Ioo 0 1) K v k) (h0 : K 0 = 0) (h1 : K 1 = 0) :
    ⟪-h, v⟫ = ⟪g, k⟫ := by
  have := boundary_unit hG hK
  rw [h0, h1, mul_zero, mul_zero, sub_zero] at this
  rw [inner_neg_left]; linear_combination -this

/-- Polynomials are dense in `L²(0,1)`: continuous functions are, and Weierstrass's theorem. -/
theorem poly_dense {w : H}
    (h : ∀ p : Polynomial ℂ, ⟪cls (fun t => p.eval (t : ℂ)) (by fun_prop), w⟫ = 0) : w = 0 := by
  by_contra hw
  have pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨_, hφ, ⟨φ, rfl⟩⟩ := Metric.dense_iff.1
    (BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ (p := 2) (by simp)) w (‖w‖ / 4)
    (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hφ
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun t => (φ t).re)
    (by fun_prop) (‖w‖ / 8) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun t => (φ t).im)
    (by fun_prop) (‖w‖ / 8) (by positivity)
  let P : Polynomial ℂ := p.map Complex.ofRealHom + Polynomial.C I * q.map Complex.ofRealHom
  have eP : ∀ t : ℝ, P.eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) + I * ((q.eval t : ℝ) : ℂ) := fun t => by
    have r : ∀ s : Polynomial ℝ, (s.map Complex.ofRealHom).eval (t : ℂ) = ((s.eval t : ℝ) : ℂ) :=
      fun s => Polynomial.eval_map_apply (f := Complex.ofRealHom) t
    simp [P, r]
  let c : H := cls (fun t => P.eval (t : ℂ)) (by fun_prop)
  have near : ‖c - BoundedContinuousFunction.toLp 2 ν ℂ φ‖ ≤ ‖w‖ / 4 := by
    refine norm_le_of_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub c (BoundedContinuousFunction.toLp 2 ν ℂ φ),
      cls_ae (u := fun t => P.eval (t : ℂ)) (by fun_prop),
      BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℂ) ν φ,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4
    have e : (P.eval (t : ℂ)) - φ t = ((p.eval t - (φ t).re : ℝ) : ℂ) +
        I * ((q.eval t - (φ t).im : ℝ) : ℂ) := by
      rw [eP]; nth_rw 1 [← Complex.re_add_im (φ t)]; push_cast; ring
    rw [h1, Pi.sub_apply, h3, show c t = _ from h2, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    have := hp t (Ioo_subset_Icc_self h4)
    have := hq t (Ioo_subset_Icc_self h4)
    simp only [Real.norm_eq_abs]
    linarith
  have h3 : ‖w - c‖ ≤ ‖w‖ / 2 := by
    have : w - c = -(BoundedContinuousFunction.toLp 2 ν ℂ φ - w) -
      (c - BoundedContinuousFunction.toLp 2 ν ℂ φ) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]; linarith
  have h4 : ‖w‖ ^ 2 ≤ ‖w - c‖ * ‖w‖ := by
    have : ⟪w - c, w⟫ = ⟪w, w⟫ := by rw [inner_sub_left, h P, sub_zero]
    have := this ▸ norm_inner_le_norm (𝕜 := ℂ) (w - c) w
    rwa [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at this
  nlinarith

/-- `D(A)` contains the products `x(1-x)p(x)`, so it is dense. -/
theorem A_dense : Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro h hh
  have b : Continuous fun t : ℝ => ((t * (1 - t) : ℝ) : ℂ) := by fun_prop
  have mem : MemLp (fun t : ℝ => ((t * (1 - t) : ℝ) : ℂ) * h t) 2 ν := by
    refine (Lp.memLp h).of_le_mul (c := 1)
      (b.aestronglyMeasurable.mul (Lp.memLp h).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    gcongr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have w0 : mem.toLp _ = 0 := poly_dense fun p => by
    let q : Polynomial ℂ := Polynomial.X * (1 - Polynomial.X) * p
    have d : ∀ (q : Polynomial ℂ) (x : ℝ), HasDerivAt (fun t : ℝ => q.eval (t : ℂ))
        (q.derivative.eval (x : ℂ)) x := fun q x => (q.hasDerivAt (x : ℂ)).comp_ofReal
    have hm := smooth_mem (d q) (d q.derivative) (by fun_prop) (by fun_prop) (by fun_prop)
      (by simp [q]) (by simp [q])
    have h1 := (Submodule.mem_orthogonal _ _).1 hh _ (LinearPMap.mem_domain_of_mem_graph hm)
    rw [inner_cls] at h1 ⊢
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [mem.coeFn_toLp] with t ht
    rw [ht]
    simp [q]
    ring
  refine Lp.ext ?_
  filter_upwards [mem.coeFn_toLp, w0 ▸ Lp.coeFn_zero ℂ 2 ν, Lp.coeFn_zero ℂ 2 ν,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4
  rw [h3]
  rw [h2] at h1
  have : ((t * (1 - t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos h4.1 (sub_pos.2 h4.2)).ne'
  exact (mul_eq_zero.1 h1.symm).resolve_left this

theorem A_symmetric : Symmetric A := by
  refine ⟨A_dense, fun x y => ?_⟩
  obtain ⟨F, g, G, h, a, b, c, d, e⟩ := mem_A.1 (A.mem_graph x)
  obtain ⟨F', g', G', h', a', b', c', d', e'⟩ := mem_A.1 (A.mem_graph y)
  rw [e, e', inner_deriv a b a' c' d', ← inner_conj_symm, ← inner_conj_symm _ (-h'),
    inner_deriv a' b' a c d]

/-! ### Step 2: the equation can be solved -/

/-- `x ∫₀¹ (1-t) f(t) dt - ∫₀ˣ (x-t) f(t) dt`. -/
def sol (f : H) (x : ℝ) : ℂ :=
  x * (∫ t in (0 : ℝ)..1, (1 - t) * f t) - ∫ t in (0 : ℝ)..x, (x - t) * f t

theorem mem0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_unit]; simp
theorem mem1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_unit]; simp

/-- `∫₀ˣ (x-t) f(t) dt = ∫₀ˣ ∫₀ᵗ f`. -/
theorem double (f : H) {x : ℝ} (hx : x ∈ closure (Ioo (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..x, (x - t) * f t = ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, f s := by
  have x0 : 0 ≤ x := by rw [closure_unit] at hx; exact hx.1
  have i := intervalIntegrable hU (Lp.memLp f) mem0 hx
  have hs : uIcc 0 x ⊆ closure (Ioo (0 : ℝ) 1) := OpenInterval.uIcc_subset hU mem0 hx
  have c := (continuousOn_integral hU f mem0).mono hs
  have p := Interval.parts x0 (F := fun t => ∫ s in (0 : ℝ)..t, f s) (f := f)
    (G := fun t : ℝ => (x : ℂ) - t) (g := fun _ => -1) i intervalIntegrable_const
    (fun t _ => by simp) (fun t _ => by simp)
  have i1 : IntervalIntegrable (fun t => f t * ((x : ℂ) - t)) volume 0 x :=
    i.mul_continuousOn (by fun_prop)
  have i2 : IntervalIntegrable (fun t => (∫ s in (0 : ℝ)..t, f s) * (-1 : ℂ)) volume 0 x :=
    (c.mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const] at p
  simp only [sub_self, mul_zero, intervalIntegral.integral_same, zero_mul] at p
  have : ∫ t in (0 : ℝ)..x, (x - t) * f t = ∫ t in (0 : ℝ)..x, f t * ((x : ℂ) - t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [this]; linear_combination p

/-- The function `u` is in `D(A)` and `A u = f`. -/
theorem sol_spec (f : H) : ∃ u : H, u =ᵐ[ν] sol f ∧ (u, f) ∈ A.graph := by
  set a : ℂ := ∫ t in (0 : ℝ)..1, (1 - t) * f t with ha
  let Φ : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, f t
  have cΦ : ContinuousOn Φ (closure (Ioo 0 1)) := continuousOn_integral hU f mem0
  have memC : ∀ {u : ℝ → ℂ}, ContinuousOn u (closure (Ioo 0 1)) → MemLp u 2 ν := fun {u} hu => by
    rw [closure_unit] at hu
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hu
    refine MemLp.of_bound ((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  have cG : ContinuousOn (fun x => a - Φ x) (closure (Ioo 0 1)) := continuousOn_const.sub cΦ
  have g := memC cG
  have ig : ∀ x ∈ closure (Ioo (0 : ℝ) 1), ∀ y ∈ closure (Ioo (0 : ℝ) 1),
      IntervalIntegrable (fun x => a - Φ x) volume x y := fun x hx y hy =>
    intervalIntegrable hU g hx hy
  have e : ∀ x ∈ closure (Ioo (0 : ℝ) 1), sol f x = ∫ t in (0 : ℝ)..x, (a - Φ t) := fun x hx => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable hU (memC cΦ) mem0 hx), sol, double f hx]
    simp [Φ, ha]
  have cU : ContinuousOn (sol f) (closure (Ioo 0 1)) := by
    refine ContinuousOn.congr ?_ e
    refine (continuousOn_integral hU (g.toLp _) mem0).congr fun x hx => ?_
    exact (integral_congr hU g.coeFn_toLp mem0 hx).symm
  have p1 : Prim (Ioo 0 1) (sol f) ((memC cU).toLp _) (g.toLp _) :=
    Prim.of_memLp hU cU (memC cU) g fun x hx y hy _ => by
      rw [e x hx, e y hy, intervalIntegral.integral_interval_sub_left (ig _ mem0 _ hy)
        (ig _ mem0 _ hx)]
  have p2 : Prim (Ioo 0 1) (fun x => a - Φ x) (g.toLp _) (-f) := by
    refine ⟨cG, g.coeFn_toLp, fun x hx y hy _ => ?_⟩
    rw [integral_congr hU (Lp.coeFn_neg f) hx hy]
    have i := fun z hz => intervalIntegrable hU (Lp.memLp f) mem0 (y := z) hz
    have := intervalIntegral.integral_interval_sub_left (i y hy) (i x hx)
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, ← this, Φ]
    ring
  refine ⟨_, (memC cU).coeFn_toLp, mem_A.2 ⟨_, _, _, _, p1, p2, by simp [sol], ?_, by simp⟩⟩
  simp [sol]

/-- If `u' = 0` and `u(0) = 0`, then `u = 0`. -/
theorem eq_zero_of_deriv {F : ℝ → ℂ} {u g : H} (p : Prim (Ioo 0 1) F u g) (h0 : F 0 = 0)
    (hg : g = 0) : u = 0 := by
  subst hg
  refine Lp.ext ?_
  filter_upwards [p.ae, Lp.coeFn_zero ℂ 2 ν, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
  have := p.eq_le mem0 (subset_closure h3) h3.1.le
  rw [integral_congr hU (Lp.coeFn_zero ℂ 2 ν) mem0 (subset_closure h3), h0, sub_zero] at this
  rw [h1, h2, this]; simp

theorem A_bij : Bij A 0 := by
  constructor
  · intro x y hxy
    have h0 : A (x - y) = 0 := by
      have : A x = A y := by simpa using hxy
      rw [LinearPMap.map_sub, this, sub_self]
    obtain ⟨F, g, G, h, a, b, c, d, e⟩ := mem_A.1 (A.mem_graph (x - y))
    have := inner_deriv a b a c d
    rw [← e, h0, inner_zero_left] at this
    have := eq_zero_of_deriv a c (inner_self_eq_zero.1 this.symm)
    exact sub_eq_zero.1 (Subtype.ext this)
  · intro f
    obtain ⟨u, -, hu⟩ := sol_spec f
    obtain ⟨h, e⟩ := mem_graph.1 hu
    exact ⟨⟨u, h⟩, by simpa using e⟩

theorem A_selfAdjoint : IsSelfAdjoint A := by
  refine isSelfAdjoint_of_real A_symmetric (r := 0) (image_eq_top.2 fun f => ?_)
  obtain ⟨x, hx⟩ := A_bij.2 f
  exact ⟨x, by simpa using hx⟩

theorem inverse_ae (f : H) : res A 0 A_bij f =ᵐ[ν] sol f := by
  obtain ⟨u, h1, hu⟩ := sol_spec f
  obtain ⟨h, e⟩ := mem_graph.1 hu
  have := res_left A_bij ⟨u, h⟩
  rw [zero_smul, sub_zero, e] at this
  rw [this]; exact h1

/-- An operator with a kernel `κ` that is Lipschitz in the first variable is compact: it is the
limit of the operators whose kernels are constant in the first variable on small intervals. -/
theorem compact_of_kernel {κ : ℝ → H} {C : ℝ} (hC : 0 ≤ C)
    (hκ : ∀ x y, ‖κ x - κ y‖ ≤ C * |x - y|) {S : H →L[ℂ] H}
    (hS : ∀ f, S f =ᵐ[ν] fun x => ⟪κ x, f⟫) : IsCompactOperator S := by
  have ms : ∀ n j : ℕ, MeasurableSet {x : ℝ | ⌊((n : ℝ) + 1) * x⌋₊ = j} := fun n j =>
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton j)
  let χ : ℕ → ℕ → H := fun n j => indicatorConstLp 2 (ms n j) (measure_ne_top ν _) (1 : ℂ)
  let R : ℕ → H →L[ℂ] H := fun n => ∑ j ∈ Finset.range (n + 1),
    (innerSL ℂ (κ (j / ((n : ℝ) + 1)))).smulRight (χ n j)
  have comp : ∀ n, IsCompactOperator (R n) := fun n => by
    have : R n ∈ compactOperator (RingHom.id ℂ) H H := Submodule.sum_mem _ fun j _ => by
      have h1 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (χ n j)) :=
        isCompactOperator_of_locallyCompactSpace_rng _
      exact h1.comp_clm (innerSL ℂ (κ (j / ((n : ℝ) + 1))))
    exact this
  have sum_ae : ∀ (s : Finset ℕ) (c : ℕ → ℂ) (n : ℕ), (∑ j ∈ s, c j • χ n j : H) =ᵐ[ν]
      fun x => ∑ j ∈ s, c j * if ⌊((n : ℝ) + 1) * x⌋₊ = j then 1 else 0 := fun s c n => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • χ n a) (∑ j ∈ s, c j • χ n j),
        Lp.coeFn_smul (c a) (χ n a), ih,
        indicatorConstLp_coeFn (p := 2) (hs := ms n a) (hμs := measure_ne_top ν _) (c := (1 : ℂ))]
        with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, show (χ n a) x = _ from h4,
        Finset.sum_insert ha, smul_eq_mul]
      simp only [indicator_apply, mem_ofPred_eq]
  have R_ae : ∀ n f, R n f =ᵐ[ν] fun x => ⟪κ (⌊((n : ℝ) + 1) * x⌋₊ / ((n : ℝ) + 1)), f⟫ := by
    intro n f
    have e : R n f = ∑ j ∈ Finset.range (n + 1), ⟪κ (j / ((n : ℝ) + 1)), f⟫ • χ n j := by
      simp [R, _root_.sum_apply]
    rw [e]
    filter_upwards [sum_ae (Finset.range (n + 1)) (fun j => ⟪κ (j / ((n : ℝ) + 1)), f⟫) n,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2
    rw [h1]
    have : ⌊((n : ℝ) + 1) * x⌋₊ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range, Nat.floor_lt (by have := h2.1; positivity)]
      push_cast; nlinarith [h2.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, this, ite_true]
  refine isCompactOperator_of_tendsto (F := R) (l := atTop) ?_ (Eventually.of_forall comp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => C * (1 / ((n : ℝ) + 1))) (fun _ => norm_nonneg _)
    (fun n => ?_) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine norm_le_of_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (R n f) (S f), R_ae n f, hS f, ae_restrict_mem measurableSet_Ioo]
    with x h1 h2 h3 h4
  rw [_root_.sub_apply, h1, Pi.sub_apply, h2, h3, ← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  refine (hκ _ _).trans ?_
  gcongr
  have p : (0 : ℝ) < n + 1 := by positivity
  have f1 := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * x by have := h4.1; positivity)
  have f2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * x)
  rw [show ((⌊((n : ℝ) + 1) * x⌋₊ : ℝ) / (n + 1) - x) =
    ((⌊((n : ℝ) + 1) * x⌋₊ : ℝ) - (n + 1) * x) / (n + 1) by field_simp, abs_div, abs_of_pos p]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- The kernel `k(x,t) = x(1-t) - max(x-t, 0)`. -/
def k (x t : ℝ) : ℝ := x * (1 - t) - max (x - t) 0

theorem k_cont (x : ℝ) : Continuous fun t => (k x t : ℂ) := by unfold k; fun_prop

theorem sol_eq_kernel (f : H) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    sol f x = ⟪cls _ (k_cont x), f⟫ := by
  have hx' := subset_closure hx
  have i := intervalIntegrable hU (Lp.memLp f) mem0 mem1
  have m : Continuous fun t : ℝ => ((max (x - t) 0 : ℝ) : ℂ) := by fun_prop
  have i0 := intervalIntegrable hU (Lp.memLp f) mem0 hx'
  have i1 := intervalIntegrable hU (Lp.memLp f) hx' mem1
  have e1 : ∫ t in (0 : ℝ)..1, ((max (x - t) 0 : ℝ) : ℂ) * f t =
      ∫ t in (0 : ℝ)..x, (x - t) * f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i0.continuousOn_mul m.continuousOn)
      (i1.continuousOn_mul m.continuousOn)]
    have z : ∫ t in x..1, ((max (x - t) 0 : ℝ) : ℂ) * f t = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le hx.2.le] at ht
      simp [max_eq_right (sub_nonpos.2 ht.1)]
    rw [z, add_zero]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1.le] at ht
    simp [max_eq_left (sub_nonneg.2 ht.2)]
  rw [inner_cls, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    sol, ← e1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.conj_ofReal, k]
    push_cast; ring
  · exact (i.continuousOn_mul (by fun_prop)).const_mul _
  · exact i.continuousOn_mul m.continuousOn

/-- `A⁻¹` is an integral operator with a bounded kernel, so it is compact. -/
theorem A_inv_compact : IsCompactOperator (res A 0 A_bij) := by
  obtain ⟨S, hS⟩ := exists_res (isClosed_of A_selfAdjoint) A_bij
  rw [← show (S : H → H) = res A 0 A_bij from funext hS]
  refine compact_of_kernel (κ := fun x => cls _ (k_cont x)) (C := 2) (by norm_num) (fun x y => ?_)
    fun f => ?_
  · refine norm_le_of_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (cls _ (k_cont x)) (cls _ (k_cont y)), cls_ae (k_cont x),
      cls_ae (k_cont y), ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show k x t - k y t = (x - y) * (1 - t) - (max (x - t) 0 - max (y - t) 0) by unfold k; ring]
    have a1 := abs_max_sub_max_le_abs (x - t) (y - t) 0
    rw [show x - t - (y - t) = x - y by ring] at a1
    have a2 : |(x - y) * (1 - t)| ≤ |x - y| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
      constructor <;> linarith [h4.1, h4.2]
    linarith [abs_sub ((x - y) * (1 - t)) (max (x - t) 0 - max (y - t) 0)]
  · rw [hS]
    filter_upwards [inverse_ae f, ae_restrict_mem measurableSet_Ioo] with x h1 h2
    rw [h1, sol_eq_kernel f h2]

/-! ### Step 3: the eigenvalues -/

/-- The eigenvector `√2 sin(π(n+1)x)`. -/
def e (n : ℕ) : H := cls (fun x => ((√2 * Real.sin (Real.pi * (n + 1) * x) : ℝ) : ℂ)) (by fun_prop)

theorem e_ae (n : ℕ) :
    e n =ᵐ[ν] fun x => ((√2 * Real.sin (Real.pi * (n + 1) * x) : ℝ) : ℂ) := cls_ae _

/-- The eigenvalue `π²(n+1)²`. -/
def ev (n : ℕ) : ℝ := Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2

theorem e_mem (n : ℕ) : (e n, (ev n : ℂ) • e n) ∈ A.graph := by
  set w : ℝ := Real.pi * (n + 1) with hw
  have d1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((√2 * Real.sin (w * x) : ℝ) : ℂ))
      ((√2 * (w * Real.cos (w * x)) : ℝ) : ℂ) x := fun x => by
    have := (((hasDerivAt_id' x).const_mul w).sin.const_mul √2).ofReal_comp
    convert this using 2; ring
  have d2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((√2 * (w * Real.cos (w * x)) : ℝ) : ℂ))
      ((-(w ^ 2) * (√2 * Real.sin (w * x)) : ℝ) : ℂ) x := fun x => by
    have := ((((hasDerivAt_id' x).const_mul w).cos.const_mul w).const_mul √2).ofReal_comp
    convert this using 2; ring
  have h := smooth_mem d1 d2 (by fun_prop) (by fun_prop) (by fun_prop) (by simp) (by
    have : Real.sin (w * 1) = 0 := by
      rw [mul_one, hw, mul_comm]; exact_mod_cast Real.sin_nat_mul_pi (n + 1)
    rw [this]; simp)
  refine (congrArg (fun v => (e n, v) ∈ A.graph) ?_).mpr h
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (ev n : ℂ) (e n), e_ae n,
    Lp.coeFn_neg (cls (fun x : ℝ => ((-(w ^ 2) * (√2 * Real.sin (w * x)) : ℝ) : ℂ)) (by fun_prop)),
    cls_ae (u := fun x : ℝ => ((-(w ^ 2) * (√2 * Real.sin (w * x)) : ℝ) : ℂ)) (by fun_prop)]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, Pi.neg_apply, h2, h4, smul_eq_mul, ev, ← hw]
  push_cast [hw]; ring

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  set w : ℝ := Real.pi * (n + 1) with hw
  have w0 : w ≠ 0 := by positivity
  have s1 : Real.sin w = 0 := by
    rw [hw, mul_comm]; exact_mod_cast Real.sin_nat_mul_pi (n + 1)
  have i : ⟪e n, e n⟫ = 1 := by
    have h : ⟪e n, e n⟫ = ∫ x in (0 : ℝ)..1, ((2 * Real.sin (w * x) ^ 2 : ℝ) : ℂ) := by
      rw [e, inner_cls, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [e_ae n] with x hx
      rw [show (cls _ _ : H) x = _ from hx, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← hw]
      linear_combination Real.sin (w * x) ^ 2 * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [h, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun y => Real.sin y ^ 2) w0, integral_sin_sq]
    simp only [mul_zero, mul_one, Real.sin_zero, s1, zero_mul, smul_eq_mul]
    norm_num
    field_simp
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e n)
  rw [i] at this
  have h2 : ‖e n‖ ^ 2 = 1 := by
    have h3 : ((‖e n‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact this.symm
    exact Complex.ofReal_injective h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- An eigenvector is a multiple of one of the `e_n`. -/
theorem eigen {z : ℂ} {u : H} (hu : u ≠ 0) (h : (u, z • u) ∈ A.graph) :
    ∃ n : ℕ, z = ev n ∧ ∃ c : ℂ, u = c • e n := by
  obtain ⟨F, g, G, q, p1, p2, h0, h1, eq⟩ := mem_A.1 h
  -- the eigenvalue is positive
  have un : 0 < ‖u‖ := norm_pos_iff.2 hu
  have gn : 0 < ‖g‖ := norm_pos_iff.2 fun h => hu (eq_zero_of_deriv p1 h0 h)
  have key := inner_deriv p1 p2 p1 h0 h1
  rw [← eq, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at key
  have zr : z = ((‖g‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : ℂ) := by
    have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast un.ne'
    have : conj z = ((‖g‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [eq_div_iff (pow_ne_zero 2 hn)]; exact key
    rw [← Complex.conj_conj z, this, Complex.conj_ofReal]
  obtain ⟨ω, ω0, hω⟩ : ∃ ω : ℝ, 0 < ω ∧ z = (ω : ℂ) ^ 2 :=
    ⟨√(‖g‖ ^ 2 / ‖u‖ ^ 2), Real.sqrt_pos.2 (by positivity), by
      rw [zr, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]⟩
  have ωc : (ω : ℂ) ≠ 0 := by exact_mod_cast ω0.ne'
  -- the two first-order equations
  have first : ∀ μ : ℂ, μ ^ 2 = -(ω : ℂ) ^ 2 → ∀ y ∈ closure (Ioo (0 : ℝ) 1),
      G y + μ * F y = G 0 * Complex.exp (μ * y) := fun μ hμ y hy => by
    have p := p2.add hU (p1.smul hU μ)
    have hq : q + μ • g = μ • (g + μ • u) := by
      have : q = (μ ^ 2) • u := by rw [hμ, neg_smul, ← hω, eq, neg_neg]
      rw [this]; module
    rw [hq] at p
    have := solve_ode' hU p mem0 hy
    simpa [h0] using this
  have sol : ∀ y ∈ closure (Ioo (0 : ℝ) 1), F y = G 0 / ω * (Real.sin (ω * y) : ℂ) := by
    intro y hy
    have a := first (I * ω) (by rw [mul_pow, Complex.I_sq]; ring) y hy
    have b := first (-(I * ω)) (by rw [neg_sq, mul_pow, Complex.I_sq]; ring) y hy
    have s := Complex.two_sin ((ω : ℂ) * y)
    rw [show -((ω : ℂ) * y) * I = -(I * ω) * y by ring,
      show (ω : ℂ) * y * I = I * ω * y by ring] at s
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff ωc]
    linear_combination (-I / 2) * a + (I / 2) * b - G 0 / 2 * s + F y * ω * Complex.I_sq
  have G0 : G 0 ≠ 0 := fun hG => hu (by
    refine Lp.ext ?_
    filter_upwards [p1.ae, Lp.coeFn_zero ℂ 2 ν, ae_restrict_mem measurableSet_Ioo] with t a b c
    rw [a, b, sol t (subset_closure c), hG]; simp)
  have sω : Real.sin ω = 0 := by
    have := sol 1 mem1
    rw [h1, mul_one] at this
    exact_mod_cast (mul_eq_zero.1 this.symm).resolve_left (div_ne_zero G0 ωc)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 sω
  have mp : 0 < m := by
    have : (0 : ℝ) < m := pos_of_mul_pos_left (hm ▸ ω0) Real.pi_pos.le
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n + 1 := ⟨(m - 1).toNat, by omega⟩
  have hω' : ω = Real.pi * (n + 1) := by rw [← hm, hn]; push_cast; ring
  refine ⟨n, by rw [hω, hω', ev]; push_cast; ring, G 0 / ω / (√2 : ℝ), Lp.ext ?_⟩
  filter_upwards [p1.ae, Lp.coeFn_smul (G 0 / ω / (√2 : ℝ)) (e n), e_ae n,
    ae_restrict_mem measurableSet_Ioo] with t a b c d
  have r2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  rw [a, b, Pi.smul_apply, c, sol t (subset_closure d), smul_eq_mul, ← hω', Complex.ofReal_mul,
    ← mul_assoc, div_mul_cancel₀ _ r2]

theorem ev_injective : Function.Injective ev := fun m n h => by
  have h1 : ((m : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 := mul_left_cancel₀ (by positivity) h
  have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
  exact_mod_cast add_right_cancel this

/-- `⟨e_n, A u⟩ = π²(n+1)² ⟨e_n, u⟩`. -/
theorem inner_e {u v : H} (h : (u, v) ∈ A.graph) (n : ℕ) : ⟪e n, v⟫ = ev n * ⟪e n, u⟫ := by
  obtain ⟨h1, h2⟩ := mem_graph.1 h
  obtain ⟨h3, h4⟩ := mem_graph.1 (e_mem n)
  have := A_symmetric.inner_eq ⟨_, h3⟩ ⟨_, h1⟩
  rw [h2, h4, inner_smul_left, Complex.conj_ofReal] at this
  exact this.symm

theorem e_orthonormal : Orthonormal ℂ e := by
  refine ⟨norm_e, fun m n hmn => ?_⟩
  have := inner_e (e_mem n) m
  rw [inner_smul_right] at this
  have h : ((ev n : ℂ) - ev m) * ⟪e m, e n⟫ = 0 := by linear_combination this
  refine (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun h => hmn ?_)
  exact (ev_injective (Complex.ofReal_injective h)).symm

/-- There is an orthonormal basis of eigenvectors, so nothing is perpendicular to all `e_n`. -/
theorem total {ι : Type*} {b : HilbertBasis ι ℂ H} {l : ι → ℝ} (hb : IsEigenbasis A b l) :
    (Submodule.span ℂ (range e))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  refine eq_of_coeff (b := b) fun i => ?_
  obtain ⟨n, -, c, h⟩ := eigen (b.orthonormal.ne_zero i) (mem_graph.2 (hb.1 i))
  rw [inner_zero_right, h, inner_smul_left,
    (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨n, rfl⟩), mul_zero]

theorem e_total : (Submodule.span ℂ (range e))ᗮ = ⊥ := by
  rcases (resolvent A A_selfAdjoint).2.1.1 ⟨0, A_bij, A_inv_compact⟩ with
    ⟨N, b, l, hb⟩ | ⟨b, l, hb⟩
  · exact total hb
  · exact total hb

/-- The orthonormal basis `e_1, e_2, …`. -/
def basis : HilbertBasis ℕ ℂ H := HilbertBasis.mkOfOrthogonalEqBot e_orthonormal e_total

theorem basis_apply (n : ℕ) : basis n = e n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

/-! ### Step 4: the inequality -/

theorem norm_sq_eq (f : H) : ‖f‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, ‖f x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at h
  have e : ∀ x, ⟪f x, f x⟫ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [e, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (h.trans (Complex.ofReal_pow _ _).symm).symm

theorem ev_zero : ev 0 = Real.pi ^ 2 := by simp [ev]

theorem inequality {F G : ℝ → ℂ} {u g h : H} (p1 : Prim (Ioo 0 1) F u g)
    (p2 : Prim (Ioo 0 1) G g h) (h0 : F 0 = 0) (h1 : F 1 = 0) :
    Real.pi ^ 2 * ‖u‖ ^ 2 ≤ ‖g‖ ^ 2 ∧
      (Real.pi ^ 2 * ‖u‖ ^ 2 = ‖g‖ ^ 2 ↔ ∃ c : ℂ, u = c • e 0) := by
  have mem : (u, -h) ∈ A.graph := mem_A.2 ⟨F, g, G, h, p1, p2, h0, h1, rfl⟩
  -- the two sums
  have s1 : HasSum (fun n => ‖⟪e n, u⟫‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [basis_apply] using basis.hasSum_norm_inner_sq u
  have s2 : HasSum (fun n => ev n * ‖⟪e n, u⟫‖ ^ 2) (‖g‖ ^ 2) := by
    have a := basis.hasSum_inner_mul_inner u (-h)
    have t : ⟪u, -h⟫ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm, inner_deriv p1 p2 p1 h0 h1, inner_self_eq_norm_sq_to_K]
      simp
    rw [t] at a
    refine Complex.hasSum_ofReal.1 (a.congr_fun fun n => ?_)
    rw [basis_apply, inner_e mem n, ← inner_conj_symm u (e n), Complex.ofReal_mul,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have s3 : HasSum (fun n => (ev n - Real.pi ^ 2) * ‖⟪e n, u⟫‖ ^ 2)
      (‖g‖ ^ 2 - Real.pi ^ 2 * ‖u‖ ^ 2) := by
    simpa only [sub_mul] using s2.sub (s1.mul_left (Real.pi ^ 2))
  have gap : ∀ n, 0 ≤ ev n - Real.pi ^ 2 := fun n => by
    have : (0 : ℝ) ≤ Real.pi ^ 2 * ((n : ℝ) ^ 2 + 2 * n) := by positivity
    unfold ev; linarith
  have nn : ∀ n, 0 ≤ (ev n - Real.pi ^ 2) * ‖⟪e n, u⟫‖ ^ 2 := fun n =>
    mul_nonneg (gap n) (by positivity)
  refine ⟨sub_nonneg.1 (s3.nonneg nn), fun eq => ⟨⟪e 0, u⟫, ?_⟩, ?_⟩
  · rw [eq, sub_self] at s3
    have z := (hasSum_zero_iff_of_nonneg nn).1 s3
    refine eq_of_coeff (b := basis) fun n => ?_
    rw [basis_apply, inner_smul_right]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [inner_self_eq_norm_sq_to_K, norm_e]; simp
    · rw [e_orthonormal.2 hn, mul_zero]
      have hz := congrFun z n
      have ne : ev n - Real.pi ^ 2 ≠ 0 := by
        rw [← ev_zero]; exact sub_ne_zero.2 (ev_injective.ne hn)
      simpa [ne] using hz
  · rintro ⟨c, rfl⟩
    have z : ∀ n, (ev n - Real.pi ^ 2) * ‖⟪e n, c • e 0⟫‖ ^ 2 = 0 := fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [ev_zero, sub_self, zero_mul]
      · rw [inner_smul_right, e_orthonormal.2 hn]; simp
    simp only [z] at s3
    linarith [s3.unique hasSum_zero]

/-- **x.ana.unbounded.string.solution.** The operator `A u = -u''` in `L²(0,1)`, whose graph is
described first, where `F`, `G` are the continuous functions of `u`, `u'` and `g = u'`, `h = u''`. -/
theorem string :
    (∀ u v : H, (u, v) ∈ A.graph ↔ ∃ F g G h, Prim (Ioo 0 1) F u g ∧ Prim (Ioo 0 1) G g h ∧
      F 0 = 0 ∧ F 1 = 0 ∧ v = -h) ∧
    -- (a)
    IsSelfAdjoint A ∧
    -- the inverse is defined on the whole space and compact
    (∃ h : Bij A 0, IsCompactOperator (res A 0 h)) ∧
    -- (b)
    (∃ b : HilbertBasis ℕ ℂ H,
      (∀ n, b n =ᵐ[ν] fun x => ((√2 * Real.sin (Real.pi * (n + 1) * x) : ℝ) : ℂ)) ∧
      ∀ (z : ℂ) (u : H), u ≠ 0 → ((u, z • u) ∈ A.graph ↔
        ∃ n : ℕ, z = Real.pi ^ 2 * ((n : ℂ) + 1) ^ 2 ∧ ∃ c : ℂ, u = c • b n)) ∧
    -- (c)
    ∀ (F G : ℝ → ℂ) (u g h : H), Prim (Ioo 0 1) F u g → Prim (Ioo 0 1) G g h → F 0 = 0 →
      F 1 = 0 →
      Real.pi ^ 2 * ∫ x in Ioo (0 : ℝ) 1, ‖u x‖ ^ 2 ≤ ∫ x in Ioo (0 : ℝ) 1, ‖g x‖ ^ 2 ∧
      (Real.pi ^ 2 * ∫ x in Ioo (0 : ℝ) 1, ‖u x‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, ‖g x‖ ^ 2 ↔
        ∃ c : ℂ, ∀ x ∈ Icc (0 : ℝ) 1, F x = c * Real.sin (Real.pi * x)) := by
  refine ⟨fun u v => mem_A, A_selfAdjoint, ⟨A_bij, A_inv_compact⟩,
    ⟨basis, fun n => by rw [basis_apply]; exact e_ae n, fun z u hu => ⟨fun h => ?_, ?_⟩⟩,
    fun F G u g h p1 p2 h0 h1 => ?_⟩
  · obtain ⟨n, hz, c, hc⟩ := eigen hu h
    exact ⟨n, by rw [hz, ev]; push_cast; ring, c, by rw [basis_apply]; exact hc⟩
  · rintro ⟨n, hz, c, rfl⟩
    have := A.graph.smul_mem c (e_mem n)
    rw [basis_apply]
    convert this using 1
    rw [Prod.smul_mk, smul_comm c, hz, ev]; push_cast; rfl
  · rw [← norm_sq_eq, ← norm_sq_eq]
    refine ⟨(inequality p1 p2 h0 h1).1, (inequality p1 p2 h0 h1).2.trans ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc⟩
      refine ⟨c * (√2 : ℝ), ?_⟩
      rw [← closure_unit]
      refine Measure.eqOn_of_ae_eq (μ := volume) ?_ p1.cont (by fun_prop)
        (closure_subset_closure_interior hU)
      rw [OpenInterval.restrict_closure hU]
      filter_upwards [p1.ae, hc ▸ Lp.coeFn_smul c (e 0), e_ae 0] with t a b d
      rw [← a, b, Pi.smul_apply, d]
      simp [mul_assoc]
    · rintro ⟨c, hc⟩
      refine ⟨c / (√2 : ℝ), Lp.ext ?_⟩
      filter_upwards [p1.ae, Lp.coeFn_smul (c / (√2 : ℝ)) (e 0), e_ae 0,
        ae_restrict_mem measurableSet_Ioo] with t a b d m
      have r2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
      rw [a, b, Pi.smul_apply, d, hc t (Ioo_subset_Icc_self m), smul_eq_mul, Complex.ofReal_mul,
        ← mul_assoc, div_mul_cancel₀ _ r2]
      simp

end Arche.Lessons.Unbounded.StringOperator
