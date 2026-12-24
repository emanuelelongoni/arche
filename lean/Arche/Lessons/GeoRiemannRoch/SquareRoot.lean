import Arche.Lessons.GeoRiemannRoch.GenusTwo

/-! The compact surface of `y² = F(x)`, for `geo.riemann-roch.eg-hyperelliptic`: the points over the
zeros of `F` and over `∞`, and the orders of `x`, `y` and `dx`. The surface is given by the
properties (a) and (b) in `geo.riemann-surfaces.algebraic`. -/

open Set Module Complex Filter Topology Polynomial
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.SquareRoot
open Shared Lift Mero Laurent Arche.Lessons.GeoRiemannRoch.Finite Spaces Canonical GenusTwo

/-- Near a double value of `u` there are two points with the same `u`. If `v ≠ 0` and `v²` is a
function of `u`, they have the same `v` too. -/
lemma two_sheets {u v : ℂ → ℂ} {p : ℂ} {F : ℂ → ℂ} (hu : AnalyticAt ℂ u p) (hv : AnalyticAt ℂ v p)
    (o : meromorphicOrderAt (fun z => u z + -u p) p = (2 : ℤ)) (v0 : v p ≠ 0)
    (eq : ∀ᶠ z in 𝓝[≠] p, v z ^ 2 = F (u z)) {U : Set ℂ} (hU : U ∈ 𝓝[≠] p)
    (inj : InjOn (fun z => (u z, v z)) U) : False := by
  have an : AnalyticAt ℂ (fun z => u z + -u p) p := hu.add analyticAt_const
  obtain ⟨g, hg, g0, e⟩ := (meromorphicOrderAt_eq_int_iff an.meromorphicAt).1 o
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (g p) (n := 2) (by norm_num)
  have k0 : k ≠ 0 := by rintro rfl; exact g0 (by rw [← hk]; norm_num)
  let r : ℂ → ℂ := fun z => k * (g z / g p) ^ (1/2 : ℂ)
  have one' : g p / g p = 1 := div_self g0
  have hr : AnalyticAt ℂ r p := analyticAt_const.mul ((hg.div analyticAt_const g0).cpow
    analyticAt_const (by change g p / g p ∈ slitPlane; rw [one']; exact one_mem_slitPlane))
  have rp : r p = k := by simp only [r, one', one_cpow, mul_one]
  have r2 : ∀ z, r z ^ 2 = g z := fun z => by
    have : ((g z / g p) ^ (1/2 : ℂ)) ^ 2 = g z / g p := by
      rw [← cpow_nat_mul]; norm_num
    simp only [r]; rw [mul_pow, this, hk]; field_simp
  let ψ : ℂ → ℂ := fun z => (z - p) * r z
  have hψ : AnalyticAt ℂ ψ p := (analyticAt_id.sub analyticAt_const).mul hr
  have d : HasStrictDerivAt ψ k p := by
    have h1 := hψ.hasStrictDerivAt
    have h2 : HasDerivAt ψ (1 * r p + (p - p) * deriv r p) p :=
      ((hasDerivAt_id p).sub_const p).mul hr.differentiableAt.hasDerivAt
    rw [h2.deriv, rp] at h1; simpa using h1
  have ψ0 : ψ p = 0 := by simp [ψ]
  let θ := d.localInverse ψ k p k0
  have right : ∀ᶠ t in 𝓝 (0:ℂ), ψ (θ t) = t := by
    have := d.eventually_right_inverse k0; rwa [ψ0] at this
  have lim : Tendsto θ (𝓝 0) (𝓝 p) := by
    have h := (d.to_localInverse k0).hasDerivAt.continuousAt
    have h2 : θ (ψ p) = p := (d.hasStrictFDerivAt_equiv k0).localInverse_apply_image
    rw [ψ0] at h h2
    have h : Tendsto θ (𝓝 0) (𝓝 (θ 0)) := h
    rwa [h2] at h
  have sq : ∀ᶠ z in 𝓝[≠] p, u z = u p + ψ z ^ 2 := by
    filter_upwards [e] with z hz
    have hz : u z + -u p = (z - p)^(2:ℤ) * g z := hz
    have : ψ z ^ 2 = (z - p)^(2:ℤ) * g z := by
      simp only [ψ]; rw [mul_pow, r2]; norm_cast
    rw [this, ← hz]; ring
  have near : ∀ᶠ z in 𝓝 p, ‖v z - v p‖ < ‖v p‖ := by
    have := (hv.continuousAt.sub continuousAt_const : ContinuousAt (fun z => v z - v p) p).norm
    exact this.eventually_lt continuousAt_const (by simpa using v0)
  have all : ∀ᶠ z in 𝓝 p, z ≠ p → z ∈ U ∧ v z ^ 2 = F (u z) ∧ u z = u p + ψ z ^ 2 := by
    have : ∀ᶠ z in 𝓝[≠] p, z ∈ U ∧ v z ^ 2 = F (u z) ∧ u z = u p + ψ z ^ 2 := by
      filter_upwards [hU, eq, sq] with z h1 h2 h3 using ⟨h1, h2, h3⟩
    exact eventually_nhdsWithin_iff.1 this
  have good := (lim.eventually (all.and near)).and right
  have neg : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℂ)).tendsto 0
  obtain ⟨t, ⟨⟨⟨a1, b1⟩, c1⟩, ⟨a2, b2⟩, c2⟩, t0⟩ :=
    (((good.and (neg.eventually good)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (0:ℂ))).exists
  have t0 : t ≠ 0 := t0
  have n1 : θ t ≠ p := fun h => t0 (by rw [← c1, h, ψ0])
  have n2 : θ (-t) ≠ p := fun h => t0 (by rw [← neg_eq_zero, ← c2, h, ψ0])
  obtain ⟨u1, w1, s1⟩ := a1 n1
  obtain ⟨u2, w2, s2⟩ := a2 n2
  rw [c1] at s1
  rw [c2, neg_sq, ← s1] at s2
  have vv : v (θ t) = v (θ (-t)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (w1.trans (by rw [w2, s2]) : v (θ t) ^ 2 = v (θ (-t)) ^ 2) with h | h
    · exact h
    · exfalso
      have : (2:ℂ) * v p = -((v (θ t) - v p) + (v (θ (-t)) - v p)) := by rw [h]; ring
      have h3 := norm_add_le (v (θ t) - v p) (v (θ (-t)) - v p)
      rw [← norm_neg, ← this, norm_mul] at h3; norm_num at h3; linarith
  have := inj u1 u2 (Prod.ext s2.symm vv)
  have : t = -t := c1.symm.trans ((congrArg ψ this).trans c2)
  exact t0 (self_eq_neg.1 this)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The value of a function at a point that is not a pole. -/
def val (f : Chart X → ℂ → ℂ) (p : X) : ℂ := f (ph p) (pt p)

/-- `X` with the functions `x`, `y` is the compact surface of `y² = F(x)`: up to finitely many points
the map `(x, y)` is a bijection from `X` onto the solutions, and `x` has the degree `2`. -/
structure Root (F : ℂ[X]) (x y : Chart X → ℂ → ℂ) : Prop where
  memx : x ∈ Mer X 0
  memy : y ∈ Mer X 0
  curve : ∃ (S : Set X) (T : Set (ℂ × ℂ)), S.Finite ∧ T.Finite ∧
    (∀ p ∉ S, 0 ≤ ord x p ∧ 0 ≤ ord y p) ∧
    BijOn (fun p => (val x p, val y p)) Sᶜ ({q | q.2 ^ 2 = F.eval q.1} \ T)
  two : GenusTwo.degree x = 2

variable [IsManifold 𝓘(ℂ) 1 X]

/-- The value can be read in every chart. -/
lemma val_chart {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target)
    (h : 0 ≤ ord f (e.1.symm z)) : val f (e.1.symm z) = f e z := by
  have o := ph_ov hz
  have a := mer_an hf hz h
  have b := mer_an hf (pt_mem (e.1.symm z)) (by rwa [pt_symm])
  have l1 : Tendsto (f e) (𝓝[≠] z) (𝓝 (f e z)) := a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l2 := (b.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp (tr_punct o)
  refine tendsto_nhds_unique (l2.congr' ?_) l1
  filter_upwards [hf.1.2 e _ z o] with w hw
  rw [hw, zpow_zero, one_mul]; rfl

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Near a point, but not at it, one is outside a finite set. -/
lemma avoid {S : Set X} (hS : S.Finite) (p : X) :
    ∀ᶠ z in 𝓝[≠] (pt p), z ∈ (ph p).1.target ∧ (ph p).1.symm z ∉ S := by
  have c : Tendsto (ph p).1.symm (𝓝 (pt p)) (𝓝 p) := by
    have := (ph p).1.continuousAt_symm (pt_mem p); rwa [ContinuousAt, pt_symm] at this
  have h1 : ∀ᶠ q in 𝓝 p, q ∉ S \ {p} := (hS.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [(c.eventually h1).filter_mono nhdsWithin_le_nhds, target_near (pt_mem p),
    self_mem_nhdsWithin] with z h2 h3 h4
  refine ⟨h3, fun h => h2 ⟨h, fun k => h4 ?_⟩⟩
  have k : (ph p).1.symm z = p := k
  change z = pt p
  rw [← (ph p).1.right_inv h3, k]

variable {F : ℂ[X]} {x y : Chart X → ℂ → ℂ}

/-- The equation holds near each point. -/
lemma Root.equation (R : Root F x y) (p : X) : ∃ U ∈ 𝓝[≠] (pt p),
    (∀ z ∈ U, y (ph p) z ^ 2 = F.eval (x (ph p) z)) ∧
    InjOn (fun z => (x (ph p) z, y (ph p) z)) U := by
  obtain ⟨S, T, hS, -, reg, bij⟩ := R.curve
  have v : ∀ z ∈ (ph p).1.target, (ph p).1.symm z ∉ S →
      val x ((ph p).1.symm z) = x (ph p) z ∧ val y ((ph p).1.symm z) = y (ph p) z :=
    fun z h1 h2 => ⟨val_chart R.memx h1 (reg _ h2).1, val_chart R.memy h1 (reg _ h2).2⟩
  refine ⟨_, avoid hS p, fun z ⟨h1, h2⟩ => ?_, fun z ⟨h1, h2⟩ w ⟨h3, h4⟩ e => ?_⟩
  · obtain ⟨a, b⟩ := v z h1 h2
    rw [← a, ← b]; exact (bij.mapsTo h2).1
  · obtain ⟨a, b⟩ := v z h1 h2
    obtain ⟨c, d⟩ := v w h3 h4
    have e : (x (ph p) z, y (ph p) z) = (x (ph p) w, y (ph p) w) := e
    rw [← a, ← b, ← c, ← d] at e
    exact (ph p).1.symm.injOn h1 h3 (bij.injOn h2 h4 e)

lemma Root.nc (R : Root F x y) : x ∉ Submodule.span ℂ {one} := fun k => by
  have := R.two
  rw [degree_const k] at this; omega

/-- Twice the order of `y` is the sum of the orders of `x - a` over the zeros `a` of `F`. -/
lemma Root.sum (R : Root F x y) (F0 : F ≠ 0) (nd : F.roots.Nodup) : y ≠ 0 ∧ ∀ p,
    2 * dv y p = ∑ a ∈ F.roots.toFinset, dv (minus x a) p := by
  have fac : ∀ b, F.eval b = F.leadingCoeff * ∏ a ∈ F.roots.toFinset, (b + -a) := fun b => by
    have := (IsAlgClosed.splits F).eq_prod_roots
    conv_lhs => rw [this]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Multiset.count_eq_one_of_mem nd (Multiset.mem_toFinset.1 ha)]
    simp [sub_eq_add_neg]
  have m : ∀ (p : X) (a : ℂ), MeromorphicAt (fun z => x (ph p) z + -a) (pt p) := fun p a =>
    (R.memx.1.1 _ _ (pt_mem p)).add (MeromorphicAt.const _ _)
  have key : ∀ p, 2 * ord y p = ((∑ a ∈ F.roots.toFinset, dv (minus x a) p : ℤ) : WithTop ℤ) := by
    intro p
    obtain ⟨U, hU, h, -⟩ := R.equation p
    have e : (fun z => y (ph p) z ^ 2) =ᶠ[𝓝[≠] (pt p)]
        fun z => F.leadingCoeff * ∏ a ∈ F.roots.toFinset, (x (ph p) z + -a) := by
      filter_upwards [hU] with z hz; rw [h z hz, fac]
    have := meromorphicOrderAt_congr e
    rw [show (fun z => y (ph p) z ^ 2) = y (ph p) ^ 2 from rfl,
      meromorphicOrderAt_pow (R.memy.1.1 _ _ (pt_mem p)),
      show (fun z => F.leadingCoeff * ∏ a ∈ F.roots.toFinset, (x (ph p) z + -a)) =
        (fun _ => F.leadingCoeff) * fun z => ∏ a ∈ F.roots.toFinset, (x (ph p) z + -a) from rfl,
      meromorphicOrderAt_mul_of_ne_zero analyticAt_const (leadingCoeff_ne_zero.2 F0)] at this
    have pr := meromorphicOrderAt_prod (s := F.roots.toFinset)
      (f := fun a z => x (ph p) z + -a) (x := pt p) (fun a _ => m p a)
    rw [show (fun z => ∏ a ∈ F.roots.toFinset, (x (ph p) z + -a)) =
      ∏ a ∈ F.roots.toFinset, fun z => x (ph p) z + -a by ext z; simp, pr] at this
    refine Eq.trans (by exact_mod_cast this) ?_
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← meromorphicOrderAt_congr (minus_near x a p)]
    exact dv_spec (minus_mem R.memx a) (minus_poles R.memx R.nc a).1 p
  obtain ⟨p₀⟩ := (inferInstance : Nonempty X)
  have y0 : y ≠ 0 := by
    rintro rfl
    have := key p₀
    rw [ord_zero] at this
    exact absurd this (by rw [show (2 : WithTop ℤ) * ⊤ = ⊤ from rfl]; exact WithTop.top_ne_coe)
  refine ⟨y0, fun p => ?_⟩
  have := key p
  rw [dv_spec R.memy y0] at this
  exact WithTop.coe_injective ((by push_cast; rfl : _ = _).trans this)

end Arche.Lessons.GeoRiemannRoch.SquareRoot
