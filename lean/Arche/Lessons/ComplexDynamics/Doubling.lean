import Arche.Lessons.Elliptic.Equation
import Arche.Lessons.Elliptic.Shared

/-! Facts on the function `℘` of Weierstrass that the doubling map needs: it takes every value, its
second derivative, simple roots of the cubic, and the duplication formula. -/

open PeriodPair Filter Set
open scoped Topology Nat
noncomputable section
namespace Arche.Lessons.ComplexDynamics.Doubling
variable (L : PeriodPair)

/-! ### Elliptic functions with removable singularities -/

/-- An entire doubly periodic function is bounded, and so constant. -/
lemma noPoles (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (per : ∀ z, ∀ w ∈ L.lattice, f (z+w) = f z) (z : ℂ) : f z = f 0 :=
  hf.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous per).isBounded z 0

/-- Liouville's theorem for a doubly periodic function whose singularities are all removable. -/
lemma removable (f : ℂ → ℂ) (per : ∀ z, ∀ w ∈ L.lattice, f (z+w) = f z)
    (h : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g) :
    ∃ C, ∀ z g, AnalyticAt ℂ g z → f =ᶠ[𝓝[≠] z] g → g z = C := by
  let F := fun z => limUnder (𝓝[≠] z) f
  have lim {z : ℂ} {g : ℂ → ℂ} (a : AnalyticAt ℂ g z) (e : f =ᶠ[𝓝[≠] z] g) :
      Tendsto f (𝓝[≠] z) (𝓝 (g z)) :=
    (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' e.symm
  have val {z : ℂ} {g : ℂ → ℂ} (a : AnalyticAt ℂ g z) (e : f =ᶠ[𝓝[≠] z] g) : F z = g z :=
    (lim a e).limUnder_eq
  have dF : Differentiable ℂ F := by
    intro z
    obtain ⟨g, a, e⟩ := h z
    refine (a.congr ?_).differentiableAt
    have e' : ∀ᶠ w in 𝓝[≠] z, g w = F w := by
      filter_upwards [eventually_eventually_nhdsWithin.mpr e, self_mem_nhdsWithin,
        nhdsWithin_le_nhds a.eventually_analyticAt] with w hw ne aw
      rw [mem_compl_iff, mem_singleton_iff] at ne
      rw [isOpen_compl_singleton.nhdsWithin_eq (show w ∈ ({z}ᶜ : Set ℂ) from ne)] at hw
      exact (val aw (nhdsWithin_le_nhds hw)).symm
    rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
    exact ⟨e', by simpa using (val a e).symm⟩
  have pF (z w : ℂ) (hw : w ∈ L.lattice) : F (z+w) = F z := by
    obtain ⟨g, a, e⟩ := h z
    obtain ⟨k, b, e'⟩ := h (z+w)
    rw [val a e, val b e']
    have s : Tendsto (fun x => x+w) (𝓝[≠] z) (𝓝[≠] (z+w)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx hy => hx (add_right_cancel hy))
    refine tendsto_nhds_unique (((lim b e').comp s).congr fun x => per x w hw) (lim a e)
  exact ⟨F 0, fun z g a e => (val a e).symm.trans (noPoles L F dF pF z)⟩

lemma off {z : ℂ} (hz : z ∉ L.lattice) : ∀ᶠ w in 𝓝 z, w ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds hz

lemma pole_unbounded {z : ℂ} (hz : z ∈ L.lattice) :
    Tendsto (fun w => ‖℘[L] w‖) (𝓝[≠] z) atTop := by
  have := tendsto_cobounded_of_meromorphicOrderAt_neg (f := ℘[L]) (x := z) (by
    rw [L.order_weierstrassP z hz]; decide)
  exact tendsto_norm_atTop_iff_cobounded.mpr this

/-- `℘` takes every value: otherwise `1 / (℘ - c)` would be entire, elliptic and zero at `0`. -/
lemma surjective (c : ℂ) : ∃ u, u ∉ L.lattice ∧ ℘[L] u = c := by
  by_contra! no
  classical
  let k := fun u => if u ∈ L.lattice then 0 else (℘[L] u - c)⁻¹
  have reg (u : ℂ) (hu : u ∉ L.lattice) : AnalyticAt ℂ k u := by
    refine (((L.analyticOnNhd_weierstrassP u hu).sub analyticAt_const).inv
      (sub_ne_zero.mpr (no u hu))).congr ?_
    filter_upwards [off L hu] with w hw
    simp [k, hw]
  have near (u : ℂ) (hu : u ∈ L.lattice) : ∀ᶠ w in 𝓝[≠] u, w ∉ L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds u),
      self_mem_nhdsWithin] with w h1 h2 h3
    exact h1 ⟨h3, h2⟩
  have all (u : ℂ) : AnalyticAt ℂ k u := by
    by_cases hu : u ∈ L.lattice
    · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        ((near u hu).mono fun w hw => (reg w hw).differentiableAt) ?_
      rw [continuousAt_iff_punctured_nhds, show k u = 0 by simp [k, hu]]
      have t : Tendsto (fun w => ℘[L] w - c) (𝓝[≠] u) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun w => norm_sub_norm_le (℘[L] w) c)
          (tendsto_atTop_add_const_right _ _ (pole_unbounded L hu))
      exact (tendsto_inv₀_cobounded.comp t).congr' ((near u hu).mono fun w hw => by simp [k, hw])
    · exact reg u hu
  have const := noPoles L k (fun u => (all u).differentiableAt) (fun z w hw => by
    have e : z+w ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hw
    have p : ℘[L] (z+w) = ℘[L] z := L.weierstrassP_add_coe z ⟨w, hw⟩
    simp only [k, e, p])
  have h1 := const (L.ω₁/2)
  have hn := L.ω₁_div_two_notMem_lattice
  simp only [k, hn, zero_mem, ite_true, ite_false] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (no _ hn)) h1

/-! ### The second derivative and the roots of the cubic -/

lemma preconnected : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (Set.countable_coe_iff.mp (inferInstanceAs (Countable L.lattice)))).isPreconnected

/-- `℘'' = 6 ℘ ^ 2 - g₂ / 2`, by differentiating the cubic equation. -/
lemma second {z : ℂ} (hz : z ∉ L.lattice) : deriv ℘'[L] z = 6*℘[L] z^2 - L.g₂/2 := by
  have aP := L.analyticOnNhd_weierstrassP
  have aD := L.analyticOnNhd_derivWeierstrassP
  have key : ∀ w ∈ (L.lattice : Set ℂ)ᶜ,
      ℘'[L] w * (2*deriv ℘'[L] w - 12*℘[L] w^2 + L.g₂) = 0 := by
    intro w hw
    have dP : HasDerivAt ℘[L] (℘'[L] w) w := by
      rw [← L.deriv_weierstrassP]; exact (aP w hw).differentiableAt.hasDerivAt
    have dD := (aD w hw).differentiableAt.hasDerivAt
    have e : (fun w => ℘'[L] w^2) =ᶠ[𝓝 w] fun w => 4*℘[L] w^3 - L.g₂*℘[L] w - L.g₃ :=
      (off L hw).mono fun x hx => Elliptic.Equation.cubic L hx
    have h1 := (dD.fun_pow 2).unique
      ((((dP.fun_pow 3).const_mul 4).sub (dP.const_mul L.g₂)).sub_const L.g₃ |>.congr_of_eventuallyEq e)
    norm_num at h1
    linear_combination h1
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero aD
    (fun w hw => ((analyticAt_const.mul (aD w hw).deriv).sub
      (analyticAt_const.mul ((aP w hw).pow 2))).add analyticAt_const) key (preconnected L) with h | h
  · exfalso
    have t := L.meromorphicOrderAt_derivWeierstrassP (zero_mem L.lattice)
    have near : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with w h1 h2 h3
      exact h1 ⟨h3, h2⟩
    rw [meromorphicOrderAt_eq_top_iff.mpr (near.mono fun w hw => by simp [h w hw])] at t
    exact absurd t (by decide)
  · have h1 : 2*deriv ℘'[L] z - 12*℘[L] z^2 + L.g₂ = 0 := h z hz
    linear_combination h1/2

/-- The roots of `4 x ^ 3 - g₂ x - g₃` are simple. At a double root `e = ℘ u` the order of
`(℘ - e)' ^ 2 = 4 (℘ - e) ^ 2 (℘ + 2 e)` at `u` would be too small. -/
lemma simple_root {e : ℂ} (h : 4*e^3 - L.g₂*e - L.g₃ = 0) : 12*e^2 - L.g₂ ≠ 0 := by
  intro h'
  obtain ⟨u, hu, rfl⟩ := surjective L e
  set e := ℘[L] u
  have aP := L.analyticOnNhd_weierstrassP u hu
  let g := fun w => ℘[L] w - e
  have ag : AnalyticAt ℂ g u := aP.sub analyticAt_const
  have dg : deriv g = ℘'[L] := by
    funext w
    simp only [g, deriv_sub_const_fun, L.deriv_weierstrassP]
  let q := fun w => 4*(℘[L] w + 2*e)
  have aq : AnalyticAt ℂ q u := analyticAt_const.mul (aP.add analyticAt_const)
  have eq : (deriv g)^2 =ᶠ[𝓝 u] g^2 * q := by
    filter_upwards [off L hu] with w hw
    simp only [Pi.pow_apply, Pi.mul_apply, dg, g, q]
    linear_combination Elliptic.Equation.cubic L hw + h + (℘[L] w - e)*h'
  have ord := analyticOrderAt_congr eq
  rw [analyticOrderAt_pow ag.deriv, analyticOrderAt_mul (ag.pow 2) aq,
    analyticOrderAt_pow ag] at ord
  have o1 : analyticOrderAt (deriv g) u + 1 = analyticOrderAt g u := by
    have := aP.analyticOrderAt_deriv_add_one
    rwa [dg, ← L.deriv_weierstrassP]
  have fin : analyticOrderAt g u ≠ ⊤ := by
    intro top
    have z : EqOn (fun w => ℘[L] w - e) 0 (L.lattice : Set ℂ)ᶜ :=
      (L.analyticOnNhd_weierstrassP.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (preconnected L) hu (analyticOrderAt_eq_top.mp top)
    obtain ⟨w, hw, he⟩ := surjective L (e+1)
    have := z hw
    simp [he] at this
  have fin' : analyticOrderAt (deriv g) u ≠ ⊤ := fun t => fin (by rw [← o1, t, top_add])
  rw [← o1] at ord
  lift analyticOrderAt (deriv g) u to ℕ using fin' with m
  have le : (2:ℕ) • ((m:ℕ∞)+1) ≤ (2:ℕ) • (m:ℕ∞) := by rw [ord]; exact le_self_add
  simp only [two_nsmul] at le
  have : m+1+(m+1) ≤ m+m := by exact_mod_cast le
  omega

/-! ### The duplication formula -/

lemma taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) : ∃ g, AnalyticAt ℂ g 0 ∧
    ∀ u, f u = ∑ i ∈ Finset.range n, iteratedDeriv i f 0 / i ! * u^i + u^n * g u := by
  have hp := hf.hasFPowerSeriesAt
  refine ⟨(Function.swap dslope 0)^[n] f, hf.iterate_dslope 0 n, fun u => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have q := hp.has_fpower_series_iterate_dslope_fslope n
    have c := q.coeff_zero ![]
    have c0 : (Function.swap dslope 0)^[n] f 0 = iteratedDeriv n f 0 / n ! := by
      have := FormalMultilinearSeries.coeff_iterate_fslope (p := FormalMultilinearSeries.ofScalars ℂ
        (fun n => iteratedDeriv n f 0 / n !)) n 0
      rw [← c, Subsingleton.elim (![] : Fin 0 → ℂ) 1]
      exact this.trans (by rw [zero_add, FormalMultilinearSeries.coeff_ofScalars])
    have s := sub_smul_dslope ((Function.swap dslope 0)^[n] f) 0 u
    rw [Function.iterate_succ_apply', Finset.sum_range_succ, ih]
    rw [c0, sub_zero, smul_eq_mul] at s
    change _ = _ + u^(n+1) * dslope ((Function.swap dslope 0)^[n] f) 0 u
    rw [pow_succ]
    linear_combination -u^n * s

lemma comp {g f : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => g (f u)) x := hg.comp hf

/-- The difference of the two sides of the duplication formula, without denominators. -/
def gap (u : ℂ) : ℂ :=
  ℘[L] (u+u) * ℘'[L] u^2 - ((℘[L] u^2 + L.g₂/4)^2 + 2*L.g₃*℘[L] u)

lemma gap_periodic (z w : ℂ) (hw : w ∈ L.lattice) : gap L (z+w) = gap L z := by
  have p (x : ℂ) : ℘[L] (x+w) = ℘[L] x := L.weierstrassP_add_coe x ⟨w, hw⟩
  have d (x : ℂ) : ℘'[L] (x+w) = ℘'[L] x := L.derivWeierstrassP_add_coe x ⟨w, hw⟩
  unfold gap
  rw [show z+w+(z+w) = z+z+w+w by ring, p, p, p, d]

/-- The regular part of the gap at the origin, for `℘ = 1/u² + a u² + b u⁴ + u⁶ T` with
`Q u = T (2 u)` and `S = T'`. -/
def rest (a b : ℂ) (T Q S : ℂ → ℂ) (u : ℂ) : ℂ :=
  let r := a + b*u^2 + u^4*T u
  let s := 2*a + 4*b*u^2 + 6*u^4*T u + u^5*S u
  let q := 4*a + 16*b*u^2 + 64*u^4*Q u
  256*Q u - 10*T u - u*S u - 56*b*(u^2*r) + s^2/4 - 4*q*s + u^4*q*s^2 - (2*r+5*a)^2 - 2*r^2
    - 2*(2*r+5*a)*r^2*u^4 - r^4*u^8

lemma rest_analytic (a b : ℂ) {T Q S : ℂ → ℂ} (hT : AnalyticAt ℂ T 0) (hQ : AnalyticAt ℂ Q 0)
    (hS : AnalyticAt ℂ S 0) : AnalyticAt ℂ (rest a b T Q S) 0 := by
  change AnalyticAt ℂ (fun u => rest a b T Q S u) 0
  simp only [rest]
  fun_prop

/-- At the origin all negative powers cancel. -/
lemma gap_zero : ∃ g, AnalyticAt ℂ g 0 ∧ gap L =ᶠ[𝓝[≠] 0] g := by
  let a := L.g₂/20
  let b := L.g₃/28
  obtain ⟨T, aT, hT⟩ := taylor (L.analyticAt_weierstrassPExcept 0) 6
  have hp (u : ℂ) : ℘[L - (0:ℂ)] u = a*u^2 + b*u^4 + u^6*T u := by
    rw [hT u]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Elliptic.Expansion.coefficients]
    rw [Elliptic.Expansion.odd_sum L (1+2) (by decide), Elliptic.Expansion.odd_sum L (3+2) (by decide),
      Elliptic.Expansion.odd_sum L (5+2) (by decide)]
    simp only [a, b, PeriodPair.g₂, PeriodPair.g₃]
    norm_num [Nat.factorial]
    ring
  have hd : ∀ᶠ u in 𝓝 (0:ℂ), ℘'[L - (0:ℂ)] u =
      2*a*u + 4*b*u^3 + 6*u^5*T u + u^6*deriv T u := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0, aT.eventually_analyticAt]
      with u hu au
    rw [← L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hu,
      show ℘[L - (0:ℂ)] = fun u => a*u^2 + b*u^4 + u^6*T u from funext hp]
    have h := ((((hasDerivAt_pow 2 u).const_mul a).add ((hasDerivAt_pow 4 u).const_mul b)).add
      ((hasDerivAt_pow 6 u).mul au.differentiableAt.hasDerivAt))
    refine h.deriv.trans ?_
    norm_num
    ring
  have aT2 : AnalyticAt ℂ (fun u => T (2*u)) 0 :=
    comp (g := T) (f := fun u => 2*u) (by simpa using aT) (by fun_prop)
  refine ⟨rest a b T (fun u => T (2*u)) (deriv T), rest_analytic a b aT aT2 aT.deriv, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hd, self_mem_nhdsWithin] with u hu ne
    have ne : u ≠ 0 := ne
    have e1 (x : ℂ) : ℘[L] x = ℘[L - (0:ℂ)] x + 1/x^2 := by
      simpa using (L.weierstrassPExcept_add 0 x).symm
    have e2 : ℘'[L] u = ℘'[L - (0:ℂ)] u - 2/u^3 := by
      simpa using (L.derivWeierstrassPExcept_sub 0 u).symm
    have g2 : L.g₂ = 20*a := by simp only [a]; ring
    have g3 : L.g₃ = 28*b := by simp only [b]; ring
    unfold gap
    rw [e1 (u+u), e1 u, e2, hu, hp, hp, g2, g3, ← two_mul]
    simp only [rest]
    field_simp
    ring

lemma half_analytic {p s f : ℂ → ℂ} {z : ℂ} (c d : ℂ) (hp : AnalyticAt ℂ p z)
    (hs : AnalyticAt ℂ s z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun u => (p u*(u-z)^2 + 1/4)*s u^2 - ((f u^2 + c)^2 + d*f u)) z := by
  fun_prop

/-- At a half period `η` the double pole meets a double zero. -/
lemma gap_half {z : ℂ} (hz : z ∉ L.lattice) (h2 : z+z ∈ L.lattice) :
    ∃ g, AnalyticAt ℂ g z ∧ gap L =ᶠ[𝓝[≠] z] g ∧ g z = 0 := by
  obtain ⟨h0, hc⟩ := Elliptic.Equation.root L hz h2
  have aP := L.analyticOnNhd_weierstrassP z hz
  have aD := L.analyticOnNhd_derivWeierstrassP z hz
  let s := dslope ℘'[L] z
  have as : AnalyticAt ℂ s z := aD.dslope z
  have ap : AnalyticAt ℂ (fun u => ℘[L - (0:ℂ)] (2*(u-z))) z :=
    comp (g := ℘[L - (0:ℂ)]) (f := fun u => 2*(u-z))
      (by simpa using L.analyticAt_weierstrassPExcept 0) (by fun_prop)
  refine ⟨fun u => (℘[L - (0:ℂ)] (2*(u-z))*(u-z)^2 + 1/4)*s u^2 -
    ((℘[L] u^2 + L.g₂/4)^2 + 2*L.g₃*℘[L] u), half_analytic _ _ ap as aP, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with u ne
    have ne : u - z ≠ 0 := sub_ne_zero.mpr ne
    have e1 : ℘[L] (u+u) = ℘[L - (0:ℂ)] (2*(u-z)) + 1/(2*(u-z))^2 := by
      have := L.weierstrassP_add_coe (2*(u-z)) ⟨_, h2⟩
      rw [show 2*(u-z) + (z+z) = u+u by ring] at this
      rw [this]
      simpa using (L.weierstrassPExcept_add 0 (2*(u-z))).symm
    have e2 : ℘'[L] u = (u-z)*s u := by
      have := sub_smul_dslope ℘'[L] z u
      rw [h0, sub_zero, smul_eq_mul] at this
      exact this.symm
    unfold gap
    rw [e1, e2]
    field_simp
    ring
  · have : s z = 6*℘[L] z^2 - L.g₂/2 := by rw [← second L hz]; exact dslope_same _ _
    simp only [this, sub_self]
    linear_combination 2*℘[L] z*hc

/-- The duplication formula, multiplied by the square of `℘'`. -/
theorem duplication {u : ℂ} (hu : u ∉ L.lattice) (h2 : u+u ∉ L.lattice) :
    ℘[L] (u+u) * ℘'[L] u^2 = (℘[L] u^2 + L.g₂/4)^2 + 2*L.g₃*℘[L] u := by
  have reg {z : ℂ} (hz : z ∉ L.lattice) (h : z+z ∉ L.lattice) : AnalyticAt ℂ (gap L) z := by
    have a1 := L.analyticOnNhd_weierstrassP z hz
    have a2 := L.analyticOnNhd_derivWeierstrassP z hz
    have a3 : AnalyticAt ℂ (fun u => ℘[L] (u+u)) z :=
      comp (g := ℘[L]) (f := fun u => u+u) (L.analyticOnNhd_weierstrassP _ h)
        (by fun_prop)
    exact (a3.mul (a2.pow 2)).sub ((((a1.pow 2).add analyticAt_const).pow 2).add
      (analyticAt_const.mul a1))
  obtain ⟨C, hC⟩ := removable L (gap L) (gap_periodic L) fun z => by
    by_cases hz : z ∈ L.lattice
    · obtain ⟨g, ag, e⟩ := gap_zero L
      refine ⟨fun u => g (u-z), comp (g := g) (f := fun u => u-z) (by simpa using ag)
        (by fun_prop), ?_⟩
      have s : Tendsto (fun x => x-z) (𝓝[≠] z) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.sub continuous_const).tendsto' z 0 (sub_self z)).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun x hx => sub_ne_zero.mpr hx)
      filter_upwards [s.eventually e] with x hx
      rw [← hx, ← gap_periodic L (x-z) z hz, sub_add_cancel]
    · by_cases h : z+z ∈ L.lattice
      · obtain ⟨g, ag, e, -⟩ := gap_half L hz h
        exact ⟨g, ag, e⟩
      · exact ⟨_, reg hz h, .rfl⟩
  obtain ⟨g, ag, e, g0⟩ := gap_half L L.ω₁_div_two_notMem_lattice
    (by rw [add_halves]; exact L.ω₁_mem_lattice)
  have zero := (hC u _ (reg hu h2) .rfl).trans ((hC _ g ag e).symm.trans g0)
  exact sub_eq_zero.mp zero

end Arche.Lessons.ComplexDynamics.Doubling
