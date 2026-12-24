import Mathlib
import Arche.Lessons.Elliptic.Expansion
import Arche.Lessons.Elliptic.OrderTwo

/-!
`ana.elliptic.equation`: the differential equation of `℘` and the three roots. In Mathlib
`L.g₂ = 60 G₄` and `L.g₃ = 140 G₆`. The expansion of Step 1 is in the file `Expansion`.
-/

open Filter Set Topology PeriodPair
noncomputable section
namespace Arche.Lessons.Elliptic.Equation
open ResidueSum CountValues OrderTwo Expansion

variable (L : PeriodPair) {z : ℂ}

open Classical in
/-- The function `℘'² - 4℘³ + 60G₄℘`, with the value `-140G₆` at the lattice points. -/
def D (z : ℂ) : ℂ :=
  if z ∈ L.lattice then -(140 * L.G 6) else ℘'[L] z ^ 2 - 4 * ℘[L] z ^ 3 + 60 * L.G 4 * ℘[L] z

/-- Step 2 near `0`: by the expansions of `℘` and `℘'` the principal parts cancel, and the function
is `-140G₆` plus a function that vanishes at `0`. -/
lemma cancelled : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
    D L z = -(140 * L.G 6) + z^2 * k z := by
  obtain ⟨r, ar, er⟩ := remainder L
  -- the differentiated expansion
  have ed : ∀ᶠ z in 𝓝[≠] (0:ℂ), ℘'[L] z =
      -2/z^3 + 6 * L.G 4 * z + 20 * L.G 6 * z^3 + z^5 * (6 * r z + z * deriv r z) := by
    have e := (eventually_nhdsWithin_iff.mp er).eventually_nhds.filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [e, self_mem_nhdsWithin,
      ar.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz (z0 : z ≠ 0) az
    have loc : ℘[L] =ᶠ[𝓝 z] fun w => 1/w^2 + 3*L.G 4*w^2 + 5*L.G 6*w^4 + w^6 * r w := by
      filter_upwards [hz, isOpen_ne.mem_nhds z0] with w hw hw0
      exact hw hw0
    rw [← L.deriv_weierstrassP, loc.deriv_eq]
    have d1 : HasDerivAt (fun w : ℂ => 1/w^2) (-2/z^3) z := by
      convert ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 z0)) using 1
      · ext w; simp
      · field_simp
        norm_num
    have d2 := (hasDerivAt_pow 2 z).const_mul (3 * L.G 4)
    have d3 := (hasDerivAt_pow 4 z).const_mul (5 * L.G 6)
    have d4 := (hasDerivAt_pow 6 z).mul az.differentiableAt.hasDerivAt
    refine (((d1.add d2).add d3).add d4).deriv.trans ?_
    push_cast
    ring
  let p := fun z => 3 * L.G 4 + 5 * L.G 6 * z^2 + z^4 * r z
  let s := fun z => 6 * r z + z * deriv r z
  let q := fun z => 6 * L.G 4 + 20 * L.G 6 * z^2 + z^4 * s z
  have as : AnalyticAt ℂ s 0 := by
    have := ar.deriv
    fun_prop
  refine ⟨fun z => -4 * s z - 12 * r z + q z^2 - 12 * p z^2 - 4 * z^4 * p z^3 + 60 * L.G 4 * p z,
    by fun_prop, ?_⟩
  have off : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  have main := eventually_nhdsWithin_iff.mp (er.and (ed.and off))
  filter_upwards [main] with z hz
  by_cases z0 : z = 0
  · simp [D, z0]
  obtain ⟨e1, e2, hl⟩ := hz z0
  have nl : z ∉ L.lattice := fun h => hl ⟨h, z0⟩
  simp only [D, ite_eq_right nl]
  rw [e1, e2]
  simp only [p, q, s]
  field_simp
  ring

/-- The function has the periods of the lattice. -/
lemma D_periodic (z : ℂ) (w : ℂ) (hw : w ∈ L.lattice) : D L (z+w) = D L z := by
  have h1 : z + w ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hw
  have h2 := L.weierstrassP_add_coe z ⟨w, hw⟩
  have h3 := L.derivWeierstrassP_add_coe z ⟨w, hw⟩
  dsimp only at h2 h3
  by_cases k : z ∈ L.lattice
  · simp only [D, ite_eq_left k, ite_eq_left (h1.mpr k)]
  · simp only [D, ite_eq_right k, ite_eq_right (mt h1.mp k), h2, h3]

/-- It has no poles. -/
lemma D_analytic (z : ℂ) : AnalyticAt ℂ (D L) z := by
  by_cases h : z ∈ L.lattice
  · obtain ⟨k, ak, e⟩ := cancelled L
    have a0 : AnalyticAt ℂ (D L) 0 :=
      (analyticAt_const.add ((analyticAt_id.pow 2).mul ak)).congr (e.mono fun _ h => h.symm)
    have := a0.comp_of_eq (f := fun y => y - z) (x := z) (by fun_prop) (sub_self z)
    refine this.congr (.of_forall fun y => ?_)
    have := D_periodic L (y - z) z h
    rw [sub_add_cancel] at this
    exact this.symm
  · have h1 := L.analyticOnNhd_weierstrassP z h
    have h2 := L.analyticOnNhd_derivWeierstrassP z h
    have : AnalyticAt ℂ (fun z => ℘'[L] z^2 - 4 * ℘[L] z^3 + 60 * L.G 4 * ℘[L] z) z := by fun_prop
    refine this.congr ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds h] with y hy
    exact (ite_eq_right hy).symm

/-- Step 2. An elliptic function without poles is constant by `ana.elliptic.liouville` (a). -/
lemma cubic (hz : z ∉ L.lattice) : ℘'[L] z^2 = 4 * ℘[L] z^3 - L.g₂ * ℘[L] z - L.g₃ := by
  have ell : IsElliptic L (D L) := ⟨fun z => .inl (D_analytic L z), fun z _ => D_periodic L z⟩
  obtain ⟨k, hk⟩ := (Liouville.liouville L _ ell).1 fun z =>
    not_lt.mpr (D_analytic L z).meromorphicOrderAt_nonneg
  have e := (hk z).trans (hk 0).symm
  simp only [D, ite_eq_right hz, ite_eq_left (zero_mem L.lattice)] at e
  rw [g₂, g₃]
  linear_combination e

/-- Step 3. At a half period the derivative is `0`, so `℘` has there a root of the cubic. -/
lemma root {u : ℂ} (hu : u ∉ L.lattice) (h : u + u ∈ L.lattice) :
    ℘'[L] u = 0 ∧ 4 * ℘[L] u^3 - L.g₂ * ℘[L] u - L.g₃ = 0 :=
  ⟨half_zero h, by rw [← cubic L hu, half_zero h]; norm_num⟩

/-- The three half periods are not in the lattice, and no two of them are equivalent. -/
lemma halves : L.ω₁/2 ∉ L.lattice ∧ L.ω₂/2 ∉ L.lattice ∧ (L.ω₁+L.ω₂)/2 ∉ L.lattice ∧
    L.ω₁/2 - L.ω₂/2 ∉ L.lattice ∧ L.ω₁/2 - (L.ω₁+L.ω₂)/2 ∉ L.lattice ∧
    L.ω₂/2 - (L.ω₁+L.ω₂)/2 ∉ L.lattice := by
  have h1 := L.ω₁_div_two_notMem_lattice
  have h2 := L.ω₂_div_two_notMem_lattice
  have h3 : (L.ω₁+L.ω₂)/2 ∉ L.lattice := by
    have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1/2) (β := 1/2)).not.mpr (by norm_num)
    convert this using 2
    push_cast
    ring
  refine ⟨h1, h2, h3, fun k => h3 ?_, fun k => h2 ?_, fun k => h1 ?_⟩
  · convert add_mem k L.ω₂_mem_lattice using 1
    ring
  · convert neg_mem k using 1
    ring
  · convert neg_mem k using 1
    ring

/-- Three different roots give the factorisation and the discriminant. -/
lemma factor {a b x y w : ℂ} (hx : 4*x^3 - a*x - b = 0) (hy : 4*y^3 - a*y - b = 0)
    (hw : 4*w^3 - a*w - b = 0) (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w) :
    (∀ t, 4*t^3 - a*t - b = 4*(t-x)*(t-y)*(t-w)) ∧
      a^3 - 27*b^2 = 16 * ((x-y)*(x-w)*(y-w))^2 ∧ a^3 - 27*b^2 ≠ 0 := by
  have e1 : a = 4*(x^2 + x*y + y^2) :=
    mul_left_cancel₀ (sub_ne_zero.mpr xy) (by linear_combination hy - hx)
  have e2 : a = 4*(x^2 + x*w + w^2) :=
    mul_left_cancel₀ (sub_ne_zero.mpr xw) (by linear_combination hw - hx)
  have s : w = -x - y :=
    mul_left_cancel₀ (sub_ne_zero.mpr yw) (by linear_combination (e2 - e1)/4)
  have eb : b = 4*x*y*w := by rw [s]; linear_combination -x*e1 - hx
  have disc : a^3 - 27*b^2 = 16 * ((x-y)*(x-w)*(y-w))^2 := by rw [eb, e1, s]; ring
  refine ⟨fun t => ?_, disc, ?_⟩
  · rw [eb, e1, s]
    ring
  · rw [disc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xw)) (sub_ne_zero.mpr yw)))

/-- `ana.elliptic.equation.proof`. First the expansion of Step 1 near `0`, with the Eisenstein
series `G_k`, where Mathlib gives the summand of `ω = 0` the value `0`; then the differential
equation outside the lattice; then the three different roots `e₁, e₂, e₃`, the factorisation for
every `x`, and the discriminant, which is `16` times the product of the squares of the
differences. -/
theorem equation (L : PeriodPair) :
    (∃ ρ > 0, ∀ z, 0 < ‖z‖ → ‖z‖ < ρ → z ∉ L.lattice ∧
      HasSum (fun j : ℕ => (2*j+3) * L.G (2*j+4) * z^(2*j+2)) (℘[L] z - 1/z^2)) ∧
    (L.g₂ = 60 * L.G 4 ∧ L.g₃ = 140 * L.G 6) ∧
    (∀ z ∉ L.lattice, ℘'[L] z^2 = 4 * ℘[L] z^3 - L.g₂ * ℘[L] z - L.g₃) ∧
    (let e₁ := ℘[L] (L.ω₁/2)
     let e₂ := ℘[L] (L.ω₂/2)
     let e₃ := ℘[L] ((L.ω₁+L.ω₂)/2)
     (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃) ∧
     (∀ x, 4*x^3 - L.g₂*x - L.g₃ = 4*(x-e₁)*(x-e₂)*(x-e₃)) ∧
     L.g₂^3 - 27*L.g₃^2 = 16 * ((e₁-e₂)*(e₁-e₃)*(e₂-e₃))^2 ∧ L.g₂^3 - 27*L.g₃^2 ≠ 0) := by
  refine ⟨?_, ⟨rfl, rfl⟩, fun z => cubic L, ?_⟩
  · obtain ⟨w, hw, w0, near⟩ := nearest L
    refine ⟨‖w‖, norm_pos_iff.mpr w0, fun z z0 hz => ⟨fun h => ?_, ?_⟩⟩
    · exact absurd (near z h (norm_pos_iff.mp z0)) (not_le.mpr hz)
    · exact expansion L fun l hl l0 => hz.trans_le (near l hl l0)
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := halves L
  have d1 : L.ω₁/2 + L.ω₁/2 ∈ L.lattice := by
    rw [add_halves]; exact L.ω₁_mem_lattice
  have d2 : L.ω₂/2 + L.ω₂/2 ∈ L.lattice := by
    rw [add_halves]; exact L.ω₂_mem_lattice
  have d3 : (L.ω₁+L.ω₂)/2 + (L.ω₁+L.ω₂)/2 ∈ L.lattice := by
    rw [add_halves]; exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  -- `℘ - ℘(η)` has a double zero at `η`, hence no other zeros
  have n12 : ℘[L] (L.ω₁/2) ≠ ℘[L] (L.ω₂/2) := fun e => h12 ((double h2 d2).2 _ h1 e)
  have n13 : ℘[L] (L.ω₁/2) ≠ ℘[L] ((L.ω₁+L.ω₂)/2) := fun e => h13 ((double h3 d3).2 _ h1 e)
  have n23 : ℘[L] (L.ω₂/2) ≠ ℘[L] ((L.ω₁+L.ω₂)/2) := fun e => h23 ((double h3 d3).2 _ h2 e)
  exact ⟨⟨n12, n13, n23⟩,
    factor (root L h1 d1).2 (root L h2 d2).2 (root L h3 d3).2 n12 n13 n23⟩

end Arche.Lessons.Elliptic.Equation
