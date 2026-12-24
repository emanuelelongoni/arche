import Mathlib
import Arche.Lessons.Elliptic.Weierstrass

/-!
`ana.elliptic.equation.proof`, Step 1: near `0` we have `℘(z) = 1/z² + 3G₄z² + 5G₆z⁴ + ⋯`. The
geometric series is used for each lattice point, and the double series is added in the other order.
In Mathlib `L.G k` is the sum of `ω^(-k)` over the whole lattice, where the term of `ω = 0` is `0`.
-/

open Filter Set Topology PeriodPair
noncomputable section
namespace Arche.Lessons.Elliptic.Expansion

variable (L : PeriodPair) {z : ℂ}

/-- For odd `k` the terms of `ω` and `-ω` cancel. -/
lemma odd_sum (n : ℕ) (hn : Odd n) : L.G n = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  unfold G
  rw [← tsum_neg, ← (Equiv.neg L.lattice).tsum_eq]
  simp only [Equiv.neg_apply, Submodule.coe_neg, hn.neg_pow, inv_neg]

/-- The Taylor coefficients of `℘(z) - 1/z²` at the origin. -/
lemma coefficients (n : ℕ) :
    iteratedDeriv n ℘[L - (0 : ℂ)] 0 = if n = 0 then 0 else (n+1).factorial * L.G (n+2) := by
  rw [L.iteratedDeriv_weierstrassPExcept_self, L.sumInvPow_zero]
  simp [weierstrassPExcept]

/-- There is a lattice point `≠ 0` nearest to `0`. -/
lemma nearest : ∃ w ∈ L.lattice, w ≠ 0 ∧ ∀ l ∈ L.lattice, l ≠ 0 → ‖w‖ ≤ ‖l‖ := by
  let E : Set ℂ := {l | l ∈ L.lattice ∧ l ≠ 0}
  have cl : IsClosed E := L.isClosed_of_subset_lattice fun _ h => h.1
  have ne : E.Nonempty := ⟨L.ω₁, L.ω₁_mem_lattice, fun k =>
    L.ω₁_div_two_notMem_lattice (by simp [k])⟩
  obtain ⟨w, hw, e⟩ := cl.exists_infDist_eq_dist ne 0
  refine ⟨w, hw.1, hw.2, fun l hl hn => ?_⟩
  have := Metric.infDist_le_dist_of_mem (x := 0) (show l ∈ E from ⟨hl, hn⟩)
  rwa [e, dist_zero_left, dist_zero_left] at this

/-- The term of `z^(k+1)` for the lattice point `l`. -/
def t (z l : ℂ) (k : ℕ) : ℂ := (k+2) * z^(k+1) * (l^(k+3))⁻¹

/-- The geometric series: `1/(z-ω)² - 1/ω² = ∑ (k+1) z^k / ω^(k+2)` over `k ≥ 1`, for
`|z| < |ω|`. -/
lemma geometric {l : ℂ} (h : ‖z‖ < ‖l‖) : HasSum (t z l) (1/(z-l)^2 - 1/l^2) := by
  have l0 : l ≠ 0 := by rintro rfl; simp at h; linarith [norm_nonneg z]
  have zl : z - l ≠ 0 := sub_ne_zero.mpr fun e => by simp [e] at h
  have r1 : ‖z/l‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr l0)).mpr h
  have lz : 1 - z/l ≠ 0 := by
    intro e
    apply zl
    field_simp at e
    linear_combination -e
  have s1 := (hasSum_coe_mul_geometric_of_norm_lt_one r1).add (hasSum_geometric_of_norm_lt_one r1)
  have s2 := ((hasSum_nat_add_iff' (f := fun n : ℕ => (n:ℂ) * (z/l)^n + (z/l)^n) 1).mpr s1).mul_left
    (1/l^2)
  convert s2 using 1
  · ext k
    simp only [t, div_pow]
    push_cast
    field_simp
    ring
  · simp only [Finset.sum_range_one]
    push_cast
    have : 1 - z/l = -(z-l)/l := by field_simp; ring
    rw [this]
    field_simp
    ring

/-- The double series converges absolutely. -/
lemma double_series (h : ∀ l ∈ L.lattice, l ≠ 0 → ‖z‖ < ‖l‖) :
    Summable fun p : ℕ × L.lattice => t z p.2 p.1 := by
  obtain ⟨w, hw, w0, near⟩ := nearest L
  have wp := norm_pos_iff.mpr w0
  let q := ‖z‖/‖w‖
  have q0 : 0 ≤ q := by positivity
  have q1 : q < 1 := (div_lt_one wp).mpr (h w hw w0)
  have sq : Summable fun k : ℕ => ‖z‖ * ((k+2) * q^k) := by
    have a := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
      (by rwa [Real.norm_of_nonneg q0])).summable
    have b := summable_geometric_of_lt_one q0 q1
    refine ((a.add (b.mul_left 2)).mul_left ‖z‖).congr fun k => ?_
    ring
  have cube := Weierstrass.shells L
  refine Summable.of_norm_bounded (sq.mul_of_nonneg cube (fun k => by positivity)
    fun l => by positivity) ?_
  rintro ⟨k, l⟩
  by_cases l0 : (l : ℂ) = 0
  · simp only [t, l0, zero_pow (Nat.succ_ne_zero _), inv_zero, mul_zero, norm_zero]
    positivity
  have lp := norm_pos_iff.mpr l0
  have zq : ‖z‖ ≤ q * ‖(l:ℂ)‖ := by
    have : ‖z‖ = q * ‖w‖ := by unfold q; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (near l l.2 l0) q0
  have e : ‖t z l k‖ = (k+2) * ‖z‖^(k+1) * (‖(l:ℂ)‖^(k+3))⁻¹ := by
    have : ‖(k+2 : ℂ)‖ = k+2 := by
      have := Complex.norm_natCast (k+2)
      push_cast at this
      exact this
    rw [t, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, this]
  rw [e]
  have c : ‖l‖ ^ (-3 : ℝ) = (‖(l:ℂ)‖^3)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _)]
    norm_num
  dsimp only
  rw [c]
  calc _ = (k+2) * (‖z‖^k * ‖z‖) * (‖(l:ℂ)‖^(k+3))⁻¹ := by rw [pow_succ]
    _ ≤ (k+2) * ((q * ‖(l:ℂ)‖)^k * ‖z‖) * (‖(l:ℂ)‖^(k+3))⁻¹ := by gcongr
    _ = _ := by rw [mul_pow]; field_simp; ring

/-- Step 1. For `0 < |z| < |ω|` for all `ω ≠ 0` in the lattice, `℘(z) - 1/z²` is the sum of the
series `3G₄z² + 5G₆z⁴ + 7G₈z⁶ + ⋯`. -/
theorem expansion (h : ∀ l ∈ L.lattice, l ≠ 0 → ‖z‖ < ‖l‖) :
    HasSum (fun j : ℕ => (2*j+3) * L.G (2*j+4) * z^(2*j+2)) (℘[L] z - 1/z^2) := by
  have D := double_series L h
  -- first the powers, then the lattice points
  have rows : HasSum (fun l : L.lattice => if (l:ℂ) = 0 then (0:ℂ) else 1/(z-l)^2 - 1/(l:ℂ)^2)
      (∑' p : ℕ × L.lattice, t z p.2 p.1) := by
    have s := D.hasSum
    rw [← (Equiv.prodComm L.lattice ℕ).hasSum_iff] at s
    refine s.prod_fiberwise fun l => ?_
    simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk]
    split_ifs with l0
    · simp only [t, l0, zero_pow (Nat.succ_ne_zero _), inv_zero, mul_zero]
      exact hasSum_zero
    · exact geometric (h l l.2 l0)
  have value : ∑' p : ℕ × L.lattice, t z p.2 p.1 = ℘[L] z - 1/z^2 := by
    have s := L.hasSum_weierstrassPExcept 0 z
    have e := L.weierstrassPExcept_def 0 z
    simp only [ZeroMemClass.coe_zero] at e
    rw [e] at s
    refine rows.unique ?_
    convert s using 1
    simp [sub_eq_add_neg]
  -- first the lattice points, then the powers
  have columns := D.hasSum.prod_fiberwise fun k => (D.prod_factor k).hasSum
  rw [value] at columns
  have col (k : ℕ) : ∑' l : L.lattice, t z l k = (k+2) * L.G (k+3) * z^(k+1) := by
    simp only [t, tsum_mul_left, G]
    ring
  simp only [col] at columns
  -- the odd sums are `0`
  have inj : Function.Injective fun j : ℕ => 2*j+1 := fun a b e => by simpa using e
  rw [← inj.hasSum_iff] at columns
  · refine columns.congr_fun fun j => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  · intro k hk
    have : Even k := by
      by_contra o
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp o
      exact hk ⟨j, hj.symm⟩
    rw [odd_sum L (k+3) (this.add_odd (by decide)), mul_zero, zero_mul]

/-- The same with a remainder: near `0`, `℘(z) = 1/z² + 3G₄z² + 5G₆z⁴ + z⁶ r(z)` with a holomorphic
function `r`. -/
theorem remainder : ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
    ℘[L] z = 1/z^2 + 3 * L.G 4 * z^2 + 5 * L.G 6 * z^4 + z^6 * r z := by
  obtain ⟨w, hw, w0, near⟩ := nearest L
  have wp := norm_pos_iff.mpr w0
  let c : ℕ → ℂ := fun j => (2*j+7) * L.G (2*j+8)
  have tail (z : ℂ) (z0 : z ≠ 0) (hz : ‖z‖ < ‖w‖) :
      HasSum (fun j => c j * (z^2)^j) ((℘[L] z - 1/z^2 - 3*L.G 4*z^2 - 5*L.G 6*z^4)/z^6) := by
    have s := (hasSum_nat_add_iff' 2).mpr
      (expansion L (z := z) fun l hl l0 => hz.trans_le (near l hl l0))
    convert s.mul_right (z^6)⁻¹ using 1
    · ext j
      simp only [c]
      push_cast
      field_simp
      ring_nf
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      norm_num
      ring
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have pos : 0 < p.radius := by
    have half : ‖w/2‖ < ‖w‖ := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have s := (tail (w/2) (by simpa using w0) half).summable.tendsto_atTop_zero
    refine lt_of_lt_of_le ?_ (p.le_radius_of_tendsto (r := ‖(w/2)^2‖₊) (l := 0) ?_)
    · have : 0 < ‖(w/2)^2‖₊ := nnNorm_pos.mpr (by simpa using w0)
      exact_mod_cast this
    · refine (tendsto_zero_iff_norm_tendsto_zero.mp s).congr fun j => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, coe_nnNorm]
  have an := (p.hasFPowerSeriesOnBall pos).analyticAt
  refine ⟨fun z => p.sum (z^2), an.comp_of_eq (f := fun z : ℂ => z^2) (by fun_prop) (by simp), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) wp)]
    with z (z0 : z ≠ 0) hz
  have s := (tail z z0 (by simpa using hz)).tsum_eq
  have : p.sum (z^2) = ∑' j, c j * (z^2)^j := by
    simp [p, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [this, s]
  field_simp
  ring

end Arche.Lessons.Elliptic.Expansion
