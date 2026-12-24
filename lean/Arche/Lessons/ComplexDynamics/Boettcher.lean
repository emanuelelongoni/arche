import Arche.Lessons.ComplexDynamics.Koenigs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Filter Topology Set Metric
namespace Arche.Lessons.ComplexDynamics.Boettcher
open Koenigs (inverse)

variable {f φ ψ h g : ℂ → ℂ} {m : ℕ}

/-- What the theorem claims of the power coordinate `φ`. -/
structure Power (f : ℂ → ℂ) (m : ℕ) (φ : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ φ 0
  zero : φ 0 = 0
  ne : deriv φ 0 ≠ 0
  eq : ∀ᶠ z in 𝓝 0, φ (f z) = φ z ^ m

/-- Step 2. A disc that is mapped into itself, on which `g` is close to `1`. -/
lemma disc (hm : 2 ≤ m) (hg : AnalyticAt ℂ g 0) (g1 : g 0 = 1)
    (e : ∀ᶠ z in 𝓝 0, f z = z ^ m * g z) :
    ∃ r > 0, DifferentiableOn ℂ g (ball 0 r) ∧ DifferentiableOn ℂ f (ball 0 r) ∧
      MapsTo f (ball 0 r) (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, f z = z ^ m * g z ∧ ‖g z - 1‖ ≤ 1 / 2 := by
  have near : ∀ᶠ z in 𝓝 0, ‖g z - 1‖ < 1 / 2 :=
    (hg.continuousAt.sub continuousAt_const).norm.eventually_lt_const
      (show ‖g 0 - 1‖ < 1 / 2 by rw [g1, sub_self, norm_zero]; norm_num)
  obtain ⟨q, hq, H⟩ := Metric.eventually_nhds_iff_ball.mp
    (near.and (e.and hg.eventually_analyticAt))
  have sub : ball (0 : ℂ) (min q (1 / 2)) ⊆ ball 0 q := ball_subset_ball (min_le_left _ _)
  have dg : DifferentiableOn ℂ g (ball 0 (min q (1 / 2))) := fun z hz =>
    (H z (sub hz)).2.2.differentiableAt.differentiableWithinAt
  refine ⟨min q (1 / 2), lt_min hq (by norm_num), dg, ?_, fun z hz => ?_,
    fun z hz => ⟨(H z (sub hz)).2.1, (H z (sub hz)).1.le⟩⟩
  · exact ((differentiableOn_id.pow m).mul dg).congr fun z hz => (H z (sub hz)).2.1
  · rw [mem_ball_zero_iff] at *
    refine lt_of_le_of_lt ?_ hz
    have half : ‖z‖ ≤ 1 / 2 := hz.le.trans (min_le_right _ _)
    have hz' := sub (mem_ball_zero_iff.mpr hz)
    have big : ‖g z‖ ≤ 3 / 2 := by
      have := norm_add_le (g z - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith [(H z hz').1]
    have pw : ‖z‖ ^ m ≤ ‖z‖ * (1 / 2) := by
      calc ‖z‖ ^ m ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg z) (by linarith) hm
        _ ≤ _ := by nlinarith [norm_nonneg z]
    rw [(H z hz').2.1, norm_mul, norm_pow]
    nlinarith [norm_nonneg z, norm_nonneg (g z)]

/-- Steps 2 and 3. The function `z exp S(z)` for a map with the leading coefficient `1`. -/
lemma monic (hm : 2 ≤ m) (hg : AnalyticAt ℂ g 0) (g1 : g 0 = 1)
    (e : ∀ᶠ z in 𝓝 0, f z = z ^ m * g z) : ∃ φ, Power f m φ := by
  obtain ⟨r, hr, dg, df, maps, H⟩ := disc hm hg g1 e
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let l : ℂ → ℂ := fun z => Complex.log (1 + (g z - 1))
  have gz (z : ℂ) : 1 + (g z - 1) = g z := by ring
  have slit (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : 1 + (g z - 1) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((H z hz).2.trans_lt (by norm_num))
  have expl (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : Complex.exp (l z) = g z := by
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (slit z hz)), gz]
  have l0 : l 0 = 0 := by simp only [l, gz, g1, Complex.log_one]
  have dl : DifferentiableOn ℂ l (ball 0 r) :=
    ((dg.sub_const 1).const_add 1).clog slit
  have bl (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖l z‖ ≤ 1 := by
    have := Complex.norm_log_one_add_half_le_self (H z hz).2
    linarith [(H z hz).2]
  let T : ℕ → ℂ → ℂ := fun k z => l (f^[k] z) / m ^ (k + 1)
  have dT (k : ℕ) : DifferentiableOn ℂ (T k) (ball 0 r) := by
    refine (dl.comp ?_ (maps.iterate k)).div_const _
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih => rw [Function.iterate_succ']; exact df.comp ih (maps.iterate k)
  have bT (k : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖T k z‖ ≤ (1 / 2) ^ k := by
    rw [norm_div, norm_pow, Complex.norm_natCast, one_div, inv_pow, ← one_div]
    refine div_le_div₀ zero_le_one (bl _ (maps.iterate k hz)) (by positivity) ?_
    calc (2 : ℝ) ^ k ≤ m ^ k := pow_le_pow_left₀ (by norm_num) m2 k
      _ ≤ m ^ (k + 1) := pow_le_pow_right₀ (by linarith) k.le_succ
  have sm : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k := summable_geometric_two
  let S : ℂ → ℂ := fun z => ∑' k, T k z
  have dS : DifferentiableOn ℂ S (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm sm dT isOpen_ball bT
  have aS : AnalyticAt ℂ S 0 := dS.analyticAt (ball_mem_nhds 0 hr)
  have f0 : f 0 = 0 := by
    rw [(H 0 (mem_ball_self hr)).1, zero_pow (by omega), zero_mul]
  have S0 : S 0 = 0 := by
    have (k : ℕ) : T k 0 = 0 := by
      simp only [T, Function.iterate_fixed f0 k, l0, zero_div]
    simp only [S, this, tsum_zero]
  have shift (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : S (f z) = m * S z - l z := by
    have s : Summable fun k => T k z := .of_norm_bounded sm fun k => bT k z hz
    have t (k : ℕ) : T k (f z) = m * T (k + 1) z := by
      simp only [T, Function.iterate_succ_apply]
      field_simp
      ring
    simp only [S, t]
    rw [tsum_mul_left, s.tsum_eq_zero_add]
    simp only [T, Function.iterate_zero, id]
    field_simp
    ring
  refine ⟨fun z => z * Complex.exp (S z), analyticAt_id.mul aS.cexp, zero_mul _, ?_, ?_⟩
  · have := ((hasDerivAt_id (0 : ℂ)).mul aS.differentiableAt.hasDerivAt.cexp).deriv
    simp only [id, S0, Complex.exp_zero, zero_mul, add_zero, one_mul] at this
    exact fun h => one_ne_zero (this.symm.trans h)
  · filter_upwards [ball_mem_nhds 0 hr] with z hz
    have g0 : g z ≠ 0 := by rw [← expl z hz]; exact Complex.exp_ne_zero _
    rw [shift z hz, (H z hz).1, Complex.exp_sub, expl z hz, mul_pow, ← Complex.exp_natCast_mul]
    field_simp

/-- Step 1. The leading coefficient is removed by a change of the scale. -/
lemma existence (hm : 2 ≤ m) (hf : AnalyticAt ℂ f 0) (ord : analyticOrderAt f 0 = m) :
    ∃ φ, Power f m φ := by
  obtain ⟨g, ag, g0, e⟩ := hf.analyticOrderAt_eq_natCast.mp ord
  simp only [sub_zero, smul_eq_mul] at e
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) (show 0 < m - 1 by omega)
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hb
    exact g0 hb.symm
  have t : Tendsto (fun z : ℂ => z / b) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const b).tendsto 0
  have ab : AnalyticAt ℂ (fun z : ℂ => z / b) 0 := analyticAt_id.div_const
  obtain ⟨φ, a, z, d, q⟩ := monic (f := fun z => b * f (z / b))
    (g := fun z => (b ^ (m - 1))⁻¹ * g (z / b)) hm
    (analyticAt_const.mul (AnalyticAt.comp (by rw [zero_div]; exact ag) ab))
    (by rw [zero_div, hb, inv_mul_cancel₀ g0]) (by
      filter_upwards [t.eventually e] with z hz
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [hz, Nat.add_sub_cancel, div_pow]
      field_simp
      ring)
  have t' : Tendsto (fun z : ℂ => b * z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul b).tendsto 0
  refine ⟨fun z => φ (b * z), ?_, by rw [mul_zero, z], ?_, ?_⟩
  · exact AnalyticAt.comp (by rw [mul_zero]; exact a) (analyticAt_const.mul analyticAt_id)
  · have dφ : HasDerivAt φ (deriv φ 0) (b * 0) := by
      rw [mul_zero]; exact a.differentiableAt.hasDerivAt
    have := (dφ.comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul b)).deriv
    rw [mul_one] at this
    exact fun h => mul_ne_zero d b0 (this.symm.trans h)
  · filter_upwards [t'.eventually q] with z hz
    rwa [mul_div_cancel_left₀ z b0] at hz

/-- Step 4. The leading coefficients of `h(wᵐ) = h(w)ᵐ`. -/
lemma leading (hm : 2 ≤ m) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (e : ∀ᶠ w in 𝓝 0, h (w ^ m) = h w ^ m) : deriv h 0 ^ m = deriv h 0 := by
  let u := dslope h 0
  have hu : ContinuousAt u 0 := (hh.dslope 0).continuousAt
  have u0 : u 0 = deriv h 0 := dslope_same h 0
  have hw (w : ℂ) : h w = w * u w := by
    have := sub_smul_dslope h 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have t : Tendsto (fun w : ℂ => w ^ m) (𝓝 0) (𝓝 0) := by
    simpa [show m ≠ 0 by omega] using (continuous_pow m).tendsto (0 : ℂ)
  have near : ∀ᶠ w in 𝓝[≠] 0, u w ^ m = u (w ^ m) := by
    filter_upwards [nhdsWithin_le_nhds e, self_mem_nhdsWithin] with w a b
    rw [hw, hw w, mul_pow] at a
    exact (mul_left_cancel₀ (pow_ne_zero m b) a).symm
  have := tendsto_nhds_unique
    (((hu.tendsto.pow m).mono_left nhdsWithin_le_nhds).congr' near)
    ((hu.tendsto.comp t).mono_left nhdsWithin_le_nhds)
  rwa [u0] at this

/-- Step 4. There is no further term: with `h(w) = ωw + ηwʲ + ⋯` the power `w^(m-1+j)` occurs in
`h(w)ᵐ` with the coefficient `m ω^(m-1) η` and does not occur in `h(wᵐ)`. -/
lemma single (hm : 2 ≤ m) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) (h1 : deriv h 0 ≠ 0)
    (e : ∀ᶠ w in 𝓝 0, h (w ^ m) = h w ^ m) : ∀ᶠ w in 𝓝 0, h w = deriv h 0 * w := by
  have lead := leading hm hh h0 e
  set a := deriv h 0 with ha
  by_contra no
  let u : ℂ → ℂ := fun w => h w - a * w
  have hu : AnalyticAt ℂ u 0 := hh.sub (analyticAt_const.mul analyticAt_id)
  obtain ⟨k, v, av, v0, uv⟩ := hu.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    fun z => no (z.mono fun _ h => sub_eq_zero.mp h)
  simp only [sub_zero, smul_eq_mul] at uv
  have k0 : k ≠ 0 := by
    rintro rfl
    have := uv.self_of_nhds
    rw [pow_zero, one_mul] at this
    exact v0 (by rw [← this]; simp only [u, h0, mul_zero, sub_zero])
  have k1 : k ≠ 1 := by
    rintro rfl
    have d₁ : HasDerivAt u (a - a * 1) 0 :=
      hh.differentiableAt.hasDerivAt.sub ((hasDerivAt_id 0).const_mul a)
    have d₂ := ((hasDerivAt_id (0 : ℂ)).mul av.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (f₁ := u) (uv.mono fun w hw => by rw [hw, pow_one]; rfl)
    have := d₁.unique d₂
    simp only [mul_one, sub_self, one_mul, id, zero_mul, add_zero] at this
    exact v0 this.symm
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have t : Tendsto (fun w : ℂ => w ^ (n + 2)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow (n + 2)).tendsto (0 : ℂ)
  -- `h(w) = w (ω + x)` with `x = wʲ⁻¹ v(w)`, and `(ω + x)ᵐ - ωᵐ = Q x`
  let y : ℂ → ℂ := fun w => a + w ^ (j + 1) * v w
  let Q : ℂ → ℂ := fun w => ∑ i ∈ Finset.range (n + 2), y w ^ i * a ^ (n + 2 - 1 - i)
  have hv := av.continuousAt.tendsto
  have ty : Tendsto y (𝓝 0) (𝓝 a) := by
    have := (((continuous_pow (j + 1)).tendsto (0 : ℂ)).mul hv).const_add a
    simpa using this
  have tQ : Tendsto Q (𝓝 0) (𝓝 ((n + 2 : ℕ) * a ^ (n + 1))) := by
    have := tendsto_finsetSum (Finset.range (n + 2)) fun i _ =>
      (ty.pow i).mul_const (a ^ (n + 2 - 1 - i))
    refine this.trans_eq ?_
    congr 1
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  have near : ∀ᶠ w in 𝓝[≠] 0,
      Q w * v w = w ^ ((j + 1) * (n + 1)) * v (w ^ (n + 2)) := by
    filter_upwards [nhdsWithin_le_nhds uv, nhdsWithin_le_nhds (t.eventually uv),
      nhdsWithin_le_nhds e, self_mem_nhdsWithin] with w p q r hw
    have hw : w ≠ 0 := hw
    have p : h w = w * y w := by linear_combination p
    have q : h (w ^ (n + 2)) = a * w ^ (n + 2) + (w ^ (n + 2)) ^ (j + 2) * v (w ^ (n + 2)) := by
      linear_combination q
    rw [p, q, mul_pow] at r
    have g : Q w * (y w - a) = y w ^ (n + 2) - a ^ (n + 2) := geom_sum₂_mul _ _ _
    rw [lead] at g
    have g : Q w * (w ^ (j + 1) * v w) = y w ^ (n + 2) - a := by
      rw [← g]; simp only [y, add_sub_cancel_left]
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (n + 2) hw) (pow_ne_zero (j + 1) hw)) ?_
    linear_combination w ^ (n + 2) * g - r
  have lim := tendsto_nhds_unique (((tQ.mul hv).mono_left nhdsWithin_le_nhds).congr' near)
    ((((continuous_pow ((j + 1) * (n + 1))).tendsto (0 : ℂ)).mul (hv.comp t)).mono_left
      nhdsWithin_le_nhds)
  rw [zero_pow (by positivity), zero_mul] at lim
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ h1)) v0 lim

/-- Step 4. Two power coordinates differ by a root of unity. -/
lemma unique (hm : 2 ≤ m) (hf : ContinuousAt f 0) (h0 : f 0 = 0)
    (a : Power f m φ) (b : Power f m ψ) :
    ∃ w : ℂ, w ^ (m - 1) = 1 ∧ ∀ᶠ z in 𝓝 0, ψ z = w * φ z := by
  obtain ⟨g, ag, g0, dg, left, right⟩ := inverse a.analytic a.ne
  rw [a.zero] at ag g0 dg right
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [g0] using ag.continuousAt.tendsto
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.tendsto
  have tφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [a.zero] using a.analytic.continuousAt.tendsto
  have hb : AnalyticAt ℂ ψ (g 0) := by rw [g0]; exact b.analytic
  let h : ℂ → ℂ := fun w => ψ (g w)
  have ah : AnalyticAt ℂ h 0 := hb.comp ag
  have hz : h 0 = 0 := by simp only [h, g0, b.zero]
  have d : deriv h 0 ≠ 0 := by
    have : HasDerivAt ψ (deriv ψ 0) (g 0) := by
      rw [g0]; exact b.analytic.differentiableAt.hasDerivAt
    have := (this.comp 0 ag.differentiableAt.hasDerivAt).deriv
    rw [dg] at this
    exact fun k => mul_ne_zero b.ne (inv_ne_zero a.ne) (this.symm.trans k)
  have e : ∀ᶠ w in 𝓝 0, h (w ^ m) = h w ^ m := by
    filter_upwards [right, tg.eventually a.eq, tg.eventually b.eq,
      (tf.comp tg).eventually left] with w r p q s
    rw [Function.comp_apply, p, r] at s
    simp only [h, s, q]
  refine ⟨deriv h 0, ?_, ?_⟩
  · refine mul_right_cancel₀ d ?_
    rw [← pow_succ, show m - 1 + 1 = m by omega, leading hm ah hz e, one_mul]
  · filter_upwards [left, tφ.eventually (single hm ah hz d e)] with z p q
    simpa only [h, p] using q

/-- ana.complex-dynamics.boettcher.proof. A power coordinate exists, and it is unique near `0` up
to a factor `ω` with `ω^(m-1) = 1`. -/
theorem boettcher (f : ℂ → ℂ) (m : ℕ) (hm : 2 ≤ m) (hf : AnalyticAt ℂ f 0)
    (ord : analyticOrderAt f 0 = m) :
    (∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, φ (f z) = φ z ^ m) ∧
    ∀ φ ψ : ℂ → ℂ,
      (AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, φ (f z) = φ z ^ m) →
      (AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, ψ (f z) = ψ z ^ m) →
      ∃ w : ℂ, w ^ (m - 1) = 1 ∧ ∀ᶠ z in 𝓝 0, ψ z = w * φ z := by
  constructor
  · obtain ⟨φ, a, b, c, d⟩ := existence hm hf ord
    exact ⟨φ, a, b, c, d⟩
  · rintro φ ψ ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    have h0 : f 0 = 0 := by
      by_contra h
      rw [hf.analyticOrderAt_eq_zero.mpr h] at ord
      exact absurd (Nat.cast_eq_zero.mp ord.symm) (by omega)
    exact unique hm hf.continuousAt h0 ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩

end Arche.Lessons.ComplexDynamics.Boettcher
