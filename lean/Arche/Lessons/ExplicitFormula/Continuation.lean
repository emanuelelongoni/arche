import Mathlib
import Arche.Lessons.ExplicitFormula.Symmetry

/-! nt.explicit.continuation.proof, Step 5 and the whole statement. Steps 1 to 4 are in
GammaProduct.lean, Growth.lean and Symmetry.lean. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Continuation
open Symmetry
local notation "ζ" => riemannZeta
local notation "γ₀" => Real.eulerMascheroniConstant

/-- `∫_1^{N+1} {x} x^{-2} dx = ln(N+1) - ∑_{n=2}^{N+1} 1/n`. -/
lemma fractFinite (N : ℕ) : (∫ x in (1 : ℝ)..(N + 1 : ℕ), Int.fract x / x ^ 2) =
      Real.log (N + 1 : ℕ) - (harmonic (N + 1) - 1) ∧
    IntervalIntegrable (fun x : ℝ => Int.fract x / x ^ 2) volume 1 (N + 1 : ℕ) := by
  have piece (n : ℕ) (hn : 1 ≤ n) : (∫ x in (n : ℝ)..(n + 1 : ℕ), Int.fract x / x ^ 2) =
      Real.log (n + 1 : ℕ) - Real.log n - ((n + 1 : ℕ) : ℝ)⁻¹ ∧
      IntervalIntegrable (fun x : ℝ => Int.fract x / x ^ 2) volume n (n + 1 : ℕ) := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have le : (n : ℝ) ≤ (n + 1 : ℕ) := by push_cast; linarith
    have pos {x : ℝ} (hx : x ∈ uIcc (n : ℝ) (n + 1 : ℕ)) : x ≠ 0 := by
      rw [uIcc_of_le le] at hx; linarith [hx.1]
    have e : ∀ x ∈ Ico (n : ℝ) (n + 1 : ℕ), Int.fract x / x ^ 2 = x⁻¹ - n / x ^ 2 := by
      intro x hx
      have : x ≠ 0 := by linarith [hx.1]
      rw [Int.fract, show ⌊x⌋ = (n : ℤ) from
        Int.floor_eq_iff.mpr (by push_cast at hx ⊢; exact hx)]
      push_cast; field_simp
    have d : ∀ x ∈ uIcc (n : ℝ) (n + 1 : ℕ),
        HasDerivAt (fun x => Real.log x + n / x) (x⁻¹ - n / x ^ 2) x := by
      intro x hx
      convert! (Real.hasDerivAt_log (pos hx)).add
        ((hasDerivAt_inv (pos hx)).const_mul (n : ℝ)) using 1
      ring
    have c : IntervalIntegrable (fun x : ℝ => x⁻¹ - n / x ^ 2) volume n (n + 1 : ℕ) :=
      ContinuousOn.intervalIntegrable fun x hx => by
        have := pos hx
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    constructor
    · have I := intervalIntegral.integral_eq_sub_of_hasDerivAt d c
      rw [intervalIntegral.integral_of_le le, ← integral_Ico_eq_integral_Ioc] at I ⊢
      rw [setIntegral_congr_fun measurableSet_Ico e, I]
      have : (n : ℝ) ≠ 0 := by linarith
      push_cast; field_simp; ring
    · rw [intervalIntegrable_iff_integrableOn_Ico_of_le le] at c ⊢
      exact c.congr_fun (fun x hx => (e x hx).symm) measurableSet_Ico
  induction N with
  | zero => simp
  | succ N ih =>
    have p := piece (N + 1) (by omega)
    refine ⟨?_, ih.2.trans p.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.2 p.2, ih.1, p.1, harmonic_succ (N + 1)]
    push_cast; ring

/-- `∫_1^∞ {x} x^{-2} dx = 1 - γ₀`. -/
lemma fractValue : AnalyticPrimes.ZetaStrip.J 1 = 1 - γ₀ := by
  have hi := AnalyticPrimes.ZetaStrip.converges (s := 1) (by simp)
  have T := intervalIntegral_tendsto_integral_Ioi 1 hi
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have e (N : ℕ) : (∫ x in (1 : ℝ)..(N + 1 : ℕ), AnalyticPrimes.ZetaStrip.K 1 x) =
      ((1 - ((harmonic (N + 1) : ℝ) - Real.log (N + 1 : ℕ)) : ℝ) : ℂ) := by
    rw [show 1 - ((harmonic (N + 1) : ℝ) - Real.log (N + 1 : ℕ)) =
      Real.log (N + 1 : ℕ) - (harmonic (N + 1) - 1) by ring, ← (fractFinite N).1,
      ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [AnalyticPrimes.ZetaStrip.K]
    rw [show (-1 - 1 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    push_cast; rfl
  have L : Tendsto (fun N : ℕ => ((1 - ((harmonic (N + 1) : ℝ) - Real.log (N + 1 : ℕ)) : ℝ) : ℂ))
      atTop (𝓝 ((1 - γ₀ : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp
      ((Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).const_sub 1)
  have := tendsto_nhds_unique (T.congr e) L
  rw [AnalyticPrimes.ZetaStrip.J, this]; push_cast; rfl

/-- Near `1`: `ζ'(w)/ζ(w) = -1/(w-1) + γ₀ + ⋯`. -/
lemma nearOne : Tendsto (fun w => deriv ζ w / ζ w + 1 / (w - 1)) (𝓝[≠] 1) (𝓝 γ₀) := by
  let r := fun s => 1 - s * AnalyticPrimes.ZetaStrip.J s
  have U : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
  have dr {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ r s :=
    (differentiableAt_const _).sub (differentiableAt_id.mul (AnalyticPrimes.ZetaStrip.holo h))
  -- the formula of nt.analytic.zeta-strip on the right half-plane
  have form {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) : ζ s = 1 / (s - 1) + r s := by
    have p : IntegrableOn (fun x : ℝ => (1/2 : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos).const_mul _
    have s0 : s ≠ 0 := by rintro rfl; simp at h0
    have J : AnalyticPrimes.ZetaStrip.J s = Growth.F 1 s + 1 / (2 * s) := by
      have e : AnalyticPrimes.ZetaStrip.K s = fun x : ℝ =>
          (Growth.b 1 x : ℂ) * (x : ℂ) ^ (-s - (1 : ℕ)) + (1/2 : ℂ) * (x : ℂ) ^ (-s - 1) := by
        ext x
        simp only [AnalyticPrimes.ZetaStrip.K, Growth.b, bernoulliFun_one]
        push_cast; ring
      rw [AnalyticPrimes.ZetaStrip.J, e, integral_add (Growth.conv 1 (by simpa using h0)) p,
        integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
      simp only [Growth.F, ofReal_one, one_cpow, sub_add_cancel]
      field_simp
    have := sub_ne_zero.mpr h1
    simp only [r]
    rw [Growth.zetaEq h1, Growth.Z, Growth.phiEq 0 (by simpa using h0), J,
      show Growth.E 0 s = Growth.F 1 s by simp [Growth.E, Growth.P, Growth.Q]]
    field_simp
    ring
  let φ := fun s => 1 + (s - 1) * r s
  have r1 : r 1 = γ₀ := by simp only [r, fractValue]; ring
  have dφ {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ φ s :=
    ((differentiableAt_id.sub_const 1).mul (dr h)).const_add 1
  have aφ : AnalyticAt ℂ φ 1 := analyticAt_iff_eventually_differentiableAt.mpr (by
    filter_upwards [U] with z hz using dφ hz)
  have φ1 : φ 1 = 1 := by simp [φ]
  have dφ1 : deriv φ 1 = γ₀ := by
    have d := (((hasDerivAt_id (1 : ℂ)).sub_const 1).mul (dr (s := 1) (by simp)).hasDerivAt).const_add 1
    have : HasDerivAt φ (1 * r 1 + (id 1 - 1) * deriv r 1) 1 := d
    rw [this.deriv, r1]; simp
  have T : Tendsto (fun w => deriv φ w / φ w) (𝓝[≠] 1) (𝓝 (deriv φ 1 / φ 1)) :=
    ((aφ.deriv.continuousAt.div aφ.continuousAt (by simp [φ1])).tendsto).mono_left
      nhdsWithin_le_nhds
  rw [dφ1, φ1, div_one] at T
  refine T.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds U,
    nhdsWithin_le_nhds (aφ.continuousAt.eventually_ne (by simp [φ1] : φ 1 ≠ 0))] with w hw h0 hφ
  have w1 : w ≠ 1 := hw
  have s1 := sub_ne_zero.mpr w1
  have e : φ =ᶠ[𝓝 w] fun s => (s - 1) * ζ s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show w ∈ {z : ℂ | 0 < z.re} from h0), isOpen_ne.mem_nhds w1] with s hs h1
    have := sub_ne_zero.mpr h1
    rw [form hs h1]; simp only [φ]; field_simp
  have zw : ζ w ≠ 0 := fun k => hφ (by rw [e.eq_of_nhds, k, mul_zero])
  have d : HasDerivAt (fun s => (s - 1) * ζ s) (1 * ζ w + (w - 1) * deriv ζ w) w :=
    ((hasDerivAt_id w).sub_const 1).mul (differentiableAt_riemannZeta w1).hasDerivAt
  rw [e.deriv_eq, e.eq_of_nhds, d.deriv]
  field_simp
  ring

/-- `Γ'(1)/Γ(1) = -γ₀` from the series in (a). -/
lemma gammaOne : deriv Complex.Gamma 1 / Complex.Gamma 1 = -γ₀ := by
  have h := GammaProduct.logSeries (s := 1) (fun n hn => by
    have := congrArg re hn
    simp at this; linarith [n.cast_nonneg (α := ℝ)])
  have t : HasSum (fun i : ℕ => (1 : ℂ) / (((i : ℂ) + 1) * ((i : ℂ) + 1 + 1))) 1 := by
    refine (h.summable.hasSum_iff_tendsto_nat).mpr ?_
    have fin (N : ℕ) : ∑ i ∈ Finset.range N, (1 : ℂ) / (((i : ℂ) + 1) * ((i : ℂ) + 1 + 1)) =
        1 - 1 / ((N : ℂ) + 1) := by
      induction N with
      | zero => simp
      | succ N ih =>
        have a : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
        have b : (N : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (N + 1).succ_ne_zero
        rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
    simp_rw [fin]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_sub 1
  have := h.unique t
  linear_combination this

/-- The logarithmic derivative of the formula in (b). -/
lemma logDerivative {s : ℂ} (h0 : s ≠ 0) (h : ∀ n : ℕ, s ≠ (n : ℂ) + 1)
    (hsin : sin (π * s / 2) ≠ 0) (hz : ζ (1 - s) ≠ 0) :
    deriv ζ s / ζ s = Real.log (2 * π) + π / 2 * (cos (π * s / 2) / sin (π * s / 2)) -
      deriv Complex.Gamma (1 - s) / Complex.Gamma (1 - s) - deriv ζ (1 - s) / ζ (1 - s) := by
  have g0 : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m hm => h m (by linear_combination -hm)
  have g : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero g0
  have p2 : (2 : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff]
  have pp : (π : ℂ) ^ (s - 1) ≠ 0 := by simp [cpow_eq_zero_iff]
  have in1 : HasDerivAt (fun s : ℂ => 1 - s) (-1) s := (hasDerivAt_id s).const_sub 1
  have d1 : HasDerivAt (fun s : ℂ => (2 : ℂ) ^ s) (2 ^ s * log 2 * 1) s :=
    (hasDerivAt_id s).const_cpow (.inl two_ne_zero)
  have d2 : HasDerivAt (fun s : ℂ => (π : ℂ) ^ (s - 1)) ((π : ℂ) ^ (s - 1) * log π * 1) s :=
    ((hasDerivAt_id s).sub_const 1).const_cpow (.inl piC)
  have d3 : HasDerivAt (fun s : ℂ => sin (π * s / 2)) (cos (π * s / 2) * (π * 1 / 2)) s :=
    (((hasDerivAt_id s).const_mul (π : ℂ)).div_const 2).csin
  have d4 : HasDerivAt (fun s => Complex.Gamma (1 - s)) (deriv Complex.Gamma (1 - s) * -1) s :=
    HasDerivAt.comp (h := fun s : ℂ => 1 - s) s
      (Complex.differentiableAt_Gamma _ g0).hasDerivAt in1
  have d5 : HasDerivAt (fun s => ζ (1 - s)) (deriv ζ (1 - s) * -1) s :=
    HasDerivAt.comp (h := fun s : ℂ => 1 - s) s
      (differentiableAt_riemannZeta (by simpa using h0)).hasDerivAt in1
  have D := (((d1.mul d2).mul d3).mul d4).mul d5
  have cl : IsClosed (range fun n : ℕ => (n : ℂ) + 1) := by
    have := (Nat.isClosedEmbedding_coe_real)
    have c : Topology.IsClosedEmbedding fun n : ℕ => (n : ℂ) + 1 :=
      (Homeomorph.addRight (1 : ℂ)).isClosedEmbedding.comp
        (Complex.isometry_ofReal.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real)
    exact c.isClosed_range
  have e : ζ =ᶠ[𝓝 s] ((((fun s : ℂ => (2 : ℂ) ^ s) * fun s : ℂ => (π : ℂ) ^ (s - 1)) *
      fun s : ℂ => sin (π * s / 2)) * fun s => Complex.Gamma (1 - s)) * fun s => ζ (1 - s) := by
    filter_upwards [isOpen_ne.mem_nhds h0, cl.isOpen_compl.mem_nhds
      (show s ∈ (range fun n : ℕ => (n : ℂ) + 1)ᶜ from fun ⟨n, hn⟩ => h n hn.symm)] with z z0 hz
    exact functional z0 fun n hn => hz ⟨n, hn.symm⟩
  rw [e.deriv_eq, D.deriv, functional h0 h]
  have lg : ((Real.log (2 * π) : ℝ) : ℂ) = log 2 + log π := by
    rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
    push_cast
    rw [ofReal_log zero_le_two, ofReal_log Real.pi_pos.le]; push_cast; rfl
  rw [lg]
  simp only [Pi.mul_apply]
  generalize sin (π * s / 2) = u at hsin ⊢
  generalize cos (π * s / 2) = v
  field_simp
  ring

/-- `(π/2) cot(πs/2) - 1/s → 0`, since `sin u = u S(u)` with an even entire function `S`. -/
lemma cotNear : Tendsto (fun s : ℂ => π / 2 * (cos (π * s / 2) / sin (π * s / 2)) - 1 / s)
    (𝓝[≠] 0) (𝓝 0) := by
  let S := dslope sin 0
  have dS : Differentiable ℂ S := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr differentiable_sin.differentiableOn)
  have S0 : S 0 = 1 := by simp [S, dslope_same]
  have val {u : ℂ} (hu : u ≠ 0) : S u = sin u / u := by
    simp [S, dslope_of_ne _ hu, slope, div_eq_inv_mul]
  have even : (fun u => S (-u)) = S := by
    ext u
    by_cases hu : u = 0
    · simp [hu]
    · rw [val hu, val (neg_ne_zero.mpr hu), Complex.sin_neg, neg_div_neg_eq]
  have S1 : deriv S 0 = 0 := by
    have := deriv_comp_neg S 0
    rw [even, neg_zero] at this
    linear_combination this / 2
  have T : Tendsto (fun s : ℂ => π / 2 * (deriv S (π * s / 2) / S (π * s / 2))) (𝓝 0)
      (𝓝 (π / 2 * (deriv S (π * 0 / 2) / S (π * 0 / 2)))) := by
    have c1 : ContinuousAt (fun s : ℂ => π * s / 2) 0 := by fun_prop
    have c2 : ContinuousAt (fun s : ℂ => deriv S (π * s / 2)) 0 :=
      ContinuousAt.comp (g := deriv S) (f := fun s : ℂ => π * s / 2)
        (dS.analyticAt _).deriv.continuousAt c1
    have c3 : ContinuousAt (fun s : ℂ => S (π * s / 2)) 0 :=
      ContinuousAt.comp (g := S) (f := fun s : ℂ => π * s / 2) dS.continuous.continuousAt c1
    exact ((c2.div c3 (by simp [S0])).const_mul (π / 2 : ℂ)).tendsto
  simp only [mul_zero, zero_div, S1] at T
  have nz : ∀ᶠ s : ℂ in 𝓝 0, S (π * s / 2) ≠ 0 := by
    have c1 : ContinuousAt (fun s : ℂ => S (π * s / 2)) 0 :=
      ContinuousAt.comp (f := fun s : ℂ => π * s / 2) dS.continuous.continuousAt (by fun_prop)
    exact c1.eventually_ne (by simp [S0])
  refine (T.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds nz] with s hs hS
  have s0 : s ≠ 0 := hs
  have hu : π * s / 2 ≠ 0 := by have := piC; positivity
  have sne := hS
  rw [val hu, div_ne_zero_iff] at sne
  have e : sin =ᶠ[𝓝 (π * s / 2)] fun u => u * S u := by
    filter_upwards [isOpen_ne.mem_nhds hu] with u hu
    have hu : u ≠ 0 := hu
    rw [val hu]; field_simp
  have d : HasDerivAt (fun u => u * S u) (1 * S (π * s / 2) + π * s / 2 * deriv S (π * s / 2))
      (π * s / 2) := (hasDerivAt_id _).mul (dS _).hasDerivAt
  have c := e.deriv_eq
  rw [d.deriv, Complex.deriv_sin] at c
  rw [c, e.eq_of_nhds]
  have := piC
  field_simp
  ring

/-- Part (e): `ζ'(0)/ζ(0) = ln 2π`, by `s → 0`. -/
lemma logValue : deriv ζ 0 / ζ 0 = Real.log (2 * π) := by
  have m : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => 1 - s) (𝓝 0) (𝓝 (1 - 0)) := Continuous.tendsto (by fun_prop) 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h
      exact hs (by simpa using h)
  have g1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn => by
    have := congrArg re hn
    simp at this; linarith [n.cast_nonneg (α := ℝ)]
  have aG : AnalyticAt ℂ (fun s => (Complex.Gamma s)⁻¹) 1 := GammaProduct.invDiff.analyticAt 1
  have aG' : AnalyticAt ℂ Complex.Gamma 1 := by
    rw [show Complex.Gamma = (fun s => (Complex.Gamma s)⁻¹)⁻¹ by ext; simp]
    exact aG.inv (by simp)
  have tG : Tendsto (fun s => deriv Complex.Gamma (1 - s) / Complex.Gamma (1 - s)) (𝓝[≠] 0)
      (𝓝 (-γ₀)) := by
    rw [← gammaOne]
    exact ((aG'.deriv.continuousAt.div aG'.continuousAt (by simp)).tendsto.mono_left
      nhdsWithin_le_nhds).comp m
  have L : Tendsto (fun s => deriv ζ s / ζ s) (𝓝[≠] 0) (𝓝 (deriv ζ 0 / ζ 0)) := by
    have a := zAnalytic zero_ne_one
    exact (a.deriv.continuousAt.div a.continuousAt (by rw [atZero]; norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds
  have T := ((cotNear.const_add ((Real.log (2 * π) : ℝ) : ℂ)).sub tG).sub (nearOne.comp m)
  rw [add_zero, sub_neg_eq_add, add_sub_cancel_right] at T
  refine tendsto_nhds_unique L (T.congr' ?_)
  have sn : ∀ᶠ s : ℂ in 𝓝[≠] 0, sin (π * s / 2) ≠ 0 := by
    have d : HasDerivAt (fun s : ℂ => sin (π * s / 2)) (cos (π * 0 / 2) * (π * 1 / 2)) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).div_const 2).csin
    exact d.eventually_ne (by simp)
  have U : {z : ℂ | z.re < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_re continuous_const).mem_nhds
      (show (0 : ℂ) ∈ {z : ℂ | z.re < 1} by simp)
  have zn : ∀ᶠ s : ℂ in 𝓝[≠] 0, ζ (1 - s) ≠ 0 := by
    have := (Growth.pole.eventually_ne one_ne_zero)
    refine (m.eventually this).mono fun s hs h => hs (by rw [h, mul_zero])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds U, sn, zn] with s hs hr h1 h2
  have s0 : s ≠ 0 := hs
  have hr : s.re < 1 := hr
  rw [logDerivative s0 (by rintro n rfl; simp at hr; linarith [n.cast_nonneg (α := ℝ)]) h1 h2]
  simp only [Function.comp_apply]
  rw [show 1 - s - 1 = -s by ring]
  field_simp
  ring

/-- nt.explicit.continuation.proof. The Gamma function in (a) is `Complex.Gamma`, the zeta function
is `riemannZeta`; `n = i+1` in the product and the series. The value of `riemannZeta` at `1` has no
meaning, so `1` is excluded. -/
theorem continuation :
    -- (a)
    ((∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → DifferentiableAt ℂ Complex.Gamma s ∧ Complex.Gamma s ≠ 0) ∧
      (∀ x : ℝ, 0 < x → Complex.Gamma x =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) : ℝ) : ℂ)) ∧
      (∀ n : ℕ, meromorphicOrderAt Complex.Gamma (-(n : ℂ)) = -1) ∧
      (∀ s : ℂ, Tendsto (fun N : ℕ => s * exp (γ₀ * s) * ∏ i ∈ Finset.range N,
        ((1 + s / (i + 1)) * exp (-(s / (i + 1))))) atTop (𝓝 (Complex.Gamma s)⁻¹)) ∧
      ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
        HasSum (fun i : ℕ => s / (((i : ℂ) + 1) * ((i : ℂ) + 1 + s)))
          (deriv Complex.Gamma s / Complex.Gamma s - (-γ₀ - 1 / s))) ∧
    -- (b)
    ((∀ s : ℂ, 1 < s.re → ζ s = ∑' n : ℕ, (n : ℂ) ^ (-s)) ∧
      (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ ζ s) ∧
      Tendsto (fun s => (s - 1) * ζ s) (𝓝[≠] 1) (𝓝 1) ∧
      (∀ s : ℂ, s ≠ 0 → (∀ n : ℕ, s ≠ (n : ℂ) + 1) → ζ s = 2 ^ s * (π : ℂ) ^ (s - 1) *
        sin (π * s / 2) * Complex.Gamma (1 - s) * ζ (1 - s)) ∧
      ∀ s : ℂ, s ≠ 0 → s ≠ 1 → (∀ n : ℕ, s / 2 ≠ -(n : ℂ)) → (∀ n : ℕ, (1 - s) / 2 ≠ -(n : ℂ)) →
        (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * ζ s =
          (π : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) * ζ (1 - s)) ∧
    -- (c)
    ((∀ n : ℕ, analyticOrderAt ζ (-(2 * ((n : ℂ) + 1))) = 1) ∧
      (∀ s : ℂ, s ≠ 1 → ζ s = 0 → (∃ n : ℕ, s = -(2 * ((n : ℂ) + 1))) ∨ (0 < s.re ∧ s.re < 1)) ∧
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → ζ ρ = 0 → ζ (conj ρ) = 0 ∧ ζ (1 - ρ) = 0 ∧
        analyticOrderAt ζ (conj ρ) = analyticOrderAt ζ ρ ∧
        analyticOrderAt ζ (1 - ρ) = analyticOrderAt ζ ρ) ∧
    -- (d)
    (∃ C : ℝ, ∀ σ t : ℝ, -4 ≤ σ → σ ≤ 8 → 1 ≤ |t| → ‖ζ (σ + t * I)‖ ≤ C * |t| ^ 6) ∧
    -- (e)
    ζ 0 ≠ 0 ∧ deriv ζ 0 / ζ 0 = Real.log (2 * π) := by
  obtain ⟨lG, zG, oG⟩ := GammaProduct.product
  refine ⟨⟨fun s hs => ⟨Complex.differentiableAt_Gamma s hs, Complex.Gamma_ne_zero hs⟩,
      fun x hx => ?_, fun n => ?_, fun s => ?_, fun s hs => ?_⟩,
    ⟨fun s hs => (tsum_riemannZetaSummand hs).symm, fun s hs => ?_, Growth.pole,
      fun s h0 h => functional h0 h, fun s => symmetricForm⟩,
    ⟨trivialSimple, fun s h1 h => zeros h1 h, fun ρ h0 h1 h => ?_⟩, ?_, ?_, logValue⟩
  · rw [Complex.Gamma_ofReal, Real.Gamma_eq_integral hx]
  · have m := (GammaProduct.invDiff.analyticAt (-(n : ℂ))).meromorphicOrderAt_eq
    rw [oG n] at m
    have i := meromorphicOrderAt_inv (f := fun s => (Complex.Gamma s)⁻¹) (x := -(n : ℂ))
    rw [m] at i
    have e : (fun s => (Complex.Gamma s)⁻¹)⁻¹ = Complex.Gamma := by ext; simp
    rw [e] at i
    simpa using i
  · refine (lG.tendsto_at (mem_univ s)).congr fun N => ?_
    simp only [GammaProduct.part, GammaProduct.f, add_sub_cancel]
  · convert! GammaProduct.logSeries hs using 1
    ring
  · exact (Growth.zDiff hs).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz using Growth.zetaEq hz)
  · have r1 : ρ ≠ 1 := by rintro rfl; simp at h1
    have r1' : conj ρ ≠ 1 := fun k => r1 (by simpa using congrArg conj k)
    have r0 : 1 - ρ ≠ 1 := by
      intro k; have : ρ = 0 := by linear_combination -k
      simp [this] at h0
    have o1 := orderConj r1
    have o2 := orderReflect h0 h1
    have o : analyticOrderAt ζ ρ ≠ 0 := (zAnalytic r1).analyticOrderAt_ne_zero.mpr h
    exact ⟨(zAnalytic r1').analyticOrderAt_ne_zero.mp (o1 ▸ o),
      (zAnalytic r0).analyticOrderAt_ne_zero.mp (o2 ▸ o), o1, o2⟩
  · obtain ⟨C, _, hC⟩ := Growth.growth
    exact ⟨C, fun σ t h1 h2 h3 => by
      simpa using hC (σ + t * I) (by simpa using h1) (by simpa using h2) (by simpa using h3)⟩
  · rw [atZero]; norm_num

end Arche.Lessons.ExplicitFormula.Continuation
