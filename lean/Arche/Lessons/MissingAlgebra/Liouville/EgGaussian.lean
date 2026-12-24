import Arche.Lessons.MissingAlgebra.Liouville.Exponential

/-! The bell curve, `x² e^{-x²}`, `e^x/x` and `1/log y` have no elementary antiderivatives. -/

open Polynomial Differential IntermediateField Filter Topology TauCeti

namespace Arche.Lessons.MissingAlgebra.Liouville.EgGaussian
open Shared Poles Theorem Functions Exponential

attribute [local instance] numbers

/-- A polynomial as a rational function. -/
noncomputable abbrev poly (P : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P

theorem val_poly (P : ℂ[X]) (z : ℂ) : val (poly P) z = P.eval z := by
  have : val (poly P) z = (poly P).num.eval z / (poly P).denom.eval z := rfl
  rw [this, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eval_one, div_one]

theorem denom_poly (P : ℂ[X]) (z : ℂ) : (poly P).denom.eval z ≠ 0 := by
  rw [RatFunc.denom_algebraMap, eval_one]; exact one_ne_zero

theorem not_constant {Q : ℂ[X]} (h : Q.natDegree ≠ 0) : ¬ ∃ c, poly Q = RatFunc.C c := by
  rintro ⟨c, hc⟩
  rw [← RatFunc.algebraMap_C] at hc
  exact h (by rw [RatFunc.algebraMap_injective ℂ hc, natDegree_C])

theorem Ord.scale {a : ℂ} {p : ℂ[X]} (hp : Irreducible p) {φ : Germs a} {k : ℤ}
    (h : Ord (x a) p φ k) (n : ℕ) : Ord (x a) p (aeval (x a) p ^ n * φ) (k + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.up (transcendental_x a) hp
    rw [← mul_assoc, ← pow_succ'] at this
    rwa [Nat.cast_succ, ← add_assoc]

/-- The comparison of poles: if `f = r' + r Q'` with a polynomial `Q` and `f` has at most simple
poles, then `r` is a polynomial. A pole of `r` of order `n` is one of `r'` of order `n + 1`. -/
theorem no_pole {f r : RatFunc ℂ} {Q : ℂ[X]} (h : f = ratDeriv r + r * ratDeriv (poly Q))
    (hf : ∀ p : ℂ[X], Irreducible p → p.Monic → Reg (x 0) p (aeval (x 0) p * rat 0 f)) :
    ∃ P : ℂ[X], r = poly P ∧ rat 0 f = aeval (x 0) (derivative P + P * derivative Q) := by
  have e : rat 0 f = (rat 0 r)′ + rat 0 r * aeval (x 0) (derivative Q) := by
    rw [h, map_add, map_mul, ← deriv_rat, ← deriv_rat, rat_poly, deriv_poly]
  have hx := transcendental_x 0
  obtain ⟨P, hP⟩ := polynomial_of_reg (mem_adjoin_x (rat_mem 0 r)) fun p hp hm => by
    by_contra hn
    have h0 : rat 0 r ≠ 0 := fun h0 => hn (by
      rw [h0]; simpa using Reg.const (t := x 0) hp 0)
    obtain ⟨k, hk⟩ := exists_ord hx hp (mem_adjoin_x (rat_mem 0 r)) h0
    have hk0 : k < 0 := not_le.1 fun hk0 => hn (hk.reg hk0)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    have h1 := Ord.scale hp hk (n + 1)
    have h2 := Ord.scale hp (hk.deriv hx (deriv_x' 0) hp (admissible 0 hp hm) hk0.ne) (n + 1)
    refine h2.not_reg hx hp (by push_cast; omega) ?_
    have h3 : aeval (x 0) p ^ (n + 1) * (rat 0 r)′ =
        aeval (x 0) (p ^ n) * (aeval (x 0) p * rat 0 f) -
          aeval (x 0) p ^ (n + 1) * rat 0 r * aeval (x 0) (derivative Q) := by
      rw [e, map_pow]; ring
    rw [h3]
    exact ((Reg.poly hp _).mul hp (hf p hp hm)).sub hx hp
      ((h1.reg (by push_cast; omega)).mul hp (Reg.poly hp _))
  refine ⟨P, (rat 0).injective (by rw [hP, rat_poly]), ?_⟩
  rw [e, hP, deriv_poly, map_add, map_mul]

/-- The case of a polynomial `f`: the equation becomes one for polynomials. -/
theorem polynomial_equation {A Q : ℂ[X]} {r : RatFunc ℂ}
    (h : poly A = ratDeriv r + r * ratDeriv (poly Q)) :
    ∃ P : ℂ[X], A = derivative P + P * derivative Q := by
  obtain ⟨P, -, hP⟩ := no_pole h fun p hp _ => by
    rw [rat_poly, ← map_mul]; exact Reg.poly hp _
  rw [rat_poly] at hP
  exact ⟨P, ev_inj (transcendental_x 0) hP⟩

/-- The coefficients of `P' - 2 x P`. -/
theorem coeff_gauss (P : ℂ[X]) (k : ℕ) : (derivative P + P * derivative (-X ^ 2 : ℂ[X])).coeff (k + 1) =
    P.coeff (k + 2) * (k + 2) - 2 * P.coeff k := by
  have : derivative P + P * derivative (-X ^ 2 : ℂ[X]) = derivative P - C 2 * (P * X) := by
    simp only [derivative_neg, derivative_X_pow, map_ofNat, Nat.cast_ofNat]; ring
  rw [this, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_derivative]
  push_cast; ring

theorem coeff_gauss_zero (P : ℂ[X]) : (derivative P + P * derivative (-X ^ 2 : ℂ[X])).coeff 0 =
    P.coeff 1 := by
  have : derivative P + P * derivative (-X ^ 2 : ℂ[X]) = derivative P - C 2 * (P * X) := by
    simp only [derivative_neg, derivative_X_pow, map_ofNat, Nat.cast_ofNat]; ring
  rw [this, coeff_sub, coeff_C_mul, mul_coeff_zero, coeff_X_zero, coeff_derivative]
  simp

/-- `2xP` has the degree `k + 1` if `P` has the degree `k`, and `P'` a smaller one. -/
theorem coeff_top {P : ℂ[X]} (h : P ≠ 0) :
    (derivative P + P * derivative (-X ^ 2 : ℂ[X])).coeff (P.natDegree + 1) ≠ 0 := by
  rw [coeff_gauss, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree + 2)]
  simpa using h

/-- There is no rational `r` with `1 = r' - 2 x r`. -/
theorem bell (r : RatFunc ℂ) : poly 1 ≠ ratDeriv r + r * ratDeriv (poly (-X ^ 2)) := by
  intro h
  obtain ⟨P, hP⟩ := polynomial_equation h
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  refine coeff_top hP0 ?_
  rw [← hP, coeff_one, ite_eq_right (by omega)]

/-- There is no rational `r` with `x² = r' - 2 x r`. -/
theorem square (r : RatFunc ℂ) : poly (X ^ 2) ≠ ratDeriv r + r * ratDeriv (poly (-X ^ 2)) := by
  intro h
  obtain ⟨P, hP⟩ := polynomial_equation h
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  -- `P` has the degree `1`
  have hd : P.natDegree = 1 := by
    by_contra hd
    refine coeff_top hP0 ?_
    rw [← hP, coeff_X_pow, ite_eq_right (by omega)]
  -- `P = -x/2 + c`, and then the constant term is `-1/2`
  have h1 : (1 : ℂ) = -2 * P.coeff 1 := by
    have := coeff_gauss P 1
    rw [← hP, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 1 + 2)] at this
    simpa [coeff_X_pow] using this
  have h2 : (0 : ℂ) = P.coeff 1 := by
    have := coeff_gauss_zero P
    rw [← hP] at this
    simpa [coeff_X_pow] using this
  rw [← h2] at h1
  norm_num at h1

/-- The rational function `1/x`. -/
theorem val_inv (z : ℂ) : val (RatFunc.X)⁻¹ z = 1 / z ∧
    (z ≠ 0 → (RatFunc.X⁻¹ : RatFunc ℂ).denom.eval z ≠ 0) := by
  set f : RatFunc ℂ := RatFunc.X⁻¹ with hf
  have e : f.num * X = f.denom := by
    apply RatFunc.algebraMap_injective ℂ
    have h1 := RatFunc.num_div_denom f
    have h2 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
    rw [div_eq_iff h2] at h1
    rw [map_mul, h1, RatFunc.algebraMap_X, hf]
    have := RatFunc.X_ne_zero (K := ℂ)
    field_simp
  have e' : f.num.eval z * z = f.denom.eval z := by
    rw [← e, eval_mul, eval_X]
  have hn : f.num.eval z ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
    have := congrArg (Polynomial.eval z) huv
    rw [eval_add, eval_mul, eval_mul, ← e', h0] at this
    simp at this
  refine ⟨?_, fun hz => e' ▸ mul_ne_zero hn hz⟩
  have : val f z = f.num.eval z / f.denom.eval z := rfl
  rw [this, ← e', div_mul_eq_div_div, div_self hn]

/-- There is no rational `r` with `1/x = r' + r`. -/
theorem reciprocal (r : RatFunc ℂ) :
    (RatFunc.X)⁻¹ ≠ ratDeriv r + r * ratDeriv (poly X) := by
  intro h
  have hx := transcendental_x 0
  have hX : rat 0 (RatFunc.X)⁻¹ = (x 0)⁻¹ := by
    rw [map_inv₀, ← RatFunc.algebraMap_X, rat_poly, aeval_X]
  have hx0 : x 0 ≠ 0 := by simpa using ev_ne hx (X_ne_zero (R := ℂ))
  obtain ⟨P, -, hP⟩ := no_pole h fun p hp hm => by
    rw [hX]
    by_cases hpX : p = X
    · subst hpX
      rw [aeval_X, mul_inv_cancel₀ hx0]
      simpa using Reg.const (t := x 0) hp 1
    · refine (Reg.poly hp p).mul hp ⟨1, X, fun hd => hpX ?_, by simp⟩
      exact eq_of_monic_of_associated hm monic_X (hp.associated_of_dvd irreducible_X hd)
  -- the right side has no pole, but `1/x` has one
  rw [hX] at hP
  have h1 : (1 : ℂ[X]) = X * (derivative P + P * derivative X) := by
    apply ev_inj hx
    rw [map_mul, ← hP, aeval_X, map_one, mul_inv_cancel₀ hx0]
  have := congrArg (Polynomial.eval 0) h1
  simp at this

theorem exp_poly (A Q : ℂ[X]) : (fun z => val (poly A) z * Complex.exp (val (poly Q) z)) =
    fun z => A.eval z * Complex.exp (Q.eval z) := by
  funext z; rw [val_poly, val_poly]

/-- A polynomial times `e^Q` has an elementary antiderivative on some disc if and only if the
equation has a rational solution. -/
theorem criterion (A Q : ℂ[X]) (hQ : Q.natDegree ≠ 0) :
    (∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ Integrable (fun z => A.eval z * Complex.exp (Q.eval z)) a ρ) ↔
      ∃ r : RatFunc ℂ, poly A = ratDeriv r + r * ratDeriv (poly Q) := by
  rw [← (exponential (poly A) (poly Q) (not_constant hQ)).1, OnSomeDisc, exp_poly]
  exact exists_congr fun a => exists_congr fun ρ => and_congr_right fun _ =>
    ⟨fun h => ⟨fun z _ => ⟨denom_poly A z, denom_poly Q z⟩, h⟩, fun h => h.2⟩

theorem gauss_degree : (-X ^ 2 : ℂ[X]).natDegree ≠ 0 := by
  rw [natDegree_neg, natDegree_X_pow]; norm_num

/-- `P e^{-x²}` is elementary on every disc. -/
theorem elementary_gauss (P : ℂ[X]) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    ElementaryOn a (Metric.ball a ρ) (fun z => P.eval z * Complex.exp (-z ^ 2)) := by
  have := elementary_product (poly P) (g := poly (-X ^ 2)) (a := a) hρ fun z _ => denom_poly _ z
  rw [exp_poly] at this
  simpa using this

/-- The substitution `y = e^x`: near `x₀` the branch `ℓ` of the logarithm is the inverse of `exp`. -/
theorem branch {ℓ : ℂ → ℂ} {x₀ : ℂ} (hc : ContinuousAt ℓ (Complex.exp x₀))
    (h0 : ℓ (Complex.exp x₀) = x₀) (h : ∀ᶠ y in 𝓝 (Complex.exp x₀), Complex.exp (ℓ y) = y) :
    ∀ᶠ z in 𝓝 x₀, ℓ (Complex.exp z) = z := by
  have hexp : ContinuousAt Complex.exp x₀ := Complex.continuous_exp.continuousAt
  have h1 : Tendsto (fun z => ℓ (Complex.exp z) - z) (𝓝 x₀) (𝓝 0) := by
    have := (hc.comp (f := Complex.exp) hexp).tendsto.sub (continuousAt_id (x := x₀)).tendsto
    simpa [h0] using this
  filter_upwards [hexp.eventually h, h1.eventually (Metric.ball_mem_nhds 0 Real.two_pi_pos)]
    with z hz hd
  have h2 : Complex.exp (ℓ (Complex.exp z) - z) = 1 := by
    rw [Complex.exp_sub, hz, div_self (Complex.exp_ne_zero z)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  replace hd := mem_ball_zero_iff.1 (Metric.mem_ball.2 hd)
  rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast] at hd
  have hpi := Real.pi_pos
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, mul_one] at hd
  have h3 : |(n : ℝ)| < 1 := by nlinarith
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hn
  exact hn

/-- The logarithmic integral is not elementary: on no disc has `1/ℓ` an elementary antiderivative,
where `ℓ` is a branch of the logarithm without zeros. -/
theorem logarithmic {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {ℓ : ℂ → ℂ} (hc : ContinuousOn ℓ (Metric.ball a ρ))
    (hℓ : ∀ y ∈ Metric.ball a ρ, Complex.exp (ℓ y) = y ∧ ℓ y ≠ 0) :
    ¬ Integrable (fun y => 1 / ℓ y) a ρ := by
  rintro ⟨Y, ⟨hY, E, hE, -, φ, hφ, e⟩, hd⟩
  have ha := Metric.mem_ball_self (x := a) hρ
  have hU := Metric.ball_mem_nhds a hρ
  let x₀ := ℓ a
  have hxa : Complex.exp x₀ = a := (hℓ a ha).1
  have hlog : ∀ᶠ z in 𝓝 x₀, ℓ (Complex.exp z) = z :=
    branch (by rw [hxa]; exact hc.continuousAt hU) (by rw [hxa]) (by
      rw [hxa]; filter_upwards [hU] with y hy using (hℓ y hy).1)
  have hball : ∀ᶠ z in 𝓝 x₀, Complex.exp z ∈ Metric.ball a ρ :=
    Complex.continuous_exp.continuousAt.eventually (by rw [hxa]; exact hU)
  -- substitute `y = e^x`
  have han : AnalyticAt ℂ Complex.exp x₀ := analyticAt_cexp
  have ht : Tendsto Complex.exp (𝓝[≠] x₀) (𝓝[≠] a) := by
    have := (Complex.hasDerivAt_exp x₀).tendsto_nhdsNE (Complex.exp_ne_zero x₀)
    rwa [hxa] at this
  let ψ := meromorphicGerms.pullback Complex.exp han hxa ht
  let t : Germs x₀ := germ Complex.exp han.meromorphicAt
  have ht0 : t ≠ 0 := by
    intro h0
    rw [← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff] at h0
    obtain ⟨z, hz⟩ := h0.exists
    exact Complex.exp_ne_zero z hz
  have htd : germ (deriv Complex.exp) han.meromorphicAt.deriv = t := by
    rw [meromorphicGerms.mk_eq_mk_iff]
    exact .of_forall fun z => by rw [Complex.deriv_exp]
  have hψ : ∀ φ, (ψ φ)′ = t * ψ φ′ := fun φ => by
    rw [mul_comm, ← htd]
    exact meromorphicGerms.derivation_pullback Complex.exp han hxa ht φ
  have htt : t′ = (rat x₀ (poly X))′ * t := by
    rw [deriv_rat, ← deriv_rat, rat_poly, aeval_X, deriv_x, one_mul, deriv_germ, htd]
  -- `ℂ(y)` becomes `ℂ(e^x)`, which lies in `ℂ(x)(e^x)`
  let G := simple (rational x₀) t
  have hG : (rational a).map ψ ≤ G := by
    have hp : ∀ P : ℂ[X], ψ (aeval (x a) P) ∈ G := by
      intro P
      have h1 : ψ (aeval (x a) P) = aeval t P := by
        have h2 : ψ.comp (algebraMap ℂ (Germs a)) = algebraMap ℂ (Germs x₀) :=
          RingHom.ext fun c => meromorphicGerms.pullback_algebraMap _ han hxa ht c
        have h3 : ψ (x a) = t := meromorphicGerms.pullback_mk _ han hxa ht _ (MeromorphicAt.id a)
        rw [aeval_def, hom_eval₂, h2, h3, aeval_def]
      rw [h1, aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem (le_simple _ t ⟨poly (C (P.coeff i)), ?_⟩) (pow_mem (mem_simple _ t) i)
      rw [rat_poly, aeval_C]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    rw [rat_quot, map_div₀]
    exact div_mem (hp _) (hp _)
  have hk : Kind (rational x₀) t :=
    .inr (.inr ⟨ht0, rat x₀ (poly X), rat_mem _ _, by rw [htt]; field_simp⟩)
  have hE' : Elementary (rational x₀) (G ⊔ E.map ψ) :=
    Functions.Elementary.trans (.step t .base hk) (Functions.Elementary.transport ψ t hψ hE hG)
  -- the antiderivative becomes one of `e^x/x`
  have hy : (ψ φ)′ = rat x₀ (RatFunc.X)⁻¹ * t := by
    have hφY : φ = germ Y (hY a ha) := Subtype.ext e
    have h1 : ψ (germ (deriv Y) (hY a ha).deriv) = germ (deriv Y ∘ Complex.exp) _ :=
      meromorphicGerms.pullback_mk _ han hxa ht _ _
    rw [hψ, hφY, deriv_germ, h1, rat_eq_germ, mul_comm, ← meromorphicGerms.mk_mul,
      ← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
    filter_upwards [nhdsWithin_le_nhds hlog, nhdsWithin_le_nhds hball] with z h1 h2
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [(hd _ h2).deriv, (val_inv z).1]
    simp only [h1]
  obtain ⟨r, hr⟩ := necessary (not_constant (by simp)) ht0 htt hE'
    (le_sup_right (a := G) ⟨φ, hφ, rfl⟩) hy
  exact reciprocal r hr

/-- fld.liouville.eg-gaussian. (1) `e^{-x²}` has an elementary antiderivative on some disc if and only
if `1 = r' - 2 x r` for a rational `r`; there is no such `r`, so it has none. (2) `-½ e^{-x²}` is an
antiderivative of `x e^{-x²}`; `x² e^{-x²}` has no elementary one; `-x e^{-x²}` is one of
`(2x² - 1) e^{-x²}`. (3) `e^x/x` has none, and `1/log y` has none for any branch of the logarithm. -/
theorem egGaussian :
    (((∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ Integrable (fun z => Complex.exp (-z ^ 2)) a ρ) ↔
        ∃ r : RatFunc ℂ, 1 = ratDeriv r - 2 * RatFunc.X * r) ∧
      (¬ ∃ r : RatFunc ℂ, 1 = ratDeriv r - 2 * RatFunc.X * r) ∧
      ¬ ∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ Integrable (fun z => Complex.exp (-z ^ 2)) a ρ) ∧
    ((∀ z, HasDerivAt (fun z => -(1 / 2) * Complex.exp (-z ^ 2)) (z * Complex.exp (-z ^ 2)) z) ∧
      (∀ (a : ℂ) (ρ : ℝ), 0 < ρ → Integrable (fun z => z * Complex.exp (-z ^ 2)) a ρ) ∧
      (¬ ∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ Integrable (fun z => z ^ 2 * Complex.exp (-z ^ 2)) a ρ) ∧
      (∀ z, HasDerivAt (fun z => -z * Complex.exp (-z ^ 2))
        ((2 * z ^ 2 - 1) * Complex.exp (-z ^ 2)) z) ∧
      ∀ (a : ℂ) (ρ : ℝ), 0 < ρ →
        Integrable (fun z => (2 * z ^ 2 - 1) * Complex.exp (-z ^ 2)) a ρ) ∧
    ((¬ ∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ 0 ∉ Metric.ball a ρ ∧
        Integrable (fun z => Complex.exp z / z) a ρ) ∧
      ¬ ∃ (a : ℂ) (ρ : ℝ) (ℓ : ℂ → ℂ), 0 < ρ ∧ ContinuousOn ℓ (Metric.ball a ρ) ∧
        (∀ y ∈ Metric.ball a ρ, Complex.exp (ℓ y) = y ∧ ℓ y ≠ 0) ∧
        Integrable (fun y => 1 / ℓ y) a ρ) := by
  have hg : ratDeriv (poly (-X ^ 2)) = -(2 * RatFunc.X) := by
    have h1 : -(2 * RatFunc.X) = poly (-(2 * X)) := by
      simp only [poly, map_neg, map_mul, map_ofNat, RatFunc.algebraMap_X]
    apply (rat 0).injective
    rw [h1, ← deriv_rat, rat_poly, rat_poly, deriv_poly, derivative_neg, derivative_X_pow]
    simp only [map_neg, map_mul, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hone : ∀ r : RatFunc ℂ, poly 1 = ratDeriv r + r * ratDeriv (poly (-X ^ 2)) ↔
      1 = ratDeriv r - 2 * RatFunc.X * r := fun r => by
    rw [hg, poly, map_one]
    constructor <;> intro h <;> linear_combination h
  have h1 := criterion 1 (-X ^ 2) gauss_degree
  simp only [eval_one, one_mul, eval_neg, eval_pow, eval_X, hone] at h1
  have hno : ¬ ∃ r : RatFunc ℂ, 1 = ratDeriv r - 2 * RatFunc.X * r := fun ⟨r, hr⟩ =>
    bell r ((hone r).2 hr)
  have h2 := criterion (X ^ 2) (-X ^ 2) gauss_degree
  simp only [eval_neg, eval_pow, eval_X] at h2
  have hexp : ∀ z : ℂ, HasDerivAt (fun z => Complex.exp (-z ^ 2))
      (Complex.exp (-z ^ 2) * -(2 * z)) z := fun z => by
    have := ((hasDerivAt_pow 2 z).neg).cexp
    simpa using this
  have d1 : ∀ z : ℂ, HasDerivAt (fun z => -(1 / 2) * Complex.exp (-z ^ 2))
      (z * Complex.exp (-z ^ 2)) z := fun z =>
    ((hexp z).const_mul (-(1 / 2))).congr_deriv (by ring)
  have d2 : ∀ z : ℂ, HasDerivAt (fun z => -z * Complex.exp (-z ^ 2))
      ((2 * z ^ 2 - 1) * Complex.exp (-z ^ 2)) z := fun z =>
    ((hasDerivAt_id z).neg.mul (hexp z)).congr_deriv (by simp; ring)
  refine ⟨⟨h1, hno, fun h => hno (h1.1 h)⟩, ⟨d1, fun a ρ hρ => ⟨_, ?_, fun z _ => d1 z⟩,
    fun h => ?_, d2, fun a ρ hρ => ⟨_, ?_, fun z _ => d2 z⟩⟩, ?_, ?_⟩
  · simpa using elementary_gauss (C (-(1 / 2))) (a := a) hρ
  · obtain ⟨r, hr⟩ := h2.1 h
    exact square r hr
  · simpa using elementary_gauss (-X) (a := a) hρ
  · rintro ⟨a, ρ, hρ, h0, h⟩
    obtain ⟨r, hr⟩ := (exponential (RatFunc.X)⁻¹ (poly X) (not_constant (by simp))).1.1
      ⟨a, ρ, hρ, fun z hz => ⟨(val_inv z).2 fun e => h0 (e ▸ hz), denom_poly X z⟩, by
        have : (fun z => val (RatFunc.X)⁻¹ z * Complex.exp (val (poly X) z)) =
            fun z => Complex.exp z / z := by
          funext z; rw [(val_inv z).1, val_poly, eval_X]; ring
        rw [this]; exact h⟩
    exact reciprocal r hr
  · rintro ⟨a, ρ, ℓ, hρ, hc, hℓ, h⟩
    exact logarithmic hρ hc hℓ h

end Arche.Lessons.MissingAlgebra.Liouville.EgGaussian
