import Arche.Lessons.MissingAlgebra.Liouville.Functions

/-! Which products `f e^g` with rational `f` and `g` have an elementary antiderivative. -/

open Polynomial Differential IntermediateField Filter Topology TauCeti

namespace Arche.Lessons.MissingAlgebra.Liouville.Exponential
open Shared Poles Theorem Functions

attribute [local instance] numbers

/-- Over `ℂ` the derivative of `x` is the constant polynomial `1`. -/
theorem deriv_x' (a : ℂ) : (x a)′ = aeval (x a) (C 1 : ℂ[X]) := by rw [deriv_x]; simp

theorem constants_x (a : ℂ) : Constants ℂ (x a) := fun φ _ h => constant φ h

/-- An irreducible polynomial over `ℂ` does not divide its derivative. -/
theorem admissible (a : ℂ) {p : ℂ[X]} (hp : Irreducible p) (hm : p.Monic) :
    ¬ p ∣ implicitDeriv (C 1) p :=
  admissible_log (t := x a) (transcendental_x a) (constants_x a) (by rw [deriv_x, map_one]) hp hm

/-- An element of `ℂ(x)` without poles is a polynomial. -/
theorem polynomial_of_reg {a : ℂ} {φ : Germs a} (h : φ ∈ ℂ⟮x a⟯)
    (hr : ∀ p : ℂ[X], Irreducible p → p.Monic → Reg (x a) p φ) : ∃ P : ℂ[X], φ = aeval (x a) P := by
  obtain ⟨A, B, hB, rfl, h2⟩ := denominator (transcendental_x a) h (fun _ => False)
    fun p hp hm _ => hr p hp hm
  obtain ⟨c, hc, rfl⟩ := unit_of_no_factor hB h2
  exact ⟨A * C c⁻¹, by simp [div_eq_mul_inv]⟩

/-- Step 1, the poles: if `n G' = b'/b` for rational functions `G`, `b ≠ 0` and `n ≥ 1`, then `G` is
constant. The right side has only simple poles and tends to `0` at infinity. -/
theorem constant_of_logDeriv {a : ℂ} {G b : Germs a} (hG : G ∈ ℂ⟮x a⟯) (hb : b ∈ ℂ⟮x a⟯) (hb0 : b ≠ 0)
    {n : ℕ} (hn : n ≠ 0) (h : (n : Germs a) * G′ = b′ / b) : G ∈ Set.range (algebraMap ℂ (Germs a)) := by
  have hx := transcendental_x a
  have hn' : (n : Germs a) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨c, hc, e, he, hs⟩ := logRep hx hb hb0
  -- `G` has no pole, since `G'` would have one of order at least two
  obtain ⟨P, rfl⟩ := polynomial_of_reg hG fun p hp hm => by
    by_contra hnr
    have hG0 : G ≠ 0 := by rintro rfl; exact hnr (by simpa using Reg.const (t := x a) hp 0)
    obtain ⟨k, hk⟩ := exists_ord hx hp hG hG0
    have hk0 : k < 0 := not_le.1 fun hk0 => hnr (hk.reg hk0)
    have h1 := (hk.deriv hx (deriv_x' a) hp (admissible a hp hm) hk0.ne).up hx hp
    rw [sub_add_cancel] at h1
    refine h1.not_reg hx hp hk0 ?_
    have h2 : aeval (x a) p * G′ = algebraMap ℂ (Germs a) (n : ℂ)⁻¹ *
        (algebraMap ℂ (Germs a) (Differential.logDeriv c) * aeval (x a) p +
          ∑ r ∈ e.support, algebraMap ℂ (Germs a) (e r) *
            (aeval (x a) p * Differential.logDeriv (aeval (x a) r))) := by
      have h3 : G′ = (n : Germs a)⁻¹ * Differential.logDeriv b := by
        rw [Differential.logDeriv, ← h]; field_simp
      rw [h3, hs, Finsupp.sum, map_inv₀, map_natCast, mul_left_comm, mul_add, Finset.mul_sum]
      congr 2
      · ring
      · exact Finset.sum_congr rfl fun r _ => by rw [map_intCast]; ring
    rw [h2]
    refine (Reg.const hp _).mul hp (((Reg.const hp _).mul hp (Reg.poly hp p)).add hx hp
      (Reg.sum hx hp _ _ fun r hr => (Reg.const hp _).mul hp ?_))
    by_cases hrp : r = p
    · subst hrp
      have : aeval (x a) r * Differential.logDeriv (aeval (x a) r) =
          aeval (x a) (implicitDeriv (C 1) r) := by
        have := ev_ne hx hp.ne_zero
        rw [Differential.logDeriv, deriv_aeval_eq_implicitDeriv _ _ (deriv_x' a)]
        field_simp
      rw [this]; exact Reg.poly hp _
    · exact (Reg.poly hp p).mul hp (reg_logDeriv (deriv_x' a) fun hd => hrp
        (eq_of_monic_of_associated (he r hr).2 hm (hp.associated_of_dvd (he r hr).1 hd).symm))
  -- the limit at infinity: `A'B - AB'` has a smaller degree than `AB`
  obtain ⟨A, B, rfl⟩ := mem_iff.1 hb
  have hA : A ≠ 0 := by rintro rfl; simp at hb0
  have hB : B ≠ 0 := by rintro rfl; simp at hb0
  have hA' := ev_ne hx hA
  have hB' := ev_ne hx hB
  have e1 : C (n : ℂ) * derivative P * (A * B) = derivative A * B - A * derivative B := by
    apply ev_inj hx
    rw [Derivation.leibniz_div, deriv_poly, deriv_poly, deriv_poly] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    simp only [map_mul, map_sub, map_natCast]
    linear_combination h
  have hP : derivative P = 0 := by
    by_contra hP
    have hn0 : C (n : ℂ) ≠ 0 := C_ne_zero.2 (Nat.cast_ne_zero.2 hn)
    have hAB : A * B ≠ 0 := mul_ne_zero hA hB
    have h1 : (A * B).degree ≤ (C (n : ℂ) * derivative P * (A * B)).degree := by
      rw [degree_mul (p := C (n : ℂ) * derivative P)]
      exact le_add_of_nonneg_left (zero_le_degree_iff.2 (mul_ne_zero hn0 hP))
    have h2 : (derivative A * B - A * derivative B).degree < (A * B).degree := by
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]
        exact WithBot.add_lt_add_right (degree_ne_bot.2 hB) (degree_derivative_lt hA)
      · rw [degree_mul, degree_mul]
        exact WithBot.add_lt_add_left (degree_ne_bot.2 hA) (degree_derivative_lt hB)
    rw [e1] at h1
    exact absurd h2 (not_lt.2 h1)
  rw [eq_C_of_derivative_eq_zero hP, aeval_C]
  exact ⟨_, rfl⟩

/-- Step 1: `t = e^g` is transcendental over the rational functions. Here `t` is any nonzero germ
with `t' = g' t`. -/
theorem transcendental_exp {a : ℂ} {g : RatFunc ℂ} (hg : ¬ ∃ c, g = RatFunc.C c) {t : Germs a}
    (ht0 : t ≠ 0) (ht : t′ = (rat a g)′ * t) : Transcendental (rational a) t := by
  let _ : Differential (rational a) := restrict _ (stable_rational a)
  have : DifferentialAlgebra (rational a) (Germs a) := restrict_algebra _ (stable_rational a)
  intro halg
  let b : rational a := ⟨rat a g, rat_mem a g⟩
  have hint : IsIntegral (rational a) t := halg.isIntegral
  let m := minpoly (rational a) t
  have hm : m.Monic := minpoly.monic hint
  have hq : t′ = aeval t (C b′ * X : (rational a)[X]) := by rw [ht]; simp only [map_mul, aeval_C, aeval_X]; rfl
  -- differentiate the minimal equation and subtract `m g'` times it
  have hz : implicitDeriv (C b′ * X) m - C (m.natDegree * b′) * m = 0 := by
    by_contra hne
    refine absurd (minpoly.degree_le_of_ne_zero _ t hne ?_) (not_le.2 ?_)
    · rw [map_sub, ← deriv_aeval_eq_implicitDeriv t _ hq, map_mul, minpoly.aeval]; simp
    · change _ < m.degree
      rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
      intro i hi
      rw [coeff_sub, coeff_exp, coeff_C_mul]
      rcases hi.eq_or_lt with e | e
      · rw [← e, hm.coeff_natDegree]; simp [mul_comm]
      · rw [coeff_eq_zero_of_natDegree_lt e]; simp
  -- the coefficient at `t⁰`
  have h0 := congrArg (fun p : (rational a)[X] => p.coeff 0) hz
  simp only [coeff_sub, coeff_exp, coeff_C_mul, coeff_zero] at h0
  have ha0 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint ht0
  have h1 : (m.natDegree : Germs a) * (rat a g)′ = ((m.coeff 0 : rational a) : Germs a)′ / (m.coeff 0 : rational a) := by
    have h2 := congrArg (algebraMap (rational a) (Germs a)) h0
    have h3 : ((m.coeff 0 : rational a) : Germs a) ≠ 0 := fun h => ha0 (Subtype.ext h)
    rw [eq_div_iff h3]
    simp only [map_sub, map_add, map_mul, map_natCast, map_zero] at h2
    change (((m.coeff 0 : rational a) : Germs a)′ + _) - (_ * (rat a g)′) * ((m.coeff 0 : rational a) : Germs a) = 0 at h2
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h2
    linear_combination -h2
  -- so `g` is constant, which was excluded
  obtain ⟨c, hc⟩ := constant_of_logDeriv (mem_adjoin_x (rat_mem a g)) (mem_adjoin_x (m.coeff 0).2)
    (fun h => ha0 (Subtype.ext h)) (minpoly.natDegree_pos hint).ne' h1
  refine hg ⟨c, (rat a).injective ?_⟩
  rw [← hc, ← RatFunc.algebraMap_C, rat_poly, aeval_C]

/-- Step 2: if an antiderivative `y` of `f e^g` lies in an elementary extension `E` of `ℂ(x)`, then
`f = r' + r g'` for a rational function `r`. -/
theorem necessary {a : ℂ} {f g : RatFunc ℂ} (hg : ¬ ∃ c, g = RatFunc.C c) {t : Germs a}
    (ht0 : t ≠ 0) (ht : t′ = (rat a g)′ * t) {E : Subfield (Germs a)}
    (hE : Elementary (rational a) E) {y : Germs a} (hy : y ∈ E) (h : y′ = rat a f * t) :
    ∃ r : RatFunc ℂ, f = ratDeriv r + r * ratDeriv g := by
  have htr := transcendental_exp hg ht0 ht
  have hs := stable_rational a
  have hk : Kind (rational a) t := .inr (.inr ⟨ht0, rat a g, rat_mem a g, by rw [ht]; field_simp⟩)
  -- adjoin `t` first: `E(t)` is an elementary extension of `F = ℂ(x)(t)`
  let G := simple (rational a) t
  have hG : Elementary G (G ⊔ E.map (RingHom.id _)) :=
    Elementary.transport (RingHom.id (Germs a)) 1 (fun x => by simp) hE (by
      rintro _ ⟨φ, hφ, rfl⟩; exact le_simple _ t hφ)
  have hnum : ∀ φ : Germs a, φ′ = 0 → φ ∈ rational a := fun φ h0 => by
    obtain ⟨c, rfl⟩ := constant φ h0
    exact ⟨algebraMap ℂ[X] _ (C c), by rw [rat_poly, aeval_C]⟩
  -- Liouville's theorem
  obtain ⟨v, hv, n, u, c, hu, hc, e⟩ := liouvilleIn (stable_simple hs hk) hG
    (fun φ _ h0 => le_simple _ t (hnum φ h0)) (α := rat a f * t)
    (mul_mem (le_simple _ t (rat_mem a f)) (mem_simple _ t))
    (le_sup_right (a := G) ⟨y, hy, rfl⟩ : y ∈ G ⊔ E.map (RingHom.id _)) h.symm
  let _ : Differential (rational a) := restrict _ hs
  have : DifferentialAlgebra (rational a) (Germs a) := restrict_algebra _ hs
  let b : rational a := ⟨rat a g, rat_mem a g⟩
  let F : rational a := ⟨rat a f, rat_mem a f⟩
  have htb : t′ = algebraMap (rational a) (Germs a) b′ * t := ht
  -- the poles are removed
  obtain ⟨w, hw, m, q, d, -, -, e'⟩ := (poles (F := rational a) htr
    (fun φ _ h0 => ⟨⟨φ, hnum φ h0⟩, rfl⟩) hv u c (fun i => (hu i).1) (fun i => (hu i).2)
    (fun i => (hc i).1) (fun i => (hc i).2) e).2 b htb
    (mul_mem (Subalgebra.algebraMap_mem _ F) (Algebra.subset_adjoin (by simp)))
  obtain ⟨W, k, rfl⟩ := laurent ht0 hw
  -- the coefficients at `t`
  let S : rational a := ∑ j, d j * ((q j)′ / q j)
  have hS : algebraMap (rational a) (Germs a) S = ∑ j, algebraMap (rational a) (Germs a) (d j) *
      ((algebraMap (rational a) (Germs a) (q j))′ / algebraMap (rational a) (Germs a) (q j)) := by
    simp only [S, map_sum, map_mul, map_div₀, deriv_algebraMap]
  have hW : (aeval t W / t ^ k)′ = aeval t (C F * X ^ (k + 1) - C S * X ^ k) / t ^ k := by
    rw [← hS] at e'
    have h1 : algebraMap (rational a) (Germs a) F = rat a f := rfl
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_C, aeval_C, h1, sub_div, pow_succ,
      ← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero k ht0),
      mul_div_cancel_right₀ _ (pow_ne_zero k ht0), e']
    ring
  have h1 := laurentDeriv htr htb hW (k + 1)
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_self, coeff_X_pow, ite_eq_right (by omega)] at h1
  push_cast at h1
  obtain ⟨r, hr⟩ := (W.coeff (k + 1)).2
  refine ⟨r, (rat a).injective ?_⟩
  have h2 := congrArg (algebraMap (rational a) (Germs a)) h1
  have h3 : algebraMap (rational a) (Germs a) (W.coeff (k + 1)) = rat a r := hr.symm
  have h4 : algebraMap (rational a) (Germs a) b′ = (rat a g)′ := rfl
  have h5 : algebraMap (rational a) (Germs a) F = rat a f := rfl
  simp only [map_sub, map_add, map_mul, map_one, mul_one, mul_zero, sub_zero,
    ← deriv_algebraMap, h3, h5, map_natCast] at h2
  rw [map_add, map_mul, ← deriv_rat, ← deriv_rat, h2]
  change _ + _ * (rat a g)′ = _
  ring

/-- `z` is a pole of none of the functions `f`, `g`. -/
def Regular (f g : RatFunc ℂ) (z : ℂ) : Prop := f.denom.eval z ≠ 0 ∧ g.denom.eval z ≠ 0

theorem hasDerivAt_val {r : RatFunc ℂ} {z : ℂ} (h : r.denom.eval z ≠ 0) :
    HasDerivAt (val r) (((derivative r.num).eval z * r.denom.eval z -
      r.num.eval z * (derivative r.denom).eval z) / r.denom.eval z ^ 2) z :=
  (r.num.hasDerivAt z).div (r.denom.hasDerivAt z) h

/-- Step 3: if `f = r' + r g'`, then `r e^g` is an antiderivative of `f e^g`. -/
theorem sufficient {f g r : RatFunc ℂ} (h : f = ratDeriv r + r * ratDeriv g) {z : ℂ}
    (hr : r.denom.eval z ≠ 0) (hz : Regular f g z) :
    HasDerivAt (fun z => val r z * Complex.exp (val g z)) (val f z * Complex.exp (val g z)) z := by
  have h1 := (hasDerivAt_val hr).mul ((hasDerivAt_val hz.2).cexp)
  refine h1.congr_deriv ?_
  -- the equation of rational functions, evaluated at `z`
  have e : f.num * (r.denom ^ 2 * g.denom ^ 2) =
      ((derivative r.num * r.denom - r.num * derivative r.denom) * g.denom ^ 2 +
        r.num * r.denom * (derivative g.num * g.denom - g.num * derivative g.denom)) * f.denom := by
    apply RatFunc.algebraMap_injective ℂ
    have hf' := RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hg' := RatFunc.algebraMap_ne_zero g.denom_ne_zero
    have hr' := RatFunc.algebraMap_ne_zero r.denom_ne_zero
    have h2 := h
    conv_lhs at h2 => rw [← RatFunc.num_div_denom f]
    conv_rhs at h2 =>
      rw [ratDeriv, ratDeriv]
      enter [2, 1]
      rw [← RatFunc.num_div_denom r]
    simp only [map_mul, map_add, map_sub, map_pow] at h2 ⊢
    field_simp at h2
    linear_combination h2
  have e' := congrArg (Polynomial.eval z) e
  simp only [eval_mul, eval_add, eval_sub, eval_pow] at e'
  have h2 := hz.1
  have h3 := hz.2
  have hv : ∀ (s : RatFunc ℂ) (z : ℂ), val s z = s.num.eval z / s.denom.eval z := fun _ _ => rfl
  simp only [hv]
  field_simp
  linear_combination -e'

/-- A disc without poles of finitely many rational functions, here three. -/
theorem exists_disc (f g r : RatFunc ℂ) : ∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧
    ∀ z ∈ Metric.ball a ρ, Regular f g z ∧ r.denom.eval z ≠ 0 := by
  have h0 : f.denom * g.denom * r.denom ≠ 0 :=
    mul_ne_zero (mul_ne_zero f.denom_ne_zero g.denom_ne_zero) r.denom_ne_zero
  obtain ⟨a, ha⟩ : ∃ a, (f.denom * g.denom * r.denom).eval a ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (Polynomial.funext (by simpa using hn))
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1
    (isOpen_ne_fun (f.denom * g.denom * r.denom).continuous continuous_const) a ha
  refine ⟨a, ρ, hρ, fun z hz => ?_⟩
  have := h hz
  simp only [Set.mem_ofPred_eq, eval_mul, ne_eq, mul_eq_zero, not_or] at this
  exact ⟨this.1, this.2⟩

theorem analyticAt_exp {g : RatFunc ℂ} {z : ℂ} (h : g.denom.eval z ≠ 0) :
    AnalyticAt ℂ (fun z => Complex.exp (val g z)) z :=
  ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) g.num z trivial).div
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) g.denom z trivial) h).cexp

theorem germ_exp {a : ℂ} {g : RatFunc ℂ} (h : g.denom.eval a ≠ 0) :
    germ (fun z => Complex.exp (val g z)) (analyticAt_exp h).meromorphicAt ≠ 0 ∧
    (germ (fun z => Complex.exp (val g z)) (analyticAt_exp h).meromorphicAt)′ =
      (rat a g)′ * germ (fun z => Complex.exp (val g z)) (analyticAt_exp h).meromorphicAt := by
  constructor
  · intro h0
    rw [← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff] at h0
    obtain ⟨z, hz⟩ := h0.exists
    exact Complex.exp_ne_zero _ hz
  · rw [rat_eq_germ, deriv_germ, deriv_germ, ← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
    have h1 : ∀ᶠ z in 𝓝 a, g.denom.eval z ≠ 0 := g.denom.continuous.continuousAt.eventually_ne h
    filter_upwards [nhdsWithin_le_nhds h1] with z hz
    have h2 := hasDerivAt_val hz
    simp only [Pi.mul_apply]
    rw [h2.cexp.deriv, h2.deriv, mul_comm]

/-- `r e^g` is an elementary function on each disc without poles of `g`. -/
theorem elementary_product (r : RatFunc ℂ) {g : RatFunc ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z ∈ Metric.ball a ρ, g.denom.eval z ≠ 0) :
    ElementaryOn a (Metric.ball a ρ) (fun z => val r z * Complex.exp (val g z)) := by
  have ha := Metric.mem_ball_self (x := a) hρ
  have hT : MeromorphicOn (fun z => Complex.exp (val g z)) (Metric.ball a ρ) := fun z hz =>
    (analyticAt_exp (h z hz)).meromorphicAt
  obtain ⟨h0, h1⟩ := germ_exp (h a ha)
  refine ⟨fun z hz => (meromorphicAt_val r z).mul (hT z hz), _,
    .step (germ _ (hT a ha)) .base (.inr (.inr ⟨h0, rat a g, rat_mem a g, ?_⟩)),
    extends_simple ha hT, rat a r * germ _ (hT a ha),
    mul_mem (le_simple _ _ (rat_mem a r)) (mem_simple _ _), ?_⟩
  · rw [h1]; field_simp
  · rw [rat_eq_germ, Subring.coe_mul]; rfl

/-- `f e^g` has an elementary antiderivative on some disc without poles of `f` and `g`. -/
def OnSomeDisc (f g : RatFunc ℂ) : Prop :=
  ∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ (∀ z ∈ Metric.ball a ρ, Regular f g z) ∧
    Integrable (fun z => val f z * Complex.exp (val g z)) a ρ

/-- fld.liouville.exponential-times-rational.proof. Let `f` and `g` be rational functions with `g`
not constant. Then `f e^g` has an elementary antiderivative on some disc without poles of `f` and `g`
if and only if `f = r' + r g'` for a rational function `r`; and then `r e^g` is an antiderivative. The
hypothesis `f ≠ 0` of the atom is not needed. -/
theorem exponential (f g : RatFunc ℂ) (hg : ¬ ∃ c, g = RatFunc.C c) :
    (OnSomeDisc f g ↔ ∃ r : RatFunc ℂ, f = ratDeriv r + r * ratDeriv g) ∧
    ∀ r : RatFunc ℂ, f = ratDeriv r + r * ratDeriv g → ∀ z, r.denom.eval z ≠ 0 → Regular f g z →
      HasDerivAt (fun z => val r z * Complex.exp (val g z)) (val f z * Complex.exp (val g z)) z := by
  refine ⟨⟨?_, ?_⟩, fun r h z hr hz => sufficient h hr hz⟩
  · rintro ⟨a, ρ, hρ, hreg, Y, ⟨hY, E, hE, -, φ, hφ, e⟩, hd⟩
    have ha := Metric.mem_ball_self (x := a) hρ
    obtain ⟨h0, h1⟩ := germ_exp (hreg a ha).2
    refine necessary hg h0 h1 hE hφ ?_
    have hφY : φ = germ Y (hY a ha) := Subtype.ext e
    rw [hφY, rat_eq_germ, deriv_germ, ← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a hρ)] with z hz
    exact (hd z hz).deriv
  · rintro ⟨r, h⟩
    obtain ⟨a, ρ, hρ, hreg⟩ := exists_disc f g r
    exact ⟨a, ρ, hρ, fun z hz => (hreg z hz).1, _,
      elementary_product r hρ fun z hz => (hreg z hz).1.2,
      fun z hz => sufficient h (hreg z hz).2 (hreg z hz).1⟩

end Arche.Lessons.MissingAlgebra.Liouville.Exponential
