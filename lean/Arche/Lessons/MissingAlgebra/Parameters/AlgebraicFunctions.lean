import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

/-! # Algebraic holomorphic functions

Steps 1 and 2 of `fld.parameter.hilbert.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Parameters.AlgebraicFunctions

open Polynomial Set Topology

variable {U : Set ℂ}

/-- The value `F(s, x)` of a polynomial in `x` with coefficients in `ℂ[s]`. -/
noncomputable def val (F : ℂ[X][X]) (s x : ℂ) : ℂ := (F.map (evalRingHom s)).eval x

/-- `φ` is holomorphic on `U` and algebraic over `ℂ(s)`: it satisfies an equation `F(s, φ(s)) = 0`
with a nonzero polynomial `F`. -/
def Alg (U : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ U ∧ ∃ F : ℂ[X][X], F ≠ 0 ∧ ∀ s ∈ U, val F s (φ s) = 0

/-! ### The ring of the holomorphic functions on `U` -/

/-- The holomorphic functions on `U`, as a subring of all functions on `U`. -/
def holSub (U : Set ℂ) : Subring (U → ℂ) where
  carrier := {f | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ u : U, g u = f u}
  mul_mem' := by
    rintro f f' ⟨g, h, e⟩ ⟨g', h', e'⟩
    exact ⟨fun s => g s * g' s, h.mul h', fun u => by simp [e, e']⟩
  add_mem' := by
    rintro f f' ⟨g, h, e⟩ ⟨g', h', e'⟩
    exact ⟨fun s => g s + g' s, h.add h', fun u => by simp [e, e']⟩
  neg_mem' := by
    rintro f ⟨g, h, e⟩
    exact ⟨fun s => -g s, h.neg, fun u => by simp [e]⟩
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const 1, fun _ => rfl⟩

/-- The ring of the holomorphic functions on `U`. -/
def Hol (U : Set ℂ) : Type := holSub U

noncomputable instance : CommRing (Hol U) := inferInstanceAs (CommRing (holSub U))

/-- The value at a point. -/
noncomputable def ev (u : U) : Hol U →+* ℂ := (Pi.evalRingHom (fun _ : U => ℂ) u).comp (holSub U).subtype

theorem hol_ext {f g : Hol U} (h : ∀ u, ev u f = ev u g) : f = g :=
  Subtype.ext (funext h)

/-- A holomorphic function as an element of the ring. -/
def toHol {φ : ℂ → ℂ} (h : DifferentiableOn ℂ φ U) : Hol U := ⟨fun u => φ u, φ, h, fun _ => rfl⟩

theorem ev_toHol {φ : ℂ → ℂ} (h : DifferentiableOn ℂ φ U) (u : U) : ev u (toHol h) = φ u := rfl

theorem toHol_add {φ ψ : ℂ → ℂ} (h : DifferentiableOn ℂ φ U) (h' : DifferentiableOn ℂ ψ U)
    (k : DifferentiableOn ℂ (fun s => φ s + ψ s) U) : toHol k = toHol h + toHol h' :=
  hol_ext fun u => by rw [map_add]; rfl

theorem toHol_sub {φ ψ : ℂ → ℂ} (h : DifferentiableOn ℂ φ U) (h' : DifferentiableOn ℂ ψ U)
    (k : DifferentiableOn ℂ (fun s => φ s - ψ s) U) : toHol k = toHol h - toHol h' :=
  hol_ext fun u => by rw [map_sub]; rfl

theorem toHol_mul {φ ψ : ℂ → ℂ} (h : DifferentiableOn ℂ φ U) (h' : DifferentiableOn ℂ ψ U)
    (k : DifferentiableOn ℂ (fun s => φ s * ψ s) U) : toHol k = toHol h * toHol h' :=
  hol_ext fun u => by rw [map_mul]; rfl

theorem exists_toHol (f : Hol U) : ∃ (φ : ℂ → ℂ) (h : DifferentiableOn ℂ φ U), f = toHol h := by
  obtain ⟨f, φ, h, e⟩ := f
  exact ⟨φ, h, Subtype.ext (funext fun u => (e u).symm)⟩

/-- Polynomials in `s` are holomorphic functions. -/
noncomputable instance : Algebra ℂ[X] (Hol U) := RingHom.toAlgebra
  { toFun := fun p => toHol (φ := fun s => p.eval s) p.differentiable.differentiableOn
    map_one' := hol_ext fun u => by rw [map_one, ev_toHol, eval_one]
    map_zero' := hol_ext fun u => by rw [map_zero, ev_toHol, eval_zero]
    map_add' := fun p q => hol_ext fun u => by rw [map_add]; simp only [ev_toHol, eval_add]
    map_mul' := fun p q => hol_ext fun u => by rw [map_mul]; simp only [ev_toHol, eval_mul] }

theorem algebraMap_apply (p : ℂ[X]) (u : U) :
    ev u (algebraMap ℂ[X] (Hol U) p) = p.eval (u : ℂ) := rfl

theorem aeval_apply (F : ℂ[X][X]) (φ : Hol U) (u : U) :
    ev u (aeval φ F) = val F u (ev u φ) := by
  rw [aeval_def, hom_eval₂, val, eval_map]
  rfl

theorem alg_iff {φ : ℂ → ℂ} (h : DifferentiableOn ℂ φ U) :
    Alg U φ ↔ IsAlgebraic ℂ[X] (toHol h) := by
  constructor
  · rintro ⟨-, F, hF, h0⟩
    exact ⟨F, hF, hol_ext fun u => by rw [aeval_apply, ev_toHol, h0 u u.2, map_zero]⟩
  · rintro ⟨F, hF, h0⟩
    refine ⟨h, F, hF, fun s hs => ?_⟩
    have := aeval_apply F (toHol h) ⟨s, hs⟩
    rw [h0, map_zero] at this; exact this.symm

/-- In a domain, a solution `d` of `a + b d = 0` with algebraic `a` and `b ≠ 0` is algebraic. -/
theorem isAlgebraic_quotient {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    [Algebra A R] {a b d : R} (ha : IsAlgebraic A a) (hb : IsAlgebraic A b) (h0 : b ≠ 0)
    (h : a + b * d = 0) : IsAlgebraic A d := by
  let Q := FractionRing R
  have hinj : Function.Injective (algebraMap R Q) := IsFractionRing.injective R Q
  refine (isAlgebraic_algebraMap_iff (A := Q) hinj).1 ?_
  have h3 : algebraMap R Q b ≠ 0 := (map_ne_zero_iff _ hinj).2 h0
  have e : algebraMap R Q d = -(algebraMap R Q a) * (algebraMap R Q b)⁻¹ := by
    have h2 := congrArg (algebraMap R Q) h
    rw [map_add, map_mul, map_zero] at h2
    rw [eq_mul_inv_iff_mul_eq₀ h3]
    linear_combination h2
  rw [e]
  exact ha.algebraMap.neg.mul hb.algebraMap.inv

section
variable (hU : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty)
include hU hne

theorem poly_zero {p : ℂ[X]} (h : ∀ s ∈ U, p.eval s = 0) : p = 0 := by
  obtain ⟨s, hs⟩ := hne
  exact eq_zero_of_infinite_isRoot p ((infinite_of_mem_nhds s (hU.mem_nhds hs)).mono h)

theorem algebraMap_inj : Function.Injective (algebraMap ℂ[X] (Hol U)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine poly_zero hU hne fun s hs => ?_
  have := algebraMap_apply p ⟨s, hs⟩
  rw [hp, map_zero] at this; exact this.symm

include hc

theorem isDomain : IsDomain (Hol U) := by
  obtain ⟨s, hs⟩ := hne
  have : Nontrivial (Hol U) := ⟨0, 1, fun h => by
    have := congrArg (ev ⟨s, hs⟩) h
    rw [map_zero, map_one] at this; exact zero_ne_one this⟩
  have : NoZeroDivisors (Hol U) := ⟨by
    intro f f' h
    obtain ⟨g, hg, rfl⟩ := exists_toHol f
    obtain ⟨g', hg', rfl⟩ := exists_toHol f'
    have h1 := (hg.analyticOnNhd hU).eq_zero_or_eq_zero_of_mul_eq_zero (hg'.analyticOnNhd hU)
      (fun s hs => by
        have := congrArg (ev ⟨s, hs⟩) h
        rwa [map_mul, map_zero, ev_toHol, ev_toHol] at this) hc
    rcases h1 with h1 | h1
    · exact Or.inl (hol_ext fun u => by rw [ev_toHol, h1 u u.2, map_zero])
    · exact Or.inr (hol_ext fun u => by rw [ev_toHol, h1 u u.2, map_zero])⟩
  exact NoZeroDivisors.to_isDomain _

/-! ### Closure properties -/

theorem Alg.add {φ ψ : ℂ → ℂ} (h : Alg U φ) (h' : Alg U ψ) : Alg U fun s => φ s + ψ s := by
  have := isDomain hU hc hne
  have k := h.1.add h'.1
  refine (alg_iff k).2 ?_
  rw [toHol_add h.1 h'.1 k]
  exact ((alg_iff h.1).1 h).add ((alg_iff h'.1).1 h')

theorem Alg.sub {φ ψ : ℂ → ℂ} (h : Alg U φ) (h' : Alg U ψ) : Alg U fun s => φ s - ψ s := by
  have := isDomain hU hc hne
  have k := h.1.sub h'.1
  refine (alg_iff k).2 ?_
  rw [toHol_sub h.1 h'.1 k]
  exact ((alg_iff h.1).1 h).sub ((alg_iff h'.1).1 h')

theorem Alg.mul {φ ψ : ℂ → ℂ} (h : Alg U φ) (h' : Alg U ψ) : Alg U fun s => φ s * ψ s := by
  have := isDomain hU hc hne
  have k := h.1.mul h'.1
  refine (alg_iff k).2 ?_
  rw [toHol_mul h.1 h'.1 k]
  exact ((alg_iff h.1).1 h).mul ((alg_iff h'.1).1 h')

omit hU hc hne in
theorem alg_const (c : ℂ) : Alg U fun _ => c := by
  refine ⟨differentiableOn_const c, X - C (C c), X_sub_C_ne_zero _, fun s _ => ?_⟩
  simp [val]

/-! ### Step 1. Algebraic functions -/

omit hc in
/-- An equation of the smallest degree. -/
theorem exists_minimal {φ : ℂ → ℂ} (h : Alg U φ) : ∃ F : ℂ[X][X], F ≠ 0 ∧
    (∀ s ∈ U, val F s (φ s) = 0) ∧ F.natDegree ≠ 0 ∧
      ∀ G : ℂ[X][X], G ≠ 0 → (∀ s ∈ U, val G s (φ s) = 0) → F.natDegree ≤ G.natDegree := by
  classical
  have hex : ∃ n, ∃ F : ℂ[X][X], F ≠ 0 ∧ (∀ s ∈ U, val F s (φ s) = 0) ∧ F.natDegree = n := by
    obtain ⟨-, F, hF, h0⟩ := h
    exact ⟨_, F, hF, h0, rfl⟩
  obtain ⟨F, hF, h0, hd⟩ := Nat.find_spec hex
  refine ⟨F, hF, h0, fun hz => ?_, fun G hG h1 => ?_⟩
  · obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 hz
    refine hF ?_
    rw [poly_zero hU hne (p := p) fun s hs => by simpa [val] using h0 s hs, C_0]
  · rw [hd]; exact Nat.find_min' hex ⟨G, hG, h1, rfl⟩

/-- A function that is not constantly `0` has finitely many zeros: the constant coefficient of
the minimal equation is not zero, and it vanishes at the zeros of `φ`. -/
theorem finite_zeros {φ : ℂ → ℂ} (h : Alg U φ) (h1 : ∃ s ∈ U, φ s ≠ 0) :
    {s ∈ U | φ s = 0}.Finite := by
  obtain ⟨F, hF, h0, -, hmin⟩ := exists_minimal hU hne h
  have := isDomain hU hc hne
  have hk : F.coeff 0 ≠ 0 := by
    intro hk
    obtain ⟨G, rfl⟩ := X_dvd_iff.2 hk
    have hG : G ≠ 0 := right_ne_zero_of_mul hF
    have h2 : toHol h.1 * aeval (toHol h.1) G = 0 := by
      refine hol_ext fun u => ?_
      rw [map_mul, aeval_apply, ev_toHol, map_zero]
      simpa [val] using h0 u u.2
    rcases mul_eq_zero.1 h2 with h2 | h2
    · obtain ⟨s, hs, h1⟩ := h1
      have := congrArg (ev ⟨s, hs⟩) h2
      rw [ev_toHol, map_zero] at this; exact h1 this
    · have := hmin G hG fun s hs => by
        have h3 := aeval_apply G (toHol h.1) ⟨s, hs⟩
        rw [h2, map_zero] at h3; exact h3.symm
      rw [natDegree_X_mul hG] at this
      omega
  refine ((F.coeff 0).roots.toFinset.finite_toSet).subset fun s hs => ?_
  have h2 := h0 s hs.1
  rw [hs.2, val, ← coeff_zero_eq_eval_zero, coeff_map] at h2
  simpa [hk] using h2

omit hU hc hne in
/-- Differentiate `F(s, φ(s))`. -/
theorem exists_deriv (F : ℂ[X][X]) : ∃ G : ℂ[X][X], ∀ (φ : ℂ → ℂ) (φ' s : ℂ), HasDerivAt φ φ' s →
    HasDerivAt (fun z => val F z (φ z)) (val G s (φ s) + val (derivative F) s (φ s) * φ') s := by
  induction F using Polynomial.induction_on' with
  | add F F' h h' =>
    obtain ⟨G, hG⟩ := h
    obtain ⟨G', hG'⟩ := h'
    refine ⟨G + G', fun φ φ' s hφ => ?_⟩
    have := (hG φ φ' s hφ).add (hG' φ φ' s hφ)
    simp only [val, derivative_add, Polynomial.map_add, eval_add] at this ⊢
    convert this using 1; ring
  | monomial n p =>
    refine ⟨monomial n (derivative p), fun φ φ' s hφ => ?_⟩
    have := (p.hasDerivAt s).mul (hφ.pow n)
    simp only [val, derivative_monomial, map_monomial, eval_monomial, coe_evalRingHom] at this ⊢
    convert this using 1
    simp; ring

/-- The derivative is algebraic: it is a rational expression in `s` and `φ`. -/
theorem Alg.deriv {φ : ℂ → ℂ} (h : Alg U φ) : Alg U (deriv φ) := by
  obtain ⟨F, hF, h0, hd, hmin⟩ := exists_minimal hU hne h
  have := isDomain hU hc hne
  obtain ⟨G, hG⟩ := exists_deriv F
  let R := Hol U
  let f : R := toHol h.1
  let d : R := toHol (h.1.deriv hU)
  -- the factor of `φ'` is not zero, because its degree is smaller
  have hF' : derivative F ≠ 0 := fun h => hd (derivative_eq_zero.1 h)
  have hne' : aeval f (derivative F) ≠ 0 := fun h2 => by
    have := hmin _ hF' fun s hs => by
      have := aeval_apply (derivative F) f ⟨s, hs⟩
      rw [h2, map_zero] at this; exact this.symm
    exact absurd (natDegree_derivative_lt hd) (not_lt.2 this)
  have hrel : aeval f G + aeval f (derivative F) * d = 0 := by
    refine hol_ext fun u => ?_
    rw [map_add, map_mul, aeval_apply, aeval_apply, map_zero, ev_toHol, ev_toHol]
    have h1 := hG φ _ u (h.1.differentiableAt (hU.mem_nhds u.2)).hasDerivAt
    refine h1.unique ((hasDerivAt_const (u : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds u.2] with s hs using h0 s hs
  -- so it is algebraic, in the field of fractions
  have hf : IsAlgebraic ℂ[X] f := (alg_iff h.1).1 h
  have hpoly (H : ℂ[X][X]) : IsAlgebraic ℂ[X] (aeval f H) := by
    change aeval f H ∈ Subalgebra.algebraicClosure ℂ[X] R
    rw [aeval_eq_sum_range]
    exact sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (show f ∈ _ from hf) k) _
  exact (alg_iff (h.1.deriv hU)).2 (isAlgebraic_quotient (hpoly G) (hpoly _) hne' hrel)

theorem Alg.iteratedDeriv {φ : ℂ → ℂ} (h : Alg U φ) (k : ℕ) : Alg U (iteratedDeriv k φ) := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU hc hne

omit hne in
/-- If a derivative vanishes, the function is a polynomial. -/
theorem polynomial_of_iteratedDeriv {k : ℕ} : ∀ {φ : ℂ → ℂ}, DifferentiableOn ℂ φ U →
    (∀ s ∈ U, iteratedDeriv k φ s = 0) → ∃ p : ℂ[X], ∀ s ∈ U, φ s = p.eval s := by
  induction k with
  | zero => exact fun {φ} _ h0 => ⟨0, fun s hs => by simpa using h0 s hs⟩
  | succ k ih =>
    intro φ h h0
    obtain ⟨p, hp⟩ := ih (h.deriv hU) fun s hs => by rw [← iteratedDeriv_succ']; exact h0 s hs
    -- a polynomial with the derivative `p`
    let q : ℂ[X] := ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i / (i + 1)) * X ^ (i + 1)
    have hq : derivative q = p := by
      rw [derivative_sum]
      conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
      congr 2
      push_cast
      exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero i)
    obtain ⟨c, hc'⟩ := hU.exists_is_const_of_deriv_eq_zero hc (h.sub q.differentiable.differentiableOn)
      fun s hs => by
        rw [deriv_sub (h.differentiableAt (hU.mem_nhds hs)) q.differentiable.differentiableAt, hp s hs, q.deriv,
          hq, sub_self]; rfl
    exact ⟨q + C c, fun s hs => by
      have := hc' s hs
      simp only [Pi.sub_apply] at this
      rw [eval_add, eval_C, ← this]; ring⟩

end

/-! ### Step 2. Small derivatives -/

/-- The set `U_T` of all `s` with `|s| > T` and `Re s > 0`. -/
def Dom (T : ℝ) : Set ℂ := {s | T < ‖s‖ ∧ 0 < s.re}

theorem dom_open (T : ℝ) : IsOpen (Dom T) :=
  IsOpen.and (isOpen_lt continuous_const continuous_norm)
    (isOpen_lt continuous_const Complex.continuous_re)

theorem real_mem {T x : ℝ} (hx : T < x) (h0 : 0 < x) : (x : ℂ) ∈ Dom T :=
  ⟨by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le], by simpa using h0⟩

theorem small_derivatives {T : ℝ} (hT : 0 < T) (hc : IsPreconnected (Dom T)) {φ : ℂ → ℂ}
    (h : Alg (Dom T) φ) {c : ℝ} {m : ℕ} (hb : ∀ s ∈ Dom T, ‖φ s‖ ≤ c * ‖s‖ ^ m)
    (hφ : ¬ ∃ p : ℂ[X], ∀ s ∈ Dom T, φ s = p.eval s) :
    ∃ c' T' : ℝ, 2 * T ≤ T' ∧ 0 < c' ∧ ∀ s : ℝ, T' ≤ s →
      0 < ‖iteratedDeriv (m + 1) φ s‖ ∧ ‖iteratedDeriv (m + 1) φ s‖ ≤ c' / s := by
  have hne : (Dom T).Nonempty := ⟨((T + 1 : ℝ) : ℂ), real_mem (by linarith) (by linarith)⟩
  -- the derivative is not zero and has finitely many zeros
  have hz : ∃ s ∈ Dom T, iteratedDeriv (m + 1) φ s ≠ 0 := by
    by_contra! h0
    exact hφ (polynomial_of_iteratedDeriv (dom_open T) hc h.1 h0)
  have hfin := finite_zeros (dom_open T) hc hne (h.iteratedDeriv (dom_open T) hc hne (m + 1)) hz
  obtain ⟨b, hbound⟩ := (hfin.isBounded).exists_norm_le
  have hc0 : 0 ≤ c := by
    obtain ⟨s, hs⟩ := hne
    have h1 : 0 < ‖s‖ ^ m := pow_pos (hT.trans hs.1) m
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb s hs)) h1
  let d : ℝ := (m + 1).factorial * (c * (3 / 2) ^ m) * 2 ^ (m + 1)
  refine ⟨d + 1, max (2 * T + 1) (b + 1), by linarith [le_max_left (2 * T + 1) (b + 1)],
    by positivity, fun s hs => ?_⟩
  have hs1 : 2 * T + 1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : b + 1 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨norm_pos_iff.2 fun h0 => ?_, ?_⟩
  · have := hbound _ ⟨real_mem (by linarith) hs0, h0⟩
    rw [hsn] at this; linarith
  -- the disc around `s` with the radius `s / 2`
  have hdisc : ∀ z ∈ Metric.closedBall (s : ℂ) (s / 2), z ∈ Dom T ∧ ‖z‖ ≤ 3 / 2 * s := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have h1 : s - s / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (s : ℂ) z
      rw [hsn, norm_sub_rev] at this; linarith
    have h2 : ‖z‖ ≤ s + s / 2 := by
      have := norm_sub_norm_le z (s : ℂ)
      rw [hsn] at this; linarith
    have h3 : s / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - s)).trans hz
      rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this; linarith
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hball : Metric.ball (s : ℂ) (s / 2) ⊆ Dom T := fun z hz =>
    (hdisc z (Metric.ball_subset_closedBall hz)).1
  have hdiff : DiffContOnCl ℂ φ (Metric.ball (s : ℂ) (s / 2)) :=
    ⟨h.1.mono hball, h.1.continuousOn.mono fun z hz =>
      (hdisc z (Metric.closure_ball_subset_closedBall hz)).1⟩
  have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (m + 1)
    (by positivity : 0 < s / 2) hdiff (C := c * (3 / 2 * s) ^ m) fun z hz => by
      obtain ⟨h1, h2⟩ := hdisc z (Metric.sphere_subset_closedBall hz)
      exact (hb z h1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h2 m) hc0)
  refine hest.trans ?_
  have : (m + 1).factorial * (c * (3 / 2 * s) ^ m) / (s / 2) ^ (m + 1) = d / s := by
    simp only [d, mul_pow, div_pow, pow_succ]; field_simp
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) hs0.le

end Arche.Lessons.MissingAlgebra.Parameters.AlgebraicFunctions
