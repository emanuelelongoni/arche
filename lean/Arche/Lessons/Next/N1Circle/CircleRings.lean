import Arche.Lessons.Next.N1Circle.Degree
import Arche.Lessons.Next.N1Circle.Localisation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The rings of the circle over the complex and over the real numbers

Step 1 of the proof of `ring.circle.sphere`: the ring `C_K = K[x,y]/(x² + y² - 1)` is the ring of
Laurent polynomials for `K = ℂ`, and the ring of real trigonometric polynomials for `K = ℝ`.
-/

namespace Arche.Lessons.Next.N1Circle.CircleRings

open MvPolynomial (X)

noncomputable section

/-- The ring `C_K = K[x,y]/(x² + y² - 1)`. -/
abbrev Circ (K : Type*) [Field K] := MvPolynomial (Fin 2) K ⧸
  Ideal.span {(X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) K)}

/-- The element of `C_K` that a polynomial represents. -/
def mk {K : Type*} [Field K] : MvPolynomial (Fin 2) K →+* Circ K := Ideal.Quotient.mk _

theorem circle_eq {K : Type*} [Field K] : mk (X 0) ^ 2 + mk (X 1) ^ 2 = (1 : Circ K) := by
  have : mk (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_sub, map_add, map_pow, map_pow, map_one] at this
  exact sub_eq_zero.mp this

/-! ## The complex numbers -/

section Complex

open LaurentPolynomial (T)

/-- The constants of `C_ℂ`. -/
def const : ℂ →+* Circ ℂ := mk.comp MvPolynomial.C

theorem const_I : const Complex.I * const Complex.I = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

/-- `u = x + iy` is a unit with the inverse `x - iy`. -/
def uUnit : (Circ ℂ)ˣ where
  val := mk (X 0) + const Complex.I * mk (X 1)
  inv := mk (X 0) - const Complex.I * mk (X 1)
  val_inv := by linear_combination circle_eq (K := ℂ) - mk (X 1) ^ 2 * const_I
  inv_val := by linear_combination circle_eq (K := ℂ) - mk (X 1) ^ 2 * const_I

/-- The map `ℂ[X, X⁻¹] → C_ℂ` with `X ↦ u`. -/
def toCirc : LaurentPolynomial ℂ →+* Circ ℂ := LaurentPolynomial.eval₂ const uUnit

/-- The map `C_ℂ → ℂ[X, X⁻¹]` with `x ↦ (X + X⁻¹)/2` and `y ↦ (X - X⁻¹)/(2i)`. -/
def ofCirc : Circ ℂ →+* LaurentPolynomial ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom LaurentPolynomial.C
    ![LaurentPolynomial.C (1 / 2) * (T 1 + T (-1)),
      LaurentPolynomial.C (1 / (2 * Complex.I)) * (T 1 - T (-1))]) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    have h1 : (T 1 : LaurentPolynomial ℂ) * T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have h2 : LaurentPolynomial.C (1 / 2 : ℂ) * 2 = 1 := by
      rw [← map_ofNat LaurentPolynomial.C 2, ← map_mul]; norm_num
    have h3 : LaurentPolynomial.C (1 / (2 * Complex.I)) ^ 2 =
        -LaurentPolynomial.C (1 / 2 : ℂ) ^ 2 := by
      rw [← map_pow, ← map_pow, ← map_neg]
      congr 1
      rw [div_pow, mul_pow, Complex.I_sq]; norm_num
    have : MvPolynomial.eval₂Hom LaurentPolynomial.C
        ![LaurentPolynomial.C (1 / 2) * (T 1 + T (-1)),
          LaurentPolynomial.C (1 / (2 * Complex.I)) * (T 1 - T (-1))]
        (X 0 ^ 2 + X 1 ^ 2 - 1) = 0 := by
      simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h3]
      linear_combination (4 * LaurentPolynomial.C (1 / 2 : ℂ) ^ 2) * h1 +
        (LaurentPolynomial.C (1 / 2 : ℂ) * 2 + 1) * h2
    rw [this, zero_mul])

@[simp] theorem ofCirc_mk (p : MvPolynomial (Fin 2) ℂ) : ofCirc (mk p) =
    MvPolynomial.eval₂ LaurentPolynomial.C
      ![LaurentPolynomial.C (1 / 2) * (T 1 + T (-1)),
        LaurentPolynomial.C (1 / (2 * Complex.I)) * (T 1 - T (-1))] p := rfl

theorem toCirc_ofCirc : toCirc.comp ofCirc = RingHom.id _ := by
  have h2 : const (1 / 2) * 2 = 1 := by
    rw [← map_ofNat const 2, ← map_mul]; norm_num
  have h3 : const (1 / (2 * Complex.I)) * const Complex.I = const (1 / 2) := by
    rw [← map_mul]; congr 1; field_simp
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
  · change toCirc (ofCirc (mk (MvPolynomial.C c))) = mk (MvPolynomial.C c)
    simp [toCirc, const]
  · change toCirc (ofCirc (mk (X i))) = mk (X i)
    fin_cases i
    · simp only [Fin.zero_eta, ofCirc_mk, MvPolynomial.eval₂_X, Matrix.cons_val_zero, toCirc,
        map_mul, map_add, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one,
        zpow_neg_one]
      change const (1 / 2) * ((mk (X 0) + const Complex.I * mk (X 1)) +
        (mk (X 0) - const Complex.I * mk (X 1))) = _
      linear_combination mk (X 0) * h2
    · simp only [Fin.mk_one, ofCirc_mk, MvPolynomial.eval₂_X, Matrix.cons_val_one, toCirc,
        map_mul, map_sub, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one,
        zpow_neg_one, Matrix.cons_val_fin_one]
      change const (1 / (2 * Complex.I)) * ((mk (X 0) + const Complex.I * mk (X 1)) -
        (mk (X 0) - const Complex.I * mk (X 1))) = _
      linear_combination mk (X 1) * h2 + 2 * mk (X 1) * h3

theorem ofCirc_toCirc : ofCirc.comp toCirc = RingHom.id _ := by
  have hu : ofCirc (mk (X 0) + const Complex.I * mk (X 1)) = T 1 := by
    have h : const Complex.I = mk (MvPolynomial.C Complex.I) := rfl
    have h2 : LaurentPolynomial.C (1 / 2 : ℂ) * 2 = 1 := by
      rw [← map_ofNat LaurentPolynomial.C 2, ← map_mul]; norm_num
    have h3 : LaurentPolynomial.C Complex.I * LaurentPolynomial.C (1 / (2 * Complex.I)) =
        LaurentPolynomial.C (1 / 2 : ℂ) := by
      rw [← map_mul]; congr 1; field_simp
    rw [h, map_add, map_mul]
    simp only [ofCirc_mk, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination T 1 * h2 + (T 1 - T (-1)) * h3
  have := Localisation.laurent_fractions ℂ
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
    (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · change ofCirc (toCirc (Polynomial.toLaurent (Polynomial.C c))) = Polynomial.toLaurent _
    rw [Polynomial.toLaurent_C, toCirc, LaurentPolynomial.eval₂_C]
    change ofCirc (mk (MvPolynomial.C c)) = _
    simp
  · change ofCirc (toCirc (Polynomial.toLaurent Polynomial.X)) = Polynomial.toLaurent _
    rw [Polynomial.toLaurent_X, toCirc, LaurentPolynomial.eval₂_T, zpow_one]
    exact hu

/-- Step 1. `C_ℂ` is the ring of Laurent polynomials. -/
def complexIso : LaurentPolynomial ℂ ≃+* Circ ℂ :=
  RingEquiv.ofRingHom toCirc ofCirc toCirc_ofCirc ofCirc_toCirc

/-- Step 1. `C_ℂ` is a principal ideal domain. -/
theorem complex_pid : IsDomain (Circ ℂ) ∧ IsPrincipalIdealRing (Circ ℂ) := by
  obtain ⟨h1, h2⟩ := Localisation.laurent_pid ℂ
  exact ⟨complexIso.symm.toMulEquiv.isDomain _,
    IsPrincipalIdealRing.of_surjective complexIso.toRingHom complexIso.surjective⟩

theorem complex_unique : UniqueFactorizationMonoid (Circ ℂ) := by
  obtain ⟨_, _⟩ := complex_pid
  infer_instance

end Complex

/-! ## The real numbers -/

section Real

/-- The map `ℝ[x,y] → T` with `x ↦ cos t` and `y ↦ sin t`. -/
def evalTrig : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Trig := MvPolynomial.aeval ![cos 1, sin 1]

theorem evalTrig_surjective : Function.Surjective evalTrig := by
  rw [← AlgHom.range_eq_top, evalTrig, ← Algebra.adjoin_range_eq_range_aeval,
    ← Degree.adjoin_eq_top]
  congr 1
  ext f
  simp [or_comm]

/-- The map `C_ℝ → T` with `x ↦ cos t` and `y ↦ sin t`. -/
def toTrig : Circ ℝ →+* Trig := Ideal.Quotient.lift _ evalTrig.toRingHom (by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  have : evalTrig (X 0 ^ 2 + X 1 ^ 2 - 1) = 0 := by
    simp [evalTrig, Degree.circle]
  change evalTrig _ = 0
  rw [map_mul, this, zero_mul])

theorem toTrig_surjective : Function.Surjective toTrig :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ evalTrig_surjective

/-- The element `p(x)` of `C_ℝ`. -/
def inX : Polynomial ℝ →+* Circ ℝ := Polynomial.eval₂RingHom (mk.comp MvPolynomial.C) (mk (X 0))

/-- Each element of `C_ℝ` is `p(x) + q(x) y`, because `y² = 1 - x²`. -/
theorem normal_form (f : Circ ℝ) : ∃ p q : Polynomial ℝ, f = inX p + inX q * mk (X 1) := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
  change ∃ p q : Polynomial ℝ, mk F = inX p + inX q * mk (X 1)
  have hX : inX Polynomial.X = mk (X 0) := by simp [inX]
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 0, by simp [inX]⟩
  | add F G hF hG =>
    obtain ⟨p, q, h⟩ := hF
    obtain ⟨p', q', h'⟩ := hG
    exact ⟨p + p', q + q', by rw [map_add, h, h', map_add, map_add]; ring⟩
  | mul_X F i hF =>
    obtain ⟨p, q, h⟩ := hF
    fin_cases i
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      simp only [Fin.zero_eta, map_mul, hX, h]
      ring
    · refine ⟨q * (1 - Polynomial.X ^ 2), p, ?_⟩
      simp only [Fin.mk_one, map_mul, map_sub, map_pow, map_one, hX, h]
      linear_combination inX q * circle_eq (K := ℝ)

theorem val_toTrig (p q : Polynomial ℝ) (t : ℝ) :
    val t (toTrig (inX p + inX q * mk (X 1))) =
      ((p.eval (Real.cos t) + q.eval (Real.cos t) * Real.sin t : ℝ) : ℂ) := by
  have hy : toTrig (mk (X 1)) = sin 1 := by
    change evalTrig (X 1) = _
    simp [evalTrig]
  have hp (p : Polynomial ℝ) : val t (toTrig (inX p)) = ((p.eval (Real.cos t) : ℝ) : ℂ) := by
    let v : Trig →+* ℂ := (val t).comp Trig.val.toRingHom
    have : (v.comp toTrig).comp inX = Complex.ofRealHom.comp (Polynomial.evalRingHom (Real.cos t)) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · change val t (toTrig (inX (Polynomial.C a))) = _
        have h : toTrig (inX (Polynomial.C a)) = algebraMap ℝ Trig a := by
          rw [inX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          exact evalTrig.commutes a
        rw [h, algebraMap_coe, val_C]
        simp
      · change val t (toTrig (inX Polynomial.X)) = _
        have h : toTrig (inX Polynomial.X) = cos 1 := by
          rw [inX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          change evalTrig (X 0) = _
          simp [evalTrig]
        rw [h, val_cos]
        simp
    exact congrArg (fun g : Polynomial ℝ →+* ℂ => g p) this
  rw [map_add, map_mul, hy, Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul, hp, hp,
    val_sin]
  push_cast
  ring_nf

/-- Polynomials that vanish at `cos t` whenever `sin t ≠ 0` are `0`. -/
theorem eq_zero_of_cos {p : Polynomial ℝ} (h : ∀ t, Real.sin t ≠ 0 → p.eval (Real.cos t) = 0) :
    p = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun x hx => ?_)
  have := h (Real.arccos x) (by
    rw [Real.sin_arccos]
    exact (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne')
  rwa [Real.cos_arccos hx.1.le hx.2.le] at this

/-- Step 1. If `p(cos t) + q(cos t) sin t` is the zero function, put `-t` for `t`. -/
theorem toTrig_injective : Function.Injective toTrig := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨p, q, rfl⟩ := normal_form f
  have h1 (t : ℝ) : p.eval (Real.cos t) + q.eval (Real.cos t) * Real.sin t = 0 := by
    have := val_toTrig p q t
    rw [hf, Subalgebra.coe_zero, map_zero] at this
    exact_mod_cast this.symm
  have h2 (t : ℝ) : p.eval (Real.cos t) - q.eval (Real.cos t) * Real.sin t = 0 := by
    have := h1 (-t)
    rw [Real.cos_neg, Real.sin_neg] at this
    linear_combination this
  have hp : p = 0 := eq_zero_of_cos fun t _ => by linear_combination (h1 t + h2 t) / 2
  have hq : q = 0 := eq_zero_of_cos fun t ht =>
    (mul_eq_zero.mp (by linear_combination (h1 t - h2 t) / 2)).resolve_right ht
  simp [hp, hq]

/-- Step 1. `C_ℝ` is the ring `T` of real trigonometric polynomials. -/
def realIso : Circ ℝ ≃+* Trig :=
  RingEquiv.ofBijective toTrig ⟨toTrig_injective, toTrig_surjective⟩

/-- In `T` factorisation is not unique, by the factorisations of `sin 2t`: the irreducible element
`sin t` divides `(cos t + sin t - 1)(cos t + sin t + 1)` and neither factor. -/
theorem trig_not_unique : ¬ UniqueFactorizationMonoid Trig := by
  intro _
  obtain ⟨-, irr, -, -, -, -, np⟩ := Degree.sine
  exact np irr.prime

theorem real_not_unique : ¬ UniqueFactorizationMonoid (Circ ℝ) := fun h =>
  trig_not_unique (realIso.toMulEquiv.uniqueFactorizationMonoid h)

end Real

end

end Arche.Lessons.Next.N1Circle.CircleRings
