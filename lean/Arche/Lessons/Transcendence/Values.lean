import Mathlib
import Arche.Lessons.Transcendence.LindemannWeierstrass

namespace Arche.Lessons.Transcendence.Values
open Complex

private lemma two {x y a b : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (hne : x ≠ y) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hn : a ≠ 0 ∨ b ≠ 0) :
    a * exp x + b * exp y ≠ 0 := by
  have H := LindemannWeierstrass.linear ![x,y] ![a,b]
    (by intro i; fin_cases i <;> simp [hx,hy])
    (by intro i; fin_cases i <;> simp [ha,hb])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hne,hne.symm])
    (by rcases hn with h|h; exact ⟨0,h⟩; exact ⟨1,h⟩)
  simpa [Fin.sum_univ_two] using H

private lemma distinct {z : ℂ} (hz : z ≠ 0) : z ≠ -z := by
  intro e
  exact hz ((mul_eq_zero.mp (show (2 : ℂ)*z = 0 by linear_combination e)).resolve_left
    (by norm_num))

private lemma three {z b c : ℂ} (hz : IsAlgebraic ℚ z) (hne : z ≠ 0)
    (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) :
    exp z + b * exp (-z) + c ≠ 0 := by
  have H := LindemannWeierstrass.linear ![z,-z,0] ![1,b,c]
    (by intro i; fin_cases i <;> simp [hz,hz.neg,isAlgebraic_zero])
    (by intro i; fin_cases i <;> simp [hb,hc,isAlgebraic_one])
    (by intro i j; fin_cases i <;> fin_cases j <;>
      simp [hne,hne.symm,distinct hne,(distinct hne).symm])
    ⟨0,one_ne_zero⟩
  simpa [Fin.sum_univ_three] using H

/-- nt.transc.values.proof (a). Each algebraic value gives a forbidden relation. -/
theorem values {z : ℂ} (hz : IsAlgebraic ℚ z) (hne : z ≠ 0) :
    Transcendental ℚ (exp z) ∧ Transcendental ℚ (sin z) ∧
    Transcendental ℚ (cos z) ∧ Transcendental ℚ (tan z) := by
  have hi := (isIntegral_I ℚ).isAlgebraic
  have hw := hz.mul hi
  have hn := mul_ne_zero hne I_ne_zero
  have h2 : IsAlgebraic ℚ (2:ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  have he : Transcendental ℚ (exp z) := by
    intro h
    exact two hz isAlgebraic_zero hne isAlgebraic_one h.neg (.inl one_ne_zero) (by simp)
  have hs : Transcendental ℚ (sin z) := by
    intro h
    apply three hw hn isAlgebraic_one.neg ((h2.mul hi).mul h).neg
    rw [sin,neg_mul z I]
    linear_combination (exp (z*I) - exp (-(z*I))) * I_sq
  have hc : Transcendental ℚ (cos z) := by
    intro h
    apply three hw hn isAlgebraic_one (h2.mul h).neg
    rw [cos,neg_mul]
    ring
  refine ⟨he,hs,hc,?_⟩
  intro h
  have hcos : cos z ≠ 0 := fun e => hc (e.symm ▸ isAlgebraic_zero)
  have hcoeff : 1 - I*tan z ≠ 0 ∨ -(1 + I*tan z) ≠ 0 := by
    by_contra! h'
    have : (2 : ℂ) = 0 := by linear_combination h'.1 - h'.2
    norm_num at this
  apply two hw hw.neg (distinct hn) (isAlgebraic_one.sub (hi.mul h))
    (isAlgebraic_one.add (hi.mul h)).neg hcoeff
  have ht := div_mul_cancel₀ (sin z) hcos
  rw [← tan_eq_sin_div_cos,cos,sin,neg_mul] at ht
  linear_combination -2 * I * ht + (exp (z*I) - exp (-(z*I))) * I_sq

/-- nt.transc.values.proof (b). A nonzero logarithm of an algebraic number. -/
theorem logarithm {a w : ℂ} (_ha : a ≠ 0) (h : IsAlgebraic ℚ a)
    (e : exp w = a) (hw : w ≠ 0) : Transcendental ℚ w := by
  intro hw'
  exact (values hw' hw).1 (e.symm ▸ h)

theorem realAlg {x : ℝ} : IsAlgebraic ℚ (x : ℂ) ↔ IsAlgebraic ℚ x :=
  by
    simpa only [show (algebraMap ℝ ℂ) x = (x : ℂ) from rfl] using
      (isAlgebraic_algebraMap_iff (R := ℚ) (a := x) (algebraMap ℝ ℂ).injective)

/-- nt.transc.values.proof (b), the example of log 2. -/
theorem logTwo : Transcendental ℚ (Real.log 2) := by
  intro h
  have e : exp (Real.log 2 : ℝ) = 2 := by rw [← ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  apply logarithm (by norm_num : (2:ℂ) ≠ 0)
    (by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)) e _ (realAlg.mpr h)
  exact ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'

/-- nt.transc.values.proof (c). Euler's identity gives transcendence of π. -/
theorem piTrans : Transcendental ℚ Real.pi := by
  have ht := logarithm (neg_ne_zero.mpr one_ne_zero) isAlgebraic_one.neg exp_pi_mul_I
    (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero)
  exact fun h => ht ((realAlg.mpr h).mul (isIntegral_I ℚ).isAlgebraic)

-- Use the quadratic-tower description of constructible real lengths.
inductive Tower : IntermediateField ℚ ℝ → Prop
  | start : Tower ⊥
  | step {F : IntermediateField ℚ ℝ} (E : IntermediateField F ℝ) :
      Tower F → Module.finrank F E = 2 → Tower (E.restrictScalars ℚ)

private lemma algebraic {F : IntermediateField ℚ ℝ} (h : Tower F) :
    FiniteDimensional ℚ F := by
  induction h with
  | start => exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_bot]; decide)
  | @step F E _ he ih =>
    have := Module.finite_of_finrank_pos (show 0 < Module.finrank F E by omega)
    have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun r => by
      simp
    have hfin : Module.Finite ℚ E := Module.Finite.trans F E
    exact hfin

/-- nt.transc.values.proof (c). With the radius as unit, the required length
is transcendental and no side in a real quadratic tower has the required area. -/
theorem circle : Transcendental ℚ (Real.sqrt Real.pi) ∧
    ∀ F : IntermediateField ℚ ℝ, Tower F → ∀ x ∈ F, x^2 ≠ Real.pi := by
  constructor
  · intro h
    apply piTrans
    simpa [Real.sq_sqrt Real.pi_pos.le] using h.pow 2
  · intro F h x hx e
    have := algebraic h
    have hx' : IsAlgebraic ℚ x :=
      (isAlgebraic_algHom_iff F.val F.val.injective).mpr
        (IsAlgebraic.of_finite ℚ (⟨x,hx⟩ : F))
    exact piTrans (e ▸ hx'.pow 2)

/-- nt.transc.values.proof. All value assertions, the logarithm example,
and the obstruction to squaring a unit circle in a quadratic tower. -/
theorem allValues :
    (∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 →
      Transcendental ℚ (exp z) ∧ Transcendental ℚ (sin z) ∧
      Transcendental ℚ (cos z) ∧ Transcendental ℚ (tan z)) ∧
    (∀ a w : ℂ, a ≠ 0 → IsAlgebraic ℚ a → exp w = a → w ≠ 0 → Transcendental ℚ w) ∧
    Transcendental ℚ (Real.log 2) ∧ Transcendental ℚ Real.pi ∧
    Transcendental ℚ (Real.sqrt Real.pi) ∧
    ∀ F : IntermediateField ℚ ℝ, Tower F → ∀ x ∈ F, x^2 ≠ Real.pi :=
  ⟨fun _ => values, fun _ _ => logarithm, logTwo, piTrans, circle⟩

end Arche.Lessons.Transcendence.Values

