import Arche.Lessons.Rings.Eisenstein
import Arche.Lessons.Rings.GaussTransfer

namespace Arche.EisensteinElements
open Polynomial Arche.EisensteinDivisibility

variable {R : Type*} [CommRing R] [IsDomain R]

theorem monomialProduct (g h : R[X]) (c : R) (n : ℕ) (hc : c ≠ 0)
    (e : g*h = C c * X^n) :
    ∃ (i j : ℕ) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ g = C a * X^i ∧ h = C b * X^j ∧ i+j=n :=
  single_terms g h c n hc e

def NoSplit (f : R[X]) : Prop :=
  ¬ ∃ g h : R[X], g.degree < f.natDegree ∧ h.degree < f.natDegree ∧ f = g * h

theorem primitiveIrr {f : R[X]} (hd : 0 < f.natDegree) (prim : f.IsPrimitive)
    (ns : NoSplit f) : Irreducible f := by
  refine (Arche.GaussTransfer.baseIff hd).mpr ⟨prim,?_⟩
  rintro ⟨g,h,e,dg,dh⟩
  exact ns ⟨g,h,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr dg),
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr dh),e⟩

theorem element {p : R} {f : R[X]} (hp : Prime p) (hd : 0 < f.natDegree)
    (top : ¬ p ∣ f.leadingCoeff) (low : ∀ i, i < f.natDegree → p ∣ f.coeff i)
    (sq : ¬ p^2 ∣ f.coeff 0) :
    NoSplit f ∧ ((∀ d : R, (∀ i, d ∣ f.coeff i) → IsUnit d) → Irreducible f) := by
  have ns : NoSplit f := by
    apply eisenstein R (Ideal.span {p}) ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
      f.natDegree f le_rfl
    · exact fun h => top (Ideal.mem_span_singleton.mp h)
    · exact fun i hi => Ideal.mem_span_singleton.mpr (low i hi)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact sq
  exact ⟨ns,fun h => primitiveIrr hd (fun d e => h d ((C_dvd_iff_dvd_coeff d f).mp e)) ns⟩

theorem applyElement {p : R} {f : R[X]} {n : ℕ} (hp : Prime p) (hn : 0 < n)
    (deg : f.natDegree = n) (top : ¬ p ∣ f.coeff n)
    (low : ∀ i, i < n → p ∣ f.coeff i) (sq : ¬ p^2 ∣ f.coeff 0)
    (prim : f.IsPrimitive) : Irreducible f := by
  subst n
  exact (element hp hn top low sq).2 fun d h => prim d ((C_dvd_iff_dvd_coeff d f).mpr h)

theorem noSquare {p : R} (hp : Prime p) : ¬ p^2 ∣ p := by
  rintro ⟨u,e⟩
  rw [pow_two,mul_assoc] at e
  exact hp.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp.ne_zero ((mul_one p).trans e)).symm)

theorem binomial {p : R} (hp : Prime p) {n : ℕ} (hn : 0 < n) :
    (X^n - C p).natDegree = n ∧ Irreducible (X^n - C p) := by
  have d : (X^n - C p).natDegree = n := natDegree_X_pow_sub_C ..
  refine ⟨d,applyElement hp hn d ?_ ?_ ?_ (monic_X_pow_sub_C _ hn.ne').isPrimitive⟩
  · simpa [coeff_X_pow,coeff_C, hn.ne'] using (mt isUnit_of_dvd_one hp.not_isUnit)
  · intro i hi
    simp [coeff_X_pow, coeff_C, hi.ne]
    split <;> simp
  · simpa [coeff_X_pow,coeff_C,hn.ne', hn.ne] using noSquare hp

end Arche.EisensteinElements
