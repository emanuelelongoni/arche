import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic

/-! The algebra in `geo.riemann-surfaces.algebraic.proof`: Gauss's lemma, the identity
`A F + B F_y = r(x)`, common zeros, and the interpolation formula. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicPoly
noncomputable section
open Polynomial

variable {F : ℂ[X][X]}

lemma gauss (hF : Irreducible F) (hd : F.natDegree ≠ 0) :
    Irreducible (F.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
  ((hF.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map).mp hF

lemma inj : Function.Injective (algebraMap ℂ[X] (RatFunc ℂ)) :=
  IsFractionRing.injective _ _

lemma deg (G : ℂ[X][X]) : (G.map (algebraMap ℂ[X] (RatFunc ℂ))).natDegree = G.natDegree :=
  natDegree_map_eq_of_injective inj G

lemma nz {G : ℂ[X][X]} (h : G ≠ 0) : G.map (algebraMap ℂ[X] (RatFunc ℂ)) ≠ 0 :=
  (Polynomial.map_ne_zero_iff inj).mpr h

/-- A polynomial over the field of rational functions has a common denominator. -/
lemma clear (P : (RatFunc ℂ)[X]) : ∃ (b : ℂ[X]) (A : ℂ[X][X]), b ≠ 0 ∧
    A.map (algebraMap ℂ[X] (RatFunc ℂ)) = C (algebraMap ℂ[X] (RatFunc ℂ) b) * P := by
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) P
  refine ⟨b, _, nonZeroDivisors.ne_zero hb, e.trans ?_⟩
  ext n
  simp [Algebra.smul_def]

/-- An irreducible `F` that does not divide `H` over `ℂ(x)` has no common factor with it, and
clearing denominators gives a polynomial identity. -/
lemma bezout (hF : Irreducible F) (hd : F.natDegree ≠ 0) (H : ℂ[X][X])
    (h : ¬ F.map (algebraMap ℂ[X] (RatFunc ℂ)) ∣ H.map (algebraMap ℂ[X] (RatFunc ℂ))) :
    ∃ (A B : ℂ[X][X]) (r : ℂ[X]), r ≠ 0 ∧ A * F + B * H = C r := by
  obtain ⟨u, v, huv⟩ := ((gauss hF hd).coprime_iff_not_dvd).mpr h
  obtain ⟨a, A, ha, hA⟩ := clear u
  obtain ⟨b, B, hb, hB⟩ := clear v
  refine ⟨C b * A, C a * B, a * b, mul_ne_zero ha hb, ?_⟩
  apply map_injective _ inj
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hA, hB, map_mul]
  linear_combination (C (algebraMap ℂ[X] (RatFunc ℂ) a) * C (algebraMap ℂ[X] (RatFunc ℂ) b)) * huv

/-- `F` and its derivative have no common factor. -/
lemma derivative_identity (hF : Irreducible F) (hd : F.natDegree ≠ 0) :
    ∃ (A B : ℂ[X][X]) (r : ℂ[X]), r ≠ 0 ∧ A * F + B * derivative F = C r := by
  refine bezout hF hd _ fun h => ?_
  have h0 : derivative F ≠ 0 := fun h => hd (derivative_eq_zero.mp h)
  have := natDegree_le_of_dvd h (nz h0)
  rw [deg, deg] at this
  have := natDegree_derivative_lt hd
  omega

/-- If `H ≠ 0` has a common zero with `F` over infinitely many `a`, then `F` divides it over
`ℂ(x)`, so its degree is not smaller. -/
lemma degree_le (hF : Irreducible F) (hd : F.natDegree ≠ 0) {H : ℂ[X][X]} (h0 : H ≠ 0)
    (inf : {a : ℂ | ∃ b, F.evalEval a b = 0 ∧ H.evalEval a b = 0}.Infinite) :
    F.natDegree ≤ H.natDegree := by
  by_contra hlt
  obtain ⟨A, B, r, hr, e⟩ := bezout hF hd H fun h => by
    have := natDegree_le_of_dvd h (nz h0)
    rw [deg, deg] at this
    omega
  refine inf (r.roots.toFinset.finite_toSet.subset ?_)
  rintro a ⟨b, h1, h2⟩
  have := congrArg (evalEval a b) e
  rw [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, evalEval_C] at this
  simpa [hr] using this.symm

/-- `F(a, ·)` as a polynomial in one unknown. -/
abbrev spec (F : ℂ[X][X]) (a : ℂ) : ℂ[X] := F.map (evalRingHom a)

lemma eval_spec (a b : ℂ) : (spec F a).eval b = F.evalEval a b := map_evalRingHom_eval a b F

lemma spec_degree {a : ℂ} (h : F.leadingCoeff.eval a ≠ 0) : (spec F a).natDegree = F.natDegree :=
  natDegree_map_of_leadingCoeff_ne_zero _ h

lemma spec_ne {a : ℂ} (h : F.leadingCoeff.eval a ≠ 0) : spec F a ≠ 0 := fun e => by
  have := congrArg (fun P : ℂ[X] => P.coeff F.natDegree) e
  simp only [spec, coeff_map, coe_evalRingHom, coeff_zero] at this
  exact h this

/-- For no `a` the polynomial `F(a, ·)` is `0`. -/
lemma spec_ne_zero (hF : Irreducible F) (hd : F.natDegree ≠ 0) (a : ℂ) : spec F a ≠ 0 := by
  intro h
  have dv : C (X - C a) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    rw [dvd_iff_isRoot]
    simpa using congrArg (fun P : ℂ[X] => P.coeff n) h
  exact (irreducible_X_sub_C a).not_isUnit ((hF.isPrimitive hd) _ dv)

lemma zeros_finite (hF : Irreducible F) (hd : F.natDegree ≠ 0) (a : ℂ) :
    {b | F.evalEval a b = 0}.Finite := by
  have := spec_ne_zero hF hd a
  refine (spec F a).roots.toFinset.finite_toSet.subset fun b hb => ?_
  simpa [this, eval_spec] using hb

/-- Where the leading coefficient and `r` do not vanish there are `d` different solutions. -/
lemma zeros_card {A B : ℂ[X][X]} {r : ℂ[X]} (e : A * F + B * derivative F = C r) {a : ℂ}
    (h : F.leadingCoeff.eval a ≠ 0) (hr : r.eval a ≠ 0) :
    {b | F.evalEval a b = 0}.ncard = F.natDegree := by
  classical
  have ne := spec_ne h
  have nd : (spec F a).roots.Nodup := by
    rw [nodup_roots_iff_of_splits ne (IsAlgClosed.splits _)]
    refine ⟨C ((r.eval a)⁻¹) * spec A a, C ((r.eval a)⁻¹) * spec B a, ?_⟩
    have := congrArg (fun P => spec P a) e
    simp only [spec, Polynomial.map_add, Polynomial.map_mul, map_C, coe_evalRingHom] at this
    rw [spec, derivative_map, mul_assoc, mul_assoc, ← mul_add, this, ← C_mul,
      inv_mul_cancel₀ hr, C_1]
  have : {b | F.evalEval a b = 0} = ((spec F a).roots.toFinset : Set ℂ) := by
    ext b; simp [ne, eval_spec]
  rw [this, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup nd,
    ← (IsAlgClosed.splits (spec F a)).natDegree_eq_card_roots, spec_degree h]

lemma derivative_ne {A B : ℂ[X][X]} {r : ℂ[X]} (e : A * F + B * derivative F = C r) {a b : ℂ}
    (hr : r.eval a ≠ 0) (h : F.evalEval a b = 0) : (derivative F).evalEval a b ≠ 0 := by
  intro h'
  have := congrArg (evalEval a b) e
  rw [evalEval_add, evalEval_mul, evalEval_mul, h, h', evalEval_C] at this
  exact hr (by simpa using this.symm)

/-- The coefficients of `F(a, Y) / (Y - b)`, as polynomials in `a` and `b`. -/
def quo (F : ℂ[X][X]) (k : ℕ) : ℂ[X][X] :=
  ∑ j ∈ Finset.range F.natDegree, if k ≤ j then C (F.coeff (j + 1)) * X ^ (j - k) else 0

/-- For `F(a, b) = 0` the coefficients of `quo` give the quotient `F(a, Y) / (Y - b)`. -/
lemma quo_mul (a b : ℂ) (h : F.evalEval a b = 0) (t : ℂ) :
    (∑ k ∈ Finset.range F.natDegree, (quo F k).evalEval a b * t ^ k) * (t - b) =
      F.evalEval a t := by
  have e1 (s : ℂ) : F.evalEval a s = ∑ i ∈ Finset.range (F.natDegree + 1),
      (F.coeff i).eval a * s ^ i := by
    rw [← eval_spec, eval_eq_sum_range' (n := F.natDegree + 1)
      (Nat.lt_succ_of_le natDegree_map_le)]
    simp
  have e2 : ∑ k ∈ Finset.range F.natDegree, (quo F k).evalEval a b * t ^ k =
      ∑ j ∈ Finset.range F.natDegree, (F.coeff (j + 1)).eval a *
        ∑ k ∈ Finset.range (j + 1), t ^ k * b ^ (j - k) := by
    simp_rw [quo, evalEval_finsetSum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have sub : Finset.range (j + 1) ⊆ Finset.range F.natDegree :=
      Finset.range_subset_range.mpr hj
    rw [← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_left (by omega), evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
      ring
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega), evalEval_zero, zero_mul]
  rw [← sub_zero (F.evalEval a t), ← h, e1, e1, e2, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', pow_zero, pow_zero, sub_self, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← mul_sub]
  congr 1
  have := (Commute.all t b).geom_sum₂_mul (j + 1)
  simpa using this

/-- The value of the quotient at `b` is the derivative. -/
lemma quo_self (a b : ℂ) (h : F.evalEval a b = 0) :
    ∑ k ∈ Finset.range F.natDegree, (quo F k).evalEval a b * b ^ k =
      (derivative F).evalEval a b := by
  let Q : ℂ[X] := ∑ k ∈ Finset.range F.natDegree, C ((quo F k).evalEval a b) * X ^ k
  have hQ (t : ℂ) : Q.eval t = ∑ k ∈ Finset.range F.natDegree, (quo F k).evalEval a b * t ^ k := by
    simp [Q, eval_finsetSum]
  have e : Q * (X - C b) = spec F a := by
    refine Polynomial.funext fun t => ?_
    rw [eval_mul, hQ, eval_sub, eval_X, eval_C, quo_mul a b h, eval_spec]
  have := congrArg (fun P => (derivative P).eval b) e
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add] at this
  rw [← hQ, this, spec, derivative_map]
  exact eval_spec a b

end
end Arche.Lessons.RiemannSurfaces.AlgebraicPoly
