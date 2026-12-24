import Arche.Lessons.MissingAlgebra.Parameters.Factors
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-! # Hilbert's irreducibility theorem, part (a)

Step 5 of `fld.parameter.hilbert.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Parameters.Specialise

open Polynomial Set ThinSets

/-- The polynomial `f(a, x)` is defined: no denominator of a coefficient vanishes at `a`. -/
def Defined (f : (RatFunc ℚ)[X]) (a : ℕ) : Prop := ∀ k, (f.coeff k).denom.eval (a : ℚ) ≠ 0

/-- The polynomial `f(a, x)`. -/
noncomputable def spec (f : (RatFunc ℚ)[X]) (a : ℕ) : ℚ[X] :=
  ∑ k ∈ f.support, C (RatFunc.eval (RingHom.id ℚ) (a : ℚ) (f.coeff k)) * X ^ k

theorem spec_coeff (f : (RatFunc ℚ)[X]) (a k : ℕ) :
    (spec f a).coeff k = RatFunc.eval (RingHom.id ℚ) (a : ℚ) (f.coeff k) := by
  rw [spec, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq f.support k]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, RatFunc.eval_zero]

/-- The inclusion of `ℤ[t]` in `ℚ(t)`. -/
noncomputable def ι : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

theorem ι_injective : Function.Injective ι :=
  (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

/-- The value at `a` of a polynomial with integer coefficients. -/
noncomputable def ev (a : ℕ) : ℤ[X] →+* ℚ := (Int.castRingHom ℚ).comp (evalRingHom (a : ℤ))

theorem ev_eq (a : ℕ) (p : ℤ[X]) : ev a p = (p.map (Int.castRingHom ℚ)).eval (a : ℚ) := by
  simp [ev]

theorem eval_ι (a : ℕ) (p : ℤ[X]) : RatFunc.eval (RingHom.id ℚ) (a : ℚ) (ι p) = ev a p := by
  rw [ι, RingHom.comp_apply, RatFunc.eval_algebraMap, ev_eq]
  simp [eval₂_eq_eval_map]

/-- A nonzero polynomial has only finitely many zeros. -/
theorem finite_ev {p : ℤ[X]} (hp : p ≠ 0) : {a : ℕ | ev a p = 0}.Finite := by
  have h := finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).2 hp)
  exact (h.preimage (f := fun a : ℕ => (a : ℚ)) Nat.cast_injective.injOn).subset fun a ha => by
    change (p.map (Int.castRingHom ℚ)).eval (a : ℚ) = 0
    rw [← ev_eq]; exact ha

/-! ### Clearing the denominators -/

theorem clear_poly (p : ℚ[X]) : ∃ m : ℤ[X], m ≠ 0 ∧ ∃ q : ℤ[X],
    m.map (Int.castRingHom ℚ) * p = q.map (Int.castRingHom ℚ) := by
  obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨C b, C_ne_zero.2 (nonZeroDivisors.ne_zero hb0),
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, ?_⟩
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hb, map_C]
  ext k; simp [Algebra.smul_def]

theorem clear_one (r : RatFunc ℚ) : ∃ m : ℤ[X], m ≠ 0 ∧ ∃ q : ℤ[X], ι m * r = ι q := by
  obtain ⟨m, hm, q, hq⟩ := clear_poly r.num
  obtain ⟨m', hm', q', hq'⟩ := clear_poly r.denom
  have hq0 : q' ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, mul_eq_zero] at hq'
    exact hq'.elim (fun h => hm' ((Polynomial.map_eq_zero_iff (Int.castRingHom ℚ).injective_int).1 h))
      r.denom_ne_zero
  refine ⟨m * q', mul_ne_zero hm hq0, m' * q, ?_⟩
  have hd : algebraMap ℚ[X] (RatFunc ℚ) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have h1 : ι m * algebraMap ℚ[X] (RatFunc ℚ) r.num = ι q := by
    simp only [ι, RingHom.comp_apply, coe_mapRingHom, ← map_mul, hq]
  have h2 : ι m' * algebraMap ℚ[X] (RatFunc ℚ) r.denom = ι q' := by
    simp only [ι, RingHom.comp_apply, coe_mapRingHom, ← map_mul, hq']
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_mul, map_mul, ← h1, ← h2]
  field_simp

/-- A nonzero polynomial in `t` whose product with `f` has coefficients in `ℤ[t]`. -/
theorem clear (f : (RatFunc ℚ)[X]) : ∃ m : ℤ[X], m ≠ 0 ∧ ∃ F : ℤ[X][X], F.map ι = C (ι m) * f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨m, hm, F, hF⟩ := hf
    obtain ⟨m', hm', F', hF'⟩ := hg
    refine ⟨m * m', mul_ne_zero hm hm', C m' * F + C m * F', ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hF, hF', map_mul]
    ring
  | monomial k r =>
    obtain ⟨m, hm, q, hq⟩ := clear_one r
    exact ⟨m, hm, monomial k q, by rw [map_monomial, C_mul_monomial, hq]⟩

/-- For almost all `a` the polynomial `f(a, x)` is defined and is, up to a rational factor,
`F(a, x)`. -/
theorem spec_eq {f : (RatFunc ℚ)[X]} (hf : f ≠ 0) {m : ℤ[X]} (hm : m ≠ 0) {F : ℤ[X][X]}
    (hF : F.map ι = C (ι m) * f) :
    ∃ A : Set ℕ, A.Finite ∧ ∀ a ∉ A, Defined f a ∧ ev a m ≠ 0 ∧ ev a F.leadingCoeff ≠ 0 ∧
      F.map (ev a) = C (ev a m) * spec f a ∧ (spec f a).natDegree = f.natDegree := by
  have hι : ι m ≠ 0 := (map_ne_zero_iff _ ι_injective).2 hm
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hF
    exact mul_ne_zero (C_ne_zero.2 hι) hf hF.symm
  have hdeg : F.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective ι_injective, hF, natDegree_C_mul hι]
  let D : Set ℕ := ⋃ k ∈ f.support, {a : ℕ | (f.coeff k).denom.eval (a : ℚ) = 0}
  have hD : D.Finite := f.support.finite_toSet.biUnion fun k _ =>
    (finite_setOfPred_isRoot (f.coeff k).denom_ne_zero).preimage
      (f := fun a : ℕ => (a : ℚ)) Nat.cast_injective.injOn
  refine ⟨D ∪ ({a | ev a m = 0} ∪ {a | ev a F.leadingCoeff = 0}),
    hD.union ((finite_ev hm).union (finite_ev (leadingCoeff_ne_zero.2 hF0))), fun a ha => ?_⟩
  simp only [mem_union, not_or, mem_ofPred_eq] at ha
  obtain ⟨h1, h2, h3⟩ := ha
  have hdef : Defined f a := by
    intro k hk
    by_cases h : k ∈ f.support
    · exact h1 (mem_iUnion₂.2 ⟨k, h, hk⟩)
    · rw [notMem_support_iff.1 h, RatFunc.denom_zero, eval_one] at hk
      exact one_ne_zero hk
  have hmap : F.map (ev a) = C (ev a m) * spec f a := by
    ext k
    have h4 : ι (F.coeff k) = ι m * f.coeff k := by rw [← coeff_map, hF, coeff_C_mul]
    rw [coeff_map, coeff_C_mul, spec_coeff, ← eval_ι, ← eval_ι, h4, RatFunc.eval_mul]
    · rw [ι, RingHom.comp_apply, RatFunc.denom_algebraMap, eval₂_one]; exact one_ne_zero
    · rw [eval₂_id]; exact hdef k
  refine ⟨hdef, h2, h3, hmap, ?_⟩
  rw [← hdeg, ← natDegree_map_of_leadingCoeff_ne_zero (ev a) h3, hmap, natDegree_C_mul h2]

/-! ### Multiplying the roots by a number -/

section
variable {k : Type*} [Field k]

theorem irreducible_scaleRoots {p : k[X]} (hp : Irreducible p) {c : k} (hc : c ≠ 0) :
    Irreducible (scaleRoots p c) := by
  have hunit (q : k[X]) (d : k) : IsUnit (scaleRoots q d) ↔ IsUnit q := by
    rw [isUnit_iff_degree_eq_zero, isUnit_iff_degree_eq_zero, degree_scaleRoots]
  refine ⟨fun h => hp.not_isUnit ((hunit p c).1 h), fun u v h => ?_⟩
  have h1 : p = scaleRoots u c⁻¹ * scaleRoots v c⁻¹ := by
    rw [← mul_scaleRoots_of_noZeroDivisors, ← h, ← scaleRoots_mul, mul_inv_cancel₀ hc,
      scaleRoots_one]
  rcases hp.isUnit_or_isUnit h1 with h2 | h2
  · exact Or.inl ((hunit _ _).1 h2)
  · exact Or.inr ((hunit _ _).1 h2)

theorem scale_back (p : k[X]) {c : k} (hc : c ≠ 0) : scaleRoots (scaleRoots p c) c⁻¹ = p := by
  rw [← scaleRoots_mul, mul_inv_cancel₀ hc, scaleRoots_one]

theorem irreducible_C_mul {p : k[X]} {c : k} (hc : c ≠ 0) :
    Irreducible (C c * p) ↔ Irreducible p :=
  irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2 hc))

/-- The monic polynomial `c₀^{n-1} F(x / c₀)` is irreducible exactly if `F` is. -/
theorem irreducible_normalised (φ : ℤ[X] →+* k) {F : ℤ[X][X]} (h : φ F.leadingCoeff ≠ 0) :
    Irreducible (F.integralNormalization.map φ) ↔ Irreducible (F.map φ) := by
  have h1 : C (φ F.leadingCoeff) * F.integralNormalization.map φ =
      scaleRoots (F.map φ) (φ F.leadingCoeff) := by
    rw [← map_scaleRoots _ _ _ h, ← integralNormalization_mul_C_leadingCoeff, Polynomial.map_mul,
      map_C, mul_comm]
  rw [← irreducible_C_mul h, h1]
  exact ⟨fun h2 => by simpa [scale_back _ h] using irreducible_scaleRoots h2 (inv_ne_zero h),
    fun h2 => irreducible_scaleRoots h2 h⟩

end

/-- `fld.parameter.hilbert.proof`, Step 5: part (a) of `fld.parameter.hilbert`. For an irreducible
polynomial `f` over `ℚ(t)` and all positive integers `a` outside of a thinly spread set, `f(a, x)`
is defined, has the same degree as `f` and is irreducible over `ℚ`. -/
theorem irreducible {f : (RatFunc ℚ)[X]} (hf : Irreducible f) : ∃ A : Set ℕ, Thin A ∧
    ∀ a ∉ A, Defined f a ∧ (spec f a).natDegree = f.natDegree ∧ Irreducible (spec f a) := by
  obtain ⟨m, hm, F, hF⟩ := clear f
  obtain ⟨A, hA, h⟩ := spec_eq hf.ne_zero hm hF
  have hι : ι m ≠ 0 := (map_ne_zero_iff _ ι_injective).2 hm
  have hF1 : Irreducible (F.map ι) := by rw [hF]; exact (irreducible_C_mul hι).2 hf
  have hF0 : F ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hF1; exact hF1.ne_zero rfl
  have hFn : F.natDegree ≠ 0 := by
    rw [← natDegree_map_eq_of_injective ι_injective]; exact hF1.natDegree_pos.ne'
  have hg : F.integralNormalization.Monic := monic_integralNormalization hF0
  have hirr : Irreducible (F.integralNormalization.map (mapRingHom (Int.castRingHom ℚ))) := by
    refine ((hg.map _).irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).2 ?_
    rw [Polynomial.map_map]
    exact (irreducible_normalised ι
      ((map_ne_zero_iff _ ι_injective).2 (leadingCoeff_ne_zero.2 hF0))).2 hF1
  have hthin := Factors.thin_reducible hg (by rwa [natDegree_integralNormalization]) hirr
  refine ⟨_, hthin.union (thin_finite hA), fun a ha => ?_⟩
  simp only [mem_union, not_or] at ha
  obtain ⟨h1, h2, h3, h4, h5⟩ := h a ha.2
  refine ⟨h1, h5, (irreducible_C_mul h2).1 ?_⟩
  rw [← h4]
  refine (irreducible_normalised (ev a) h3).1 ?_
  have := not_not.1 ha.1
  rwa [Polynomial.map_map] at this

end Arche.Lessons.MissingAlgebra.Parameters.Specialise
