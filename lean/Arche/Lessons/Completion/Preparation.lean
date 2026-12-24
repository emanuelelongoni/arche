import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Arche.Lessons.Completion.Division

/-!
# The preparation theorem of Weierstrass over a complete local ring
-/

namespace Arche.Lessons.Completion.Preparation

open PowerSeries IsLocalRing Division

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A distinguished polynomial of degree `n`: `X ^ n + p_{n-1} X ^ (n-1) + ⋯ + p_0` with all
`p_i` in the maximal ideal. -/
structure Distinguished (n : ℕ) (P : Polynomial R) : Prop where
  monic : P.Monic
  natDegree : P.natDegree = n
  coeff_mem : ∀ i < n, P.coeff i ∈ maximalIdeal R

theorem degree_sub_lt {n : ℕ} {P : Polynomial R} (hP : Distinguished n P) :
    (Polynomial.X ^ n - P).degree < (n : WithBot ℕ) := by
  have hd : P.degree = n := by
    rw [Polynomial.degree_eq_natDegree hP.monic.ne_zero, hP.natDegree]
  have h := Polynomial.degree_sub_lt_left (p := Polynomial.X ^ n) (q := P)
    (by rw [Polynomial.degree_X_pow, hd]) (Polynomial.monic_X_pow n).ne_zero
    (by rw [Polynomial.leadingCoeff_X_pow, hP.monic.leadingCoeff])
  rwa [Polynomial.degree_X_pow] at h

/-- The series of a distinguished polynomial of degree `n` has the order `n` modulo `𝔪`. -/
theorem coeff_not_mem {n : ℕ} {P : Polynomial R} (hP : Distinguished n P) :
    coeff n (P : R⟦X⟧) ∉ maximalIdeal R := by
  have : P.coeff n = 1 := by
    have := hP.monic.coeff_natDegree
    rwa [hP.natDegree] at this
  rw [Polynomial.coeff_coe, this]
  simp

/-- Step 1. There are a unit `u` and a distinguished polynomial `P` of degree `n` with
`f = u * P`. -/
theorem exists_factorisation [IsAdicComplete (maximalIdeal R) R] {n : ℕ} {f : R⟦X⟧}
    (hlt : ∀ i < n, coeff i f ∈ maximalIdeal R) (hn : coeff n f ∉ maximalIdeal R) :
    ∃ (u : R⟦X⟧ˣ) (P : Polynomial R), Distinguished n P ∧ f = u * P := by
  obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, -⟩ := existsUnique_division hlt hn (X ^ n)
  dsimp only at hq hr
  -- the reduction of `r = X ^ n - q * f` is divisible by `X ^ n`
  have hqf : ∀ i < n, coeff i (q * f) ∈ maximalIdeal R := by
    intro i hi
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (hlt _ ?_)
    have := Finset.mem_antidiagonal.mp hp
    omega
  have hrm : ∀ i < n, r.coeff i ∈ maximalIdeal R := by
    intro i hi
    have h := congrArg (coeff i) hq
    rw [map_add, coeff_X_pow, ite_eq_right hi.ne, Polynomial.coeff_coe] at h
    rw [show r.coeff i = -coeff i (q * f) by linear_combination -h]
    exact neg_mem (hqf i hi)
  have hrn : r.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt hr
  have hP : Distinguished n (Polynomial.X ^ n - r) := by
    refine ⟨Polynomial.monic_X_pow_sub hr, ?_, ?_⟩
    · refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
    · intro i hi
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hi.ne, zero_sub]
      exact neg_mem (hrm i hi)
  -- compare the coefficients of `X ^ n`
  have hq0 : IsUnit q := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
    by_contra hcon
    have hmem : coeff 0 q ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hcon
    have h := congrArg (coeff n) hq
    rw [map_add, coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_coe, hrn, add_zero, coeff_mul] at h
    refine (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal R).ne_top ?_
    rw [h]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hp := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0]; exact Ideal.mul_mem_right _ _ hmem
    · exact Ideal.mul_mem_left _ _ (hlt _ (by omega))
  obtain ⟨w, rfl⟩ := hq0
  refine ⟨w⁻¹, _, hP, ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, hq, add_sub_cancel_right,
    Units.inv_mul_cancel_left]

/-- Step 2. The unit and the polynomial are unique. -/
theorem factorisation_unique [IsAdicComplete (maximalIdeal R) R] {n : ℕ} {f : R⟦X⟧}
    (hlt : ∀ i < n, coeff i f ∈ maximalIdeal R) (hn : coeff n f ∉ maximalIdeal R)
    {u u' : R⟦X⟧ˣ} {P P' : Polynomial R} (hP : Distinguished n P) (hP' : Distinguished n P')
    (h : f = u * P) (h' : f = u' * P') : u = u' ∧ P = P' := by
  have key : ∀ (v : R⟦X⟧ˣ) (Q : Polynomial R), f = v * Q →
      (X ^ n : R⟦X⟧) = (v⁻¹ : R⟦X⟧ˣ) * f + ((Polynomial.X ^ n - Q : Polynomial R) : R⟦X⟧) := by
    intro v Q hv
    rw [hv, Units.inv_mul_cancel_left, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X]
    ring
  have e := (existsUnique_division hlt hn (X ^ n)).unique
    (y₁ := ((u⁻¹ : R⟦X⟧ˣ), Polynomial.X ^ n - P)) (y₂ := ((u'⁻¹ : R⟦X⟧ˣ), Polynomial.X ^ n - P'))
    ⟨key u P h, degree_sub_lt hP⟩ ⟨key u' P' h', degree_sub_lt hP'⟩
  rw [Prod.mk.injEq] at e
  exact ⟨inv_injective (Units.ext e.1), sub_right_injective e.2⟩

/-- Step 3. The inclusion induces an isomorphism `R[X]/(P) ≅ R⟦X⟧/(f)`. -/
theorem exists_quotient_equiv [IsAdicComplete (maximalIdeal R) R] {n : ℕ} {f : R⟦X⟧}
    (hlt : ∀ i < n, coeff i f ∈ maximalIdeal R) (hn : coeff n f ∉ maximalIdeal R)
    {u : R⟦X⟧ˣ} {P : Polynomial R} (hP : Distinguished n P) (h : f = u * P) :
    ∃ e : (Polynomial R ⧸ Ideal.span {P}) ≃+* (R⟦X⟧ ⧸ Ideal.span {f}),
      ∀ g : Polynomial R, e (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (g : R⟦X⟧) := by
  have hPf : (P : R⟦X⟧) = (u⁻¹ : R⟦X⟧ˣ) * f := by rw [h, Units.inv_mul_cancel_left]
  let ψ : Polynomial R →+* R⟦X⟧ ⧸ Ideal.span {f} :=
    (Ideal.Quotient.mk _).comp Polynomial.coeToPowerSeries.ringHom
  have hψ : ∀ g : Polynomial R, ψ g = Ideal.Quotient.mk _ (g : R⟦X⟧) := fun g => rfl
  have hwell : ∀ g ∈ Ideal.span {P}, ψ g = 0 := by
    intro g hg
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hg
    rw [hψ, Ideal.Quotient.eq_zero_iff_mem, Polynomial.coe_mul, hPf]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
  let Ψ := Ideal.Quotient.lift (Ideal.span {P}) ψ hwell
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨q, r⟩, ⟨hq, -⟩, -⟩ := existsUnique_division hlt hn g
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.Quotient.lift_mk, hψ, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨-q, by dsimp only at hq; rw [hq]; ring⟩
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.lift_mk, hψ, Ideal.Quotient.eq_zero_iff_mem] at hy
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
    have hw : (g : R⟦X⟧) = a * u * P := by rw [← ha, h]; ring
    -- two divisions of `g` by `P`
    have hdiv : (g : R⟦X⟧) = (g /ₘ P : Polynomial R) * (P : R⟦X⟧) + (g %ₘ P : Polynomial R) := by
      rw [← Polynomial.coe_mul, ← Polynomial.coe_add, mul_comm, add_comm,
        Polynomial.modByMonic_add_div]
    have hdeg : (g %ₘ P).degree < n := by
      have := Polynomial.degree_modByMonic_lt g hP.monic
      rwa [Polynomial.degree_eq_natDegree hP.monic.ne_zero, hP.natDegree] at this
    have e := (existsUnique_division (f := (P : R⟦X⟧))
      (fun i hi => by rw [Polynomial.coeff_coe]; exact hP.coeff_mem i hi) (coeff_not_mem hP)
      (g : R⟦X⟧)).unique (y₁ := ((g /ₘ P : Polynomial R), g %ₘ P)) (y₂ := (a * u, 0))
      ⟨hdiv, hdeg⟩ ⟨by simpa using hw, by simp⟩
    rw [Ideal.Quotient.eq_zero_iff_dvd]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hP.monic).mp (Prod.mk.inj e).2
  exact ⟨RingEquiv.ofBijective Ψ ⟨hinj, hsurj⟩, fun g => Ideal.Quotient.lift_mk (Ideal.span {P}) ψ hwell⟩

/-- Step 4. If all coefficients of `f` are in `𝔪`, there is no such factorisation. -/
theorem no_factorisation {f : R⟦X⟧} (hf : ∀ i, coeff i f ∈ maximalIdeal R) :
    ¬ ∃ (m : ℕ) (u : R⟦X⟧ˣ) (P : Polynomial R), Distinguished m P ∧ f = u * P := by
  rintro ⟨m, u, P, hP, rfl⟩
  have hu : coeff 0 (u : R⟦X⟧) ∉ maximalIdeal R := by
    rw [coeff_zero_eq_constantCoeff_apply, mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_iff_constantCoeff.mp u.isUnit
  apply hu
  have h := hf m
  have hm : P.coeff m = 1 := by
    have := hP.monic.coeff_natDegree
    rwa [hP.natDegree] at this
  rw [coeff_mul, ← Finset.add_sum_erase _ _
    (show (0, m) ∈ Finset.antidiagonal m by simp), Polynomial.coeff_coe, hm, mul_one] at h
  refine (Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun p hp => ?_)).mp h
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
  have hp := Finset.mem_antidiagonal.mp hp
  have : p.2 < m := by
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · exact absurd (Prod.ext h0 (by dsimp only; omega)) hne
    · omega
  rw [Polynomial.coeff_coe]
  exact Ideal.mul_mem_left _ _ (hP.coeff_mem _ this)

/-- `ring.completion.preparation`, proof `ring.completion.preparation.proof`: the preparation
theorem (a), the isomorphism (b) for the polynomial of (a), and the need for the condition. -/
theorem preparation [IsAdicComplete (maximalIdeal R) R] :
    (∀ (n : ℕ) (f : R⟦X⟧), (∀ i < n, coeff i f ∈ maximalIdeal R) →
      coeff n f ∉ maximalIdeal R →
      (∃! p : R⟦X⟧ˣ × Polynomial R, Distinguished n p.2 ∧ f = p.1 * p.2) ∧
      ∀ (u : R⟦X⟧ˣ) (P : Polynomial R), Distinguished n P → f = u * P →
        ∃ e : (Polynomial R ⧸ Ideal.span {P}) ≃+* (R⟦X⟧ ⧸ Ideal.span {f}),
          ∀ g : Polynomial R, e (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (g : R⟦X⟧)) ∧
    ∀ f : R⟦X⟧, (∀ i, coeff i f ∈ maximalIdeal R) →
      ¬ ∃ (m : ℕ) (u : R⟦X⟧ˣ) (P : Polynomial R), Distinguished m P ∧ f = u * P := by
  refine ⟨fun n f hlt hn => ⟨?_, fun u P hP h => exists_quotient_equiv hlt hn hP h⟩,
    fun f hf => no_factorisation hf⟩
  obtain ⟨u, P, hP, h⟩ := exists_factorisation hlt hn
  refine ⟨(u, P), ⟨hP, h⟩, ?_⟩
  rintro ⟨u', P'⟩ ⟨hP', h'⟩
  obtain ⟨rfl, rfl⟩ := factorisation_unique hlt hn hP' hP h' h
  rfl


end Arche.Lessons.Completion.Preparation
