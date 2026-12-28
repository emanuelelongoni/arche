import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.GroupTheory.Sylow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A quartic field with nothing in between

Certifies `fld.between.false-middle-step.witness`: `f = X⁴ - 2X - 2`.
-/

namespace Arche.Lessons.Next.N3Between.FalseMiddle

open Polynomial IntermediateField Module

noncomputable section

/-- The polynomial `f = X⁴ - 2X - 2`. -/
def f : ℚ[X] := X ^ 4 - C 2 * X - C 2

theorem f_monic : f.Monic := by unfold f; monicity!

theorem f_degree : f.natDegree = 4 := by unfold f; compute_degree!

/-- Step 1. `f` is irreducible by Eisenstein's criterion for the prime number 2. -/
theorem f_irreducible : Irreducible f := by
  let g : ℤ[X] := X ^ 4 - C 2 * X - C 2
  have hm : g.Monic := by unfold g; monicity!
  have hd : g.natDegree = 4 := by unfold g; compute_degree!
  have hg : Irreducible g := by
    refine irreducible_of_eisenstein_criterion (P := Ideal.span {2})
      ((Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two) ?_ ?_ ?_ ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [degree_eq_natDegree hm.ne_zero, hd] at hn
      have hn : n < 4 := by exact_mod_cast hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [g, coeff_X, coeff_X_pow]
    · rw [degree_eq_natDegree hm.ne_zero, hd]; norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [g]
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hg
  have e : g.map (algebraMap ℤ ℚ) = f := by
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
      map_C, map_ofNat, f]
  rwa [e] at h

/-- The minimal polynomial of a root of `f`. -/
theorem minpoly_root {E : Type*} [Field E] [Algebra ℚ E] {a : E} (ha : aeval a f = 0) :
    minpoly ℚ a = f :=
  (minpoly.eq_of_irreducible_of_monic f_irreducible ha f_monic).symm

/-- Step 1. The field `ℚ(a)` has degree 4. -/
theorem degree {E : Type*} [Field E] [Algebra ℚ E] {a : E} (ha : aeval a f = 0) :
    finrank ℚ ℚ⟮a⟯ = 4 := by
  rw [adjoin.finrank ⟨f, f_monic, ha⟩, minpoly_root ha, f_degree]

/-- A field of degree 2 over `k` has an automorphism, the bar, whose fixed elements are in `k`. -/
theorem bar {k : Type*} [Field k] [CharZero k] (F : Type*) [Field F] [Algebra k F] (h2 : finrank k F = 2) :
    ∃ σ : F ≃ₐ[k] F, σ ≠ 1 ∧ ∀ x, σ x = x → ∃ q : k, algebraMap k F q = x := by
  have : FiniteDimensional k F := FiniteDimensional.of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension k F := ⟨h2⟩
  have : IsGalois k F := { }
  have hc : Nat.card (F ≃ₐ[k] F) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨σ, hσ, hall⟩ := (Nat.card_eq_two_iff' (1 : F ≃ₐ[k] F)).mp hc
  refine ⟨σ, hσ, fun x hx => ?_⟩
  refine (IsGalois.mem_bot_iff_fixed (F := k) x).mpr fun τ => ?_
  by_cases h : τ = 1
  · rw [h]; rfl
  · rw [hall τ h, hx]

/-! Steps 2 and 3 are written for a field `k` of characteristic 0 in the place of `ℚ`. This is used
only for `k = ℚ`. -/

variable {k M : Type*} [Field k] [Field M] [Algebra k M] {a : M}

/-- The polynomial `f` over `k`. -/
def fk (k : Type*) [Field k] : k[X] := X ^ 4 - C 2 * X - C 2

theorem fk_monic : (fk k).Monic := by unfold fk; monicity!

theorem fk_degree : (fk k).natDegree = 4 := by unfold fk; compute_degree!


/-- Step 2. If `M = ℚ(a)` contains a field `F` of degree 2, then `f = g ḡ` with `g = X² + uX + v`
over `F`: the minimal polynomial of `a` over `F` and its conjugate. -/
theorem step2 (irr : Irreducible (fk k)) (ha : aeval a (fk k) = 0) (htop : k⟮a⟯ = ⊤) (F : IntermediateField k M)
    (h2 : finrank k F = 2) (σ : F ≃ₐ[k] F)
    (hσ : ∀ x, σ x = x → ∃ q : k, algebraMap k F q = x) :
    ∃ u v : F, (fk k).map (algebraMap k F) =
      (X ^ 2 + C u * X + C v) * (X ^ 2 + C (σ u) * X + C (σ v)) := by
  have h4 : finrank k M = 4 := by
    rw [← finrank_top' (F := k) (E := M), ← htop, adjoin.finrank ⟨_, fk_monic, ha⟩,
      ← minpoly.eq_of_irreducible_of_monic irr ha fk_monic, fk_degree]
  have hfin : FiniteDimensional k M := FiniteDimensional.of_finrank_pos (by omega)
  have hFM : finrank F M = 2 := by
    have := finrank_mul_finrank k F M
    rw [h2, h4] at this
    omega
  have hint : IsIntegral F a := .of_finite F a
  -- `g` is the minimal polynomial of `a` over `F`, of degree 2
  set g := minpoly F a with hg
  have gm : g.Monic := minpoly.monic hint
  have gd : g.natDegree = 2 := by
    have : F⟮a⟯ = ⊤ := by
      apply restrictScalars_injective k
      rw [restrictScalars_top, eq_top_iff, ← htop, adjoin_simple_le_iff]
      exact mem_adjoin_simple_self F a
    rw [hg, ← adjoin.finrank hint, this, finrank_top', hFM]
  have gi : Irreducible g := minpoly.irreducible hint
  have gf : g ∣ (fk k).map (algebraMap k F) := minpoly.dvd _ _ (by rwa [aeval_map_algebraMap])
  -- its conjugate divides `f` too, and it is irreducible
  let g' := g.map (σ : F →+* F)
  have gm' : g'.Monic := gm.map _
  have gd' : g'.natDegree = 2 := by rw [natDegree_map, gd]
  have gi' : Irreducible g' := by
    have : g' = mapEquiv (σ : F ≃+* F) g := rfl
    rw [this, MulEquiv.irreducible_iff]
    exact gi
  have gf' : g' ∣ (fk k).map (algebraMap k F) := by
    have h := Polynomial.map_dvd (σ : F →+* F) gf
    rwa [Polynomial.map_map, show (σ : F →+* F).comp (algebraMap k F) = algebraMap k F from
      RingHom.ext σ.commutes] at h
  -- if they were equal, `f` would have a rational factor of degree 2
  have hne : g ≠ g' := by
    intro h
    have hc (n : ℕ) : ∃ q : k, algebraMap k F q = g.coeff n := hσ _ (by
      have hc : g'.coeff n = σ (g.coeff n) := coeff_map _ _
      rw [← hc, ← h])
    obtain ⟨g₀, h₀⟩ : ∃ g₀ : k[X], g₀.map (algebraMap k F) = g :=
      (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr hc)
    have hd : g₀ ∣ fk k := by
      rw [← map_dvd_map' (algebraMap k F), h₀]
      exact gf
    have hd₀ : g₀.natDegree = 2 := by rw [← gd, ← h₀, natDegree_map]
    rcases irr.dvd_iff.mp hd with hu | hu
    · rw [natDegree_eq_zero_of_isUnit hu] at hd₀
      omega
    · rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hu.symm), fk_degree] at hd₀
      omega
  -- so the product of the two divides `f`, and the degrees are equal
  have hcop : IsCoprime g g' := (gi.coprime_iff_not_dvd).mpr fun h =>
    hne (eq_of_monic_of_associated gm gm' (gi.associated_of_dvd gi' h))
  have hprod : (fk k).map (algebraMap k F) = g * g' :=
    eq_of_monic_of_dvd_of_natDegree_le (gm.mul gm') (fk_monic.map _) (hcop.mul_dvd gf gf') (by
      rw [natDegree_map, fk_degree, gm.natDegree_mul gm', gd, gd'])
  have form : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
    have h : g.coeff 2 = 1 := by rw [← gd]; exact gm
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow, gd]
    simp [Finset.sum_range_succ, h]
    ring
  refine ⟨g.coeff 1, g.coeff 0, ?_⟩
  rw [hprod]
  change g * g.map (σ : F →+* F) = _
  conv_lhs => rw [form]
  simp

/-- Step 3, the end. The equation `t³ + 8t - 4 = 0` has no rational solution: a solution would be an
integer that divides 4. -/
theorem no_rational (t : ℚ) : t ^ 3 + 8 * t - 4 ≠ 0 := by
  intro h
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = t := by
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 3 + C 8 * X - C 4, by monicity!, ?_⟩
    simpa using h
  have h : n ^ 3 + 8 * n - 4 = 0 := by
    have : ((n ^ 3 + 8 * n - 4 : ℤ) : ℚ) = 0 := by push_cast; exact h
    exact_mod_cast this
  have hd : n ∣ 4 := ⟨n ^ 2 + 8, by linear_combination -h⟩
  rcases le_or_gt n 0 with h0 | h0
  · nlinarith [sq_nonneg n, mul_nonneg (neg_nonneg.mpr h0) (sq_nonneg n)]
  · have h4 := Int.le_of_dvd (by norm_num) hd
    interval_cases n <;> revert h <;> norm_num

/-- Step 3. There is no field of degree 2 in `M = k(a)`. -/
theorem step3 [CharZero k] (irr : Irreducible (fk k)) (no_root : ∀ t : k, t ^ 3 + 8 * t - 4 ≠ 0)
    (ha : aeval a (fk k) = 0) (htop : k⟮a⟯ = ⊤) (F : IntermediateField k M) :
    finrank k F ≠ 2 := by
  intro h2
  obtain ⟨σ, -, hσ⟩ := bar F h2
  obtain ⟨u, v, h⟩ := step2 irr ha htop F h2 σ hσ
  -- compare the coefficients
  have h' : (X ^ 4 - C 2 * X - C 2 : F[X]) = X ^ 4 + C (u + σ u) * X ^ 3 +
      C (v + σ v + u * σ u) * X ^ 2 + C (u * σ v + σ u * v) * X + C (v * σ v) := by
    have : (fk k).map (algebraMap k F) = X ^ 4 - C 2 * X - C 2 := by
      rw [fk, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, map_ofNat]
    rw [← this, h]
    simp only [C_add, C_mul]
    ring
  have e3 : u + σ u = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 3) h'
    simpa [coeff_X, coeff_C, coeff_X_pow, -map_add, -map_mul] using this.symm
  have e2 : v + σ v + u * σ u = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 2) h'
    simpa [coeff_X, coeff_C, coeff_X_pow, -map_add, -map_mul] using this.symm
  have e1 : u * σ v + σ u * v = -2 := by
    have := congrArg (fun p : F[X] => p.coeff 1) h'
    simpa [coeff_X, coeff_C, coeff_X_pow, -map_add, -map_mul] using this.symm
  have e0 : v * σ v = -2 := by
    have := congrArg (fun p : F[X] => p.coeff 0) h'
    simpa [coeff_X, coeff_C, coeff_X_pow, -map_add, -map_mul] using this.symm
  have hu : σ u = -u := by linear_combination e3
  -- `t = u²` is in `k`
  obtain ⟨t, ht⟩ := hσ (u ^ 2) (by rw [map_pow, hu, neg_sq])
  have s1 : v + σ v = u ^ 2 := by rw [hu] at e2; linear_combination e2
  have s2 : u * (σ v - v) = -2 := by rw [hu] at e1; linear_combination e1
  have ht0 : u ^ 2 ≠ 0 := by
    intro h0
    rw [pow_eq_zero_iff two_ne_zero] at h0
    rw [h0, zero_mul] at s2
    norm_num at s2
  have key : (u ^ 2) ^ 2 - 4 / u ^ 2 = -8 := by
    have hq : 4 / u ^ 2 = (σ v - v) ^ 2 := by
      rw [div_eq_iff ht0]
      linear_combination (-(u * (σ v - v)) + 2) * s2
    rw [hq, ← s1]
    linear_combination 4 * e0
  have cubic : (u ^ 2) ^ 3 + 8 * u ^ 2 - 4 = 0 := by
    have h1 : 4 / u ^ 2 * u ^ 2 = 4 := div_mul_cancel₀ _ ht0
    linear_combination u ^ 2 * key + h1
  apply no_root t
  apply (algebraMap k F).injective
  rw [← ht] at cubic
  rw [map_sub, map_add, map_pow, map_mul, map_ofNat, map_ofNat, map_zero]
  exact cubic

/-- The remark: a Galois extension of degree 4 contains a field of degree 2, because a group with
four elements has a subgroup with two elements. -/
theorem galois_has_middle (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (h4 : finrank K L = 4) : ∃ F : IntermediateField K L, finrank K F = 2 := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  have hc : Nat.card (L ≃ₐ[K] L) = 4 := by rw [IsGalois.card_aut_eq_finrank, h4]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := L ≃ₐ[K] L) 2 (n := 1)
    (by rw [hc]; norm_num)
  refine ⟨fixedField H, ?_⟩
  have h := finrank_mul_finrank K (fixedField H) L
  rw [finrank_fixedField_eq_card, hH, h4] at h
  omega

/-- For a root in a larger field: `k(a)` contains no field of degree 2 over `k`. -/
theorem no_middle [CharZero k] (irr : Irreducible (fk k))
    (no_root : ∀ t : k, t ^ 3 + 8 * t - 4 ≠ 0) (ha : aeval a (fk k) = 0)
    (F : IntermediateField k M) (hF : F ≤ k⟮a⟯) : finrank k F ≠ 2 := by
  have hr : aeval (AdjoinSimple.gen k a) (fk k) = 0 := by
    apply (algebraMap k⟮a⟯ M).injective
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, ha, map_zero]
  have htop : k⟮AdjoinSimple.gen k a⟯ = ⊤ := by
    apply lift_injective k⟮a⟯
    rw [lift_top, lift_adjoin_simple, AdjoinSimple.coe_gen]
  rw [(restrictAlgEquiv hF).toLinearEquiv.finrank_eq]
  exact step3 irr no_root hr htop (restrict hF)

/-- `fld.between.false-middle-step.witness`. For a root `a` of `f = X⁴ - 2X - 2` in any extension of
`ℚ` the field `ℚ(a)` has degree 4 and contains no field of degree 2 over `ℚ`. So the claim is false.
For Galois extensions it is true. -/
theorem witness :
    (∀ (E : Type) [Field E] [Algebra ℚ E] (a : E), a ^ 4 - 2 * a - 2 = 0 →
      Irreducible (X ^ 4 - C 2 * X - C 2 : ℚ[X]) ∧ finrank ℚ ℚ⟮a⟯ = 4 ∧
      ∀ F : IntermediateField ℚ E, F ≤ ℚ⟮a⟯ → finrank ℚ F ≠ 2) ∧
    (¬ ∀ (M : Type) [Field M] [Algebra ℚ M], finrank ℚ M = 4 →
      ∃ F : IntermediateField ℚ M, finrank ℚ F = 2) ∧
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L], finrank K L = 4 →
      ∃ F : IntermediateField K L, finrank K F = 2 := by
  refine ⟨fun E _ _ a ha => ?_, fun h => ?_, fun K L _ _ _ _ => galois_has_middle K L⟩
  · have ha : aeval a f = 0 := by simpa [f] using ha
    exact ⟨f_irreducible, degree ha, no_middle f_irreducible no_rational ha⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f
      (by rw [degree_eq_natDegree f_monic.ne_zero, f_degree]; norm_num)
    obtain ⟨F, hF⟩ := h ℚ⟮a⟯ (degree ha)
    refine no_middle f_irreducible no_rational ha (lift F) (lift_le F) ?_
    rw [← hF]
    exact (liftAlgEquiv F).toLinearEquiv.finrank_eq.symm

end

end Arche.Lessons.Next.N3Between.FalseMiddle
