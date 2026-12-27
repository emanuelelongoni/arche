import Arche.Lessons.Next.N3Radicals.OneRootIsEnough

/-!
# A pure fifth root

Certifies `fld.radical.false-degree-five.witness`: `x⁵ - 2` is irreducible over `ℚ` and solvable by
radicals.
-/

namespace Arche.Lessons.Next.N3Radicals.FalseDegreeFive

open Polynomial IntermediateField Galois.Radicals
open InverseGalois.PrimeDegree (SolvableByRadicals)

noncomputable section

def f : ℚ[X] := X ^ 5 - C 2

lemma deg : f.natDegree = 5 := by unfold f; compute_degree!

/-- The criterion of Eisenstein with the prime 2. -/
theorem irreducible : Irreducible f := by
  let g : ℤ[X] := X ^ 5 - C 2
  have hm : g.Monic := by unfold g; monicity!
  have hd : g.degree = 5 := by unfold g; compute_degree!
  have hp := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hi : Irreducible g := by
    refine irreducible_of_eisenstein_criterion hp ?_ ?_ (by rw [hd]; norm_num) ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [hd] at hn
      have : n < 5 := by exact_mod_cast hn
      interval_cases n <;> norm_num [Ideal.mem_span_singleton, g, coeff_sub, coeff_X_pow, coeff_C]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [g, coeff_sub, coeff_X_pow, coeff_C]
  have := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  unfold f
  rw [map_ofNat]
  simpa [g] using this

/-- The roots are the five different numbers `ζᵏ r` with `r⁵ = 2`, where `ζ` is a primitive fifth
root of unity. -/
theorem roots {A : Type*} [Field A] [Algebra ℚ A] {ζ r : A} (hz : IsPrimitiveRoot ζ 5)
    (hr : r ^ 5 = 2) : f.rootSet A = {x | ∃ k < 5, x = ζ ^ k * r} := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  have r0 : r ≠ 0 := by rintro rfl; norm_num at hr
  ext x
  have e : aeval x f = x ^ 5 - 2 := by simp [f]
  rw [mem_rootSet, e, sub_eq_zero, and_iff_right irreducible.ne_zero]
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := hz.eq_pow_of_pow_eq_one (ξ := x / r) (by
      rw [div_pow, h, hr, div_self two_ne_zero])
    exact ⟨k, hk, by rw [e, div_mul_cancel₀ _ r0]⟩
  · rintro ⟨k, -, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hz.pow_eq_one, one_pow, one_mul, hr]

/-- `fld.radical.false-degree-five.witness`. The polynomial `x⁵ - 2` is irreducible of degree 5. In
an algebraic closure of `ℚ` its roots are the numbers `ζᵏ r` with `ζ⁵ = 1`, `ζ ≠ 1` and `r⁵ = 2`, and
its splitting field is `ℚ(ζ)(r)`, two steps with fifth roots. So it is solvable by radicals, and the
claim is false. -/
theorem main :
    (Irreducible f ∧ f.natDegree = 5 ∧
      ∃ ζ r : AlgebraicClosure ℚ, ζ ≠ 1 ∧ ζ ^ 5 = 1 ∧ r ^ 5 = 2 ∧
        f.rootSet (AlgebraicClosure ℚ) = {x | ∃ k < 5, x = ζ ^ k * r} ∧
        adjoin ℚ (f.rootSet (AlgebraicClosure ℚ)) = ℚ⟮ζ⟯ ⊔ ℚ⟮r⟯ ∧
        Tower ℚ⟮ζ⟯ ∧ Tower (ℚ⟮ζ⟯ ⊔ ℚ⟮r⟯) ∧ SolvableByRadicals f) ∧
    ¬ ∀ p : ℚ[X], Irreducible p → p.natDegree = 5 → ¬ SolvableByRadicals p := by
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 5
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) (n := 5) (by norm_num)
  have rt := roots hz hr
  have r0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have t1 : Tower ℚ⟮ζ⟯ := by
    simpa using Tower.step (K := ℚ) .start ζ 5 (by norm_num) (by rw [hz.pow_eq_one]; exact one_mem _)
  have t2 : Tower (ℚ⟮ζ⟯ ⊔ ℚ⟮r⟯) :=
    .step t1 r 5 (by norm_num) (by rw [hr]; exact ofNat_mem _ 2)
  have field : adjoin ℚ (f.rootSet (AlgebraicClosure ℚ)) = ℚ⟮ζ⟯ ⊔ ℚ⟮r⟯ := by
    apply le_antisymm
    · rw [adjoin_le_iff, rt]
      rintro _ ⟨k, -, rfl⟩
      exact mul_mem (pow_mem ((le_sup_left : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self _ _)) k)
        ((le_sup_right : ℚ⟮r⟯ ≤ _) (mem_adjoin_simple_self _ _))
    · have hr' : r ∈ adjoin ℚ (f.rootSet (AlgebraicClosure ℚ)) :=
        subset_adjoin _ _ (by rw [rt]; exact ⟨0, by norm_num, by simp⟩)
      have hzr : ζ * r ∈ adjoin ℚ (f.rootSet (AlgebraicClosure ℚ)) :=
        subset_adjoin _ _ (by rw [rt]; exact ⟨1, by norm_num, by simp⟩)
      refine sup_le (adjoin_simple_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr hr')
      have := div_mem hzr hr'
      rwa [mul_div_cancel_right₀ _ r0] at this
  have solv : SolvableByRadicals f := ⟨_, t2, field.le⟩
  exact ⟨⟨irreducible, deg, ζ, r, hz.ne_one (by norm_num), hz.pow_eq_one, hr, rt, field, t1, t2,
    solv⟩, fun h => h f irreducible deg solv⟩

end
end Arche.Lessons.Next.N3Radicals.FalseDegreeFive
