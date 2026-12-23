import Mathlib

namespace Arche.Lessons.CommutativeRings.Hyperbola

open Polynomial Algebra
noncomputable section
variable (K : Type*) [Field K]

abbrev relation : K[X][X] := C (X : K[X]) * X - 1
abbrev A := AdjoinRoot (relation K)
abbrev x : A K := algebraMap K[X] (A K) X
abbrev y : A K := AdjoinRoot.root (relation K)
abbrev D := adjoin K ({x K + y K} : Set (A K))

private theorem xy : x K * y K = 1 := AdjoinRoot.root_isInv X

private theorem evaluation :
    ∃ f : A K →ₐ[K[X]] RatFunc K, f (y K) = (RatFunc.X : RatFunc K)⁻¹ := by
  let i := Algebra.ofId K[X] (RatFunc K)
  have e : (relation K).eval₂ i (RatFunc.X : RatFunc K)⁻¹ = 0 := by
    rw [relation, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one]
    change algebraMap K[X] (RatFunc K) X * _ - 1 = 0
    rw [RatFunc.algebraMap_X, mul_inv_cancel₀ RatFunc.X_ne_zero, sub_self]
  exact ⟨AdjoinRoot.liftAlgHom _ i _ e, AdjoinRoot.liftAlgHom_root _ _ _ _⟩

private theorem outside : ¬ IsIntegral K[X] (y K) := by
  obtain ⟨f, hf⟩ := evaluation K
  intro hi
  have inv := hi.map f
  rw [hf] at inv
  obtain ⟨p,hp⟩ := UniqueFactorizationMonoid.integer_of_integral inv
  have e : (X : K[X]) * p = 1 := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_one, hp, RatFunc.algebraMap_X, mul_inv_cancel₀ RatFunc.X_ne_zero]
  exact not_isUnit_X (.of_mul_eq_one _ e)

private theorem quadratic (a b : A K) (h : a*b = 1) (hs : x K + y K = a+b) :
    IsIntegral (D K) a := by
  let u : D K := ⟨x K + y K, subset_adjoin rfl⟩
  refine ⟨X^2 - (C u * X - 1), monic_X_pow_sub (by compute_degree!), ?_⟩
  rw [← aeval_def, map_sub, map_pow, map_sub, map_mul, aeval_C, aeval_X, map_one]
  change a^2 - ((x K+y K)*a - 1) = 0
  rw [hs]
  linear_combination -h

private theorem generated : adjoin (D K) ({x K,y K} : Set (A K)) = ⊤ := by
  let T := adjoin (D K) ({x K,y K} : Set (A K))
  have hx : x K ∈ T := subset_adjoin (by simp)
  have hy : y K ∈ T := subset_adjoin (by simp)
  have coeff (p : K[X]) : algebraMap K[X] (A K) p ∈ T := by
    induction p using Polynomial.induction_on with
    | C a =>
      change algebraMap K[X] (A K) (algebraMap K K[X] a) ∈ T
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K (D K) (A K)]
      exact T.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul]; exact T.mul_mem ih hx
  apply top_unique
  intro a _
  have ha : a ∈ adjoin K[X] ({y K} : Set (A K)) := by
    rw [y, AdjoinRoot.adjoinRoot_eq_top]
    trivial
  exact Algebra.adjoin_induction (p := fun z _ => z ∈ T)
    (by rintro _ (rfl : _ = y K); exact hy) coeff
    (fun _ _ _ _ => T.add_mem) (fun _ _ _ _ => T.mul_mem) ha

private theorem finite : Module.Finite (D K) (A K) := by
  have hx := quadratic K _ _ (xy K) rfl
  have hy := quadratic K (y K) (x K) ((mul_comm _ _).trans (xy K)) (add_comm _ _)
  have fg := fg_adjoin_of_finite (R := D K) (s := ({x K,y K} : Set (A K))) (by simp)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rintro _ (rfl|rfl) <;> assumption)
  rw [generated] at fg
  exact ⟨fg⟩

private theorem independent : LinearIndependent K (fun n : ℕ => x K ^ n) := by
  obtain ⟨f, _⟩ := evaluation K
  let g := IsScalarTower.toAlgHom K K[X] (A K)
  have inj : Function.Injective g := by
    intro p q eq
    apply RatFunc.algebraMap_injective K
    rw [← f.commutes, ← f.commutes]
    exact congrArg f eq
  have li := (basisMonomials K).linearIndependent.map' g.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  simpa [coe_basisMonomials, ← C_mul_X_pow_eq_monomial, Function.comp_def, g, x] using li

/-- x.ring.comm.hyperbola.solution. The quotient is presented as K[X][Y]/(XY-1). -/
theorem certificate :
    ¬ Algebra.IsIntegral K[X] (A K) ∧ Algebra.IsIntegral (D K) (A K) ∧
      Transcendental K (x K + y K) := by
  have fin := finite K
  refine ⟨fun h => outside K (h.isIntegral _), inferInstance, ?_⟩
  intro alg
  have : Module.Finite K (D K) := finite_adjoin_simple_of_isIntegral alg.isIntegral
  have : Module.Finite K (A K) := Module.Finite.trans (D K) _
  exact Module.Finite.not_linearIndependent_of_infinite _ (independent K)

end

end Arche.Lessons.CommutativeRings.Hyperbola
