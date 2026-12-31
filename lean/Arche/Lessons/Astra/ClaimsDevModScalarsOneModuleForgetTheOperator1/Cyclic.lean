import Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Shared

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Cyclic

open Module Polynomial Shared
open Arche.Lessons.First.L2Annihilate.Vector (vector)
open Arche.Lessons.Next.N9Scalars.DoubleCommutant (W mem_W commutes_poly)

/-- Claim m11, the single cyclic summand. In fact no dimension lower bound is needed. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T S : End K V)
    (degree : (minpoly K T).natDegree = finrank K V)
    (h : S * T = T * S) : ∃ p : K[X], S = aeval T p := by
  obtain ⟨v,hv⟩ := full_vector T
  have hw : W T v = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← span_powers]
    exact (((vector _ rfl T).2.2.2 _ (minimal T)).1 v _ hv).2.2.trans degree
  have all (x : V) : ∃ p : K[X], aeval T p v = x := mem_W.mp (by rw [hw]; trivial)
  obtain ⟨p,hp⟩ := all (S v)
  refine ⟨p, LinearMap.ext fun x => ?_⟩
  obtain ⟨q,rfl⟩ := all x
  have commute : aeval T q * aeval T p = aeval T p * aeval T q := by
    rw [← map_mul, mul_comm, map_mul]
  rw [← mul_apply_eq_comp, ← commutes_poly h q, mul_apply_eq_comp,
    ← hp, ← mul_apply_eq_comp, commute, mul_apply_eq_comp]

end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Cyclic
