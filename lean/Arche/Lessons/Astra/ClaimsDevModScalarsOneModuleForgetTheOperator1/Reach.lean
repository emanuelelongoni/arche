import Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Shared

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Reach

open Module Polynomial Shared
open Arche.Lessons.First.L2Annihilate.Vector (vector)
open Arche.Lessons.Next.N9Scalars.DoubleCommutant (W functional summand C_poly)
open Arche.Lessons.Next.N9Scalars
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V] (T : End K V)

abbrev R := K[X] ⧸ Ideal.span {minpoly K T}

/-- The induced action, sending the class of each polynomial to its evaluation. -/
def act : R T →+* End K V :=
  Ideal.Quotient.lift _ (aeval T).toRingHom fun p hp => by
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    change aeval T (minpoly K T * q) = 0
    rw [map_mul, minpoly.aeval, zero_mul]

omit [Nontrivial V] in
/-- Every polynomial-linear functional vanishes. -/
lemma vanishes :
    letI : Module K[X] V := Module.compHom V (aeval T).toRingHom
    ∀ u : V →ₗ[K[X]] K[X], ∀ x : V, u x = 0 := by
  let : Module K[X] V := Module.compHom V (aeval T).toRingHom
  intro u x
  have hx : minpoly K T • x = 0 := by
    change aeval T (minpoly K T) x = 0
    rw [minpoly.aeval, LinearMap.zero_apply]
  have e := map_smul u (minpoly K T) x
  rw [hx, map_zero, smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (minimal T).1.ne_zero

/-- Extract the coefficient of a vector with full annihilator, modulo the
minimal polynomial, along the invariant complement of DoubleCommutant.summand. -/
lemma projection :
    letI : Module (R T) V := Module.compHom V (act T)
    ∃ (v : V) (u : V →ₗ[R T] R T), u v = 1 := by
  let : Module (R T) V := Module.compHom V (act T)
  obtain ⟨v,hv⟩ := full_vector T
  have divides := (((vector _ rfl T).2.2.2 _ (minimal T)).1 v _ hv).1
  obtain ⟨φ,hφ⟩ := functional hv
  have pos := minpoly.natDegree_pos (IsIntegral.of_finite K T)
  have hc := summand (minimal T).1 (minpoly.aeval K T) pos hv hφ
  let C := DoubleCommutant.C T φ
  have inject : Function.Injective (fun r : R T => r • v) := by
    intro r s e
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective s
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [← divides, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact e
  have split (x : V) : ∃ r : R T, x - r • v ∈ C := by
    obtain ⟨w,⟨p,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ W T v ⊔ C from hc.sup_eq_top ▸ Submodule.mem_top)
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    change aeval T p v + y - aeval T p v ∈ C
    simpa using hy
  choose u hu using split
  have unique (x : V) (a : R T) (ha : x-a • v ∈ C) : u x = a := by
    have mem : (u x - a) • v ∈ C := by
      have h := C.sub_mem ha (hu x)
      rwa [sub_sub_sub_cancel_left, ← sub_smul] at h
    have span : (u x - a) • v ∈ W T v := by
      obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (u x - a)
      rw [← hp]
      exact ⟨p,rfl⟩
    have eq := Submodule.disjoint_def.mp hc.disjoint _ span mem
    rw [sub_smul, sub_eq_zero] at eq
    exact inject eq
  let U : V →ₗ[R T] R T :=
    { toFun := u
      map_add' := fun x y => unique _ _ (by
        rw [add_smul,add_sub_add_comm]
        exact C.add_mem (hu x) (hu y))
      map_smul' := fun r x => unique _ _ (by
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← smul_sub]
        obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
        exact C_poly T φ p (hu x)) }
  exact ⟨v,U,unique v 1 (by rw [one_smul,sub_self]; exact C.zero_mem)⟩

theorem certificate :
    (letI : Module K[X] V := Module.compHom V (aeval T).toRingHom
     ∀ (ι : Type*) [Fintype ι] (u : ι → V →ₗ[K[X]] K[X]) (m : ι → V),
       ∑ i, u i (m i) ≠ 1) ∧
    (letI : Module (R T) V := Module.compHom V (act T)
     ∃ (v : V) (u : V →ₗ[R T] R T), u v = 1) := by
  refine ⟨?_, projection T⟩
  let : Module K[X] V := Module.compHom V (aeval T).toRingHom
  intro ι _ u m
  rw [Finset.sum_eq_zero (fun i _ => vanishes T (u i) (m i))]
  exact zero_ne_one

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Reach
