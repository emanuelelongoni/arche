import Mathlib

namespace Arche.Lessons.CommutativeRings.CountableDimension

open Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsAlgClosed F]

-- The finite-sum calculation adapts Mathlib/RingTheory/Algebraic/LinearIndependent,
-- copyright 2019 Johan Commelin, Apache 2.0.
lemma poles (x : E) (hx : x ∉ Set.range (algebraMap F E)) :
    LinearIndependent F fun a ↦ (x - algebraMap F E a)⁻¹ := by
  classical
  have hnz (a : F) : x - algebraMap F E a ≠ 0 :=
    sub_ne_zero.mpr fun h => hx ⟨a,h.symm⟩
  have H (p : F[X]) (h : aeval x p = 0) : p = 0 := by
    by_contra hp
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C,
      map_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at h
    rcases h with hc | hr
    · exact hp (leadingCoeff_eq_zero.mp ((injective_iff_map_eq_zero
        (algebraMap F E)).mp (algebraMap F E).injective _ hc))
    obtain ⟨q,hq,hq'⟩ := Multiset.mem_map.mp hr
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hq
    exact hnz a (by simpa using hq')
  refine linearIndependent_iff'.2 fun s m hm i hi ↦ ?_
  let b := s.prod fun j ↦ x - algebraMap F E j
  have h1 : ∀ i ∈ s, m i • (b * (x - algebraMap F E i)⁻¹) =
      m i • (s.erase i).prod fun j ↦ x - algebraMap F E j := fun i hi ↦ by
    simp_rw [b, ← s.prod_erase_mul _ hi, mul_inv_cancel_right₀ (hnz i)]
  replace hm := congr(b * $hm)
  simp_rw [mul_zero, Finset.mul_sum, mul_smul_comm, Finset.sum_congr rfl h1] at hm
  let p : Polynomial F := s.sum fun i ↦ .C (m i) * (s.erase i).prod fun j ↦ .X - .C j
  replace hm := congr(Polynomial.aeval i $(H p (by simp_rw [← hm, p, map_sum, map_mul, map_prod,
    map_sub, aeval_X, aeval_C, Algebra.smul_def])))
  have h2 : ∀ j ∈ s.erase i, m j * ((s.erase j).prod fun x ↦ i - x) = 0 := fun j hj ↦ by
    have := Finset.mem_erase_of_ne_of_mem (Finset.ne_of_mem_erase hj).symm hi
    simp_rw [← (s.erase j).prod_erase_mul _ this, sub_self, mul_zero]
  simp_rw [map_zero, p, map_sum, map_mul, map_prod, map_sub, aeval_X,
    aeval_C, Algebra.algebraMap_self_apply, ← s.sum_erase_add _ hi,
    Finset.sum_eq_zero h2, zero_add] at hm
  exact eq_zero_of_ne_zero_of_mul_right_eq_zero (Finset.prod_ne_zero_iff.2 fun j hj ↦
    sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm) hm


omit [IsAlgClosed F] in
lemma countIndices {v : F → E} (hv : LinearIndependent F v)
    (S : Set E) (hs : S.Countable) (ht : Submodule.span F S = ⊤) : Countable F := by
  let T := {t : Set E | t.Finite ∧ t ⊆ S}
  have : Countable T := (Set.countable_ofPred_finite_subset hs).to_subtype
  let U := fun t : T => {a | v a ∈ Submodule.span F t.val}
  have small (t : T) : (U t).Countable := by
    let W := Submodule.span F t.val
    have : Module.Finite F W := Module.Finite.span_of_finite F t.property.1
    let w : U t → W := fun a => ⟨v a,a.property⟩
    have hw : LinearIndependent F w :=
      LinearIndependent.of_comp W.subtype (hv.comp _ Subtype.val_injective)
    have := hw.finite
    exact Set.to_countable _
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion small).mono
  intro a _
  obtain ⟨t,hsub,ha⟩ := Submodule.mem_span_finite_of_mem_span
    (show v a ∈ Submodule.span F S by rw [ht]; trivial)
  exact Set.mem_iUnion.mpr ⟨⟨t,t.finite_toSet,hsub⟩,ha⟩

/-- ring.comm.countable-dimension.proof -/
theorem descent [Uncountable F] (S : Set E) (hs : S.Countable)
    (ht : Submodule.span F S = ⊤) : Function.Surjective (algebraMap F E) := by
  intro x
  by_contra hx
  exact not_countable (countIndices (poles (F := F) x hx) S hs ht)

end Arche.Lessons.CommutativeRings.CountableDimension
