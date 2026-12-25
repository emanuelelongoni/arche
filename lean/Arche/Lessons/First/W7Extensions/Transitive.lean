import Arche.Lessons.First.W7Extensions.Finite
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Algebraic over algebraic is algebraic

Certifies `fld.extensions.transitive.proof`.
-/

namespace Arche.Lessons.First.W7Extensions.Transitive

open Polynomial IntermediateField MinimalPolynomial Arche.Lessons.First.W7Extensions.Finite

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Step 1. The elements of `M` are elements of `L`, and an equation over `K` is one over `M`. -/
theorem both_steps (M : IntermediateField K L) (h : ∀ x : L, IsAlgebraic K x) :
    (∀ x : M, IsAlgebraic K x) ∧ ∀ x : L, IsAlgebraic M x := by
  refine ⟨fun x => ?_, fun x => algebraic_over M (h x)⟩
  obtain ⟨p, hp, hpx⟩ := h x
  exact ⟨p, hp, Subtype.ext ((aeval_algHom_apply M.val x p).symm.trans hpx)⟩

/-- An equation over `M` with all coefficients in a smaller field `E` is an equation over `E`. -/
theorem over_coefficients {M : IntermediateField K L} {a : L} {p : M[X]} (hp : p ≠ 0)
    (hpa : aeval a p = 0) (E : IntermediateField K L)
    (hE : ∀ i ≤ p.natDegree, (p.coeff i : L) ∈ E) : IsAlgebraic E a := by
  let q : E[X] := ∑ i : Fin (p.natDegree + 1),
    C (⟨p.coeff i, hE i (Nat.lt_succ_iff.1 i.2)⟩ : E) * X ^ (i : ℕ)
  refine ⟨q, fun hq => ?_, ?_⟩
  · have h := congrArg (fun f : E[X] => ((f.coeff p.natDegree : E) : L)) hq
    have hc : q.coeff p.natDegree = ⟨p.coeff p.natDegree, hE _ le_rfl⟩ := by
      simp only [q, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single (Fin.last p.natDegree)]
      · simp
      · intro i _ hi
        rw [ite_eq_right, mul_zero]
        exact fun h => hi (Fin.ext h.symm)
      · simp
    simp only [hc, coeff_zero] at h
    exact hp (leadingCoeff_eq_zero.1 (Subtype.ext h))
  · rw [aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • a ^ i)] at hpa
    rw [← hpa]
    simp only [q, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rfl

/-- Step 2, for one element: adjoin the coefficients of an equation over `M`, and then `a`. -/
theorem algebraic_trans (M : IntermediateField K L) (hM : ∀ x : M, IsAlgebraic K x) {a : L}
    (ha : IsAlgebraic M a) : IsAlgebraic K a := by
  obtain ⟨p, hp, hpa⟩ := ha
  -- the coefficients `c_0, …, c_n` and then `a`
  let c : Fin (p.natDegree + 1) → L := fun i => (p.coeff i : L)
  let s : Fin (p.natDegree + 1 + 1) → L := Fin.snoc c a
  have hs : ∀ i : Fin (p.natDegree + 1 + 1), IsAlgebraic (level K s i) (s i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast : s (Fin.last _) = a := Fin.snoc_last _ _
      rw [hlast]
      refine over_coefficients hp hpa _ fun k hk => ?_
      refine subset_adjoin K _ ⟨(⟨k, Nat.lt_succ_iff.2 hk⟩ : Fin (p.natDegree + 1)).castSucc, ?_, ?_⟩
      · exact Nat.lt_succ_iff.2 hk
      · exact Fin.snoc_castSucc (α := fun _ => L) a c ⟨k, Nat.lt_succ_iff.2 hk⟩
    · have hj : s j.castSucc = c j := Fin.snoc_castSucc _ _ _
      rw [hj]
      refine algebraic_over _ ?_
      obtain ⟨f, hf, hfx⟩ := hM (p.coeff j)
      refine ⟨f, hf, ?_⟩
      have := congrArg (Subtype.val : M → L) hfx
      rwa [← IntermediateField.coe_val, ← aeval_algHom_apply] at this
  -- so `K(c_0, …, c_n, a)` is finite over `K`, and `a` is one of its elements
  have hfin := (generated s hs).1
  have haE : a ∈ adjoin K (Set.range s) :=
    subset_adjoin K _ ⟨Fin.last _, Fin.snoc_last _ _⟩
  obtain ⟨f, hf, hfa⟩ := (algebraic_of_finite (K := K) (⟨a, haE⟩ : adjoin K (Set.range s))).1
  refine ⟨f, hf, ?_⟩
  have := congrArg (Subtype.val : adjoin K (Set.range s) → L) hfa
  rwa [← IntermediateField.coe_val, ← aeval_algHom_apply] at this

/-- `fld.extensions.transitive.proof`. The equivalence for `K ⊆ M ⊆ L`, and its consequence for the
field `L₀ = algebraicClosure K L` of all elements of `L` that are algebraic over `K`. -/
theorem transitive :
    (∀ M : IntermediateField K L, (∀ x : L, IsAlgebraic K x) ↔
      (∀ x : M, IsAlgebraic K x) ∧ ∀ x : L, IsAlgebraic M x) ∧
    (∀ x : L, x ∈ algebraicClosure K L ↔ IsAlgebraic K x) ∧
    ∀ a : L, IsAlgebraic (algebraicClosure K L) a → a ∈ algebraicClosure K L := by
  have hmem : ∀ x : L, x ∈ algebraicClosure K L ↔ IsAlgebraic K x := fun _ =>
    mem_algebraicClosure_iff
  refine ⟨fun M => ⟨both_steps M, fun h x => algebraic_trans M h.1 (h.2 x)⟩, hmem, fun a ha => ?_⟩
  -- Step 3: `L₀/K` is algebraic, and step 2 applies.
  have h0 : ∀ x : algebraicClosure K L, IsAlgebraic K x := by
    intro x
    obtain ⟨f, hf, hfx⟩ := (hmem x).1 x.2
    exact ⟨f, hf, Subtype.ext ((aeval_algHom_apply (algebraicClosure K L).val x f).symm.trans hfx)⟩
  exact (hmem a).2 (algebraic_trans _ h0 ha)

end Arche.Lessons.First.W7Extensions.Transitive
