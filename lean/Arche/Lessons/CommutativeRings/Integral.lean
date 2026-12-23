import Mathlib

namespace Arche.Lessons.CommutativeRings.Integral

open Polynomial Algebra
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem powers (b : B) (h : IsIntegral A b) : Module.Finite A (adjoin A {b}) := by
  classical
  obtain ⟨p, hp, eval⟩ := h
  rw [← aeval_def] at eval
  let S := (Finset.range p.natDegree).image (b ^ ·)
  let V := Submodule.span A (S : Set B)
  have low (i : ℕ) (hi : i < p.natDegree) : b ^ i ∈ V :=
    Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
  have relation : b ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, algebraMap A B (p.coeff i) * b ^ i := by
    conv_lhs at eval => arg 2; rw [p.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
    simp only [map_add, map_sum, map_mul, aeval_C, map_pow, aeval_X,
      hp.coeff_natDegree, map_one, one_mul] at eval
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eval)
  have allPow (n : ℕ) : b ^ n ∈ V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < p.natDegree
      · exact low n hn
      rw [show n = p.natDegree + (n-p.natDegree) by omega, pow_add, relation,
        neg_mul, Finset.sum_mul]
      apply V.neg_mem
      apply V.sum_mem
      intro i hi
      rw [mul_assoc, ← pow_add, ← Algebra.smul_def]
      exact V.smul_mem _ (ih _ (by have := Finset.mem_range.mp hi; omega))
  refine Module.Finite.of_fg (N := (adjoin A {b}).toSubmodule) ?_
  refine ⟨S, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    exact (adjoin A {b}).pow_mem (subset_adjoin rfl) i
  · rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact allPow n

private theorem determinant (C : Subalgebra A B) [Module.Finite A C] (x : C) :
    IsIntegral A (x : B) := by
  let L := Algebra.lmul A C
  obtain ⟨p, hp, he⟩ := LinearMap.exists_monic_and_aeval_eq_zero A (L x)
  rw [aeval_algHom, AlgHom.comp_apply] at he
  have atOne := congrArg (fun f : Module.End A C => f 1) he
  have root : aeval x p = 0 := by
    change aeval x p * 1 = 0 at atOne
    rwa [mul_one] at atOne
  exact (show IsIntegral A x from ⟨p, hp, by rwa [← aeval_def]⟩).map C.val

-- Specifying the leading slot works even when 1 = 0, where the natural
-- degree of every polynomial is zero.
def Equation (A : Type*) [CommRing A] [Algebra A B] (b : B) : Prop :=
  ∃ (n : ℕ) (p : A[X]), 0 < n ∧ p.natDegree ≤ n ∧ p.coeff n = 1 ∧ aeval b p = 0

private theorem toIntegral (b : B) (h : Equation A b) : IsIntegral A b := by
  obtain ⟨n,p,_,le,top,root⟩ := h
  exact ⟨p, monic_of_natDegree_le_of_coeff_eq_one n le top, by rwa [← aeval_def]⟩

private theorem positive (b : B) (h : IsIntegral A b) : Equation A b := by
  obtain ⟨p,hm,he⟩ := h
  rw [← aeval_def] at he
  by_cases hn : 0 < p.natDegree
  · exact ⟨_,p,hn,le_rfl,hm.coeff_natDegree,he⟩
  refine ⟨p.natDegree+1, p*X, Nat.succ_pos _, ?_, ?_, by rw [map_mul, he, zero_mul]⟩
  · exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  · rw [coeff_mul_X, hm.coeff_natDegree]

/-- ring.comm.integral.proof. The three implications in cyclic order. -/
theorem certificate (b : B) :
    (Equation A b → Module.Finite A (adjoin A {b})) ∧
    (Module.Finite A (adjoin A {b}) →
      ∃ C : Subalgebra A B, adjoin A {b} ≤ C ∧ Module.Finite A C) ∧
    ((∃ C : Subalgebra A B, adjoin A {b} ≤ C ∧ Module.Finite A C) → Equation A b) := by
  refine ⟨fun h => powers b (toIntegral b h), fun h => ⟨_, le_rfl, h⟩, ?_⟩
  rintro ⟨C, hC, fin⟩
  apply positive
  exact determinant C ⟨b, hC (subset_adjoin rfl)⟩

end Arche.Lessons.CommutativeRings.Integral
