import Arche.Lessons.Next.LinCanonical.FieldOfTwo
import Mathlib.NumberTheory.Real.Irrational

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Common
open Polynomial Matrix
open Arche.Lessons.ModulesPid.RationalForm
open Arche.Lessons.Next.LinCanonical.SizeThree
open Arche.Lessons.Next.LinCanonical.FieldOfTwo (exists_of_list)

abbrev Q4 := Matrix (Fin 4) (Fin 4) ℚ
noncomputable def p : ℚ[X] := X ^ 2 - 2

private lemma irreducible : Irreducible p := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show p.natDegree = 2 by unfold p; compute_degree!]
    decide
  · intro q e
    simp [IsRoot, p] at e
    refine irrational_sqrt_two ⟨|q|, ?_⟩
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : (|q| * |q| : ℚ) = 2 := by rw [abs_mul_abs_self]; linarith
    exact_mod_cast this.symm

private lemma forced (A : Q4) (h : minpoly ℚ A = p) :
    HasList A [p,p] ∧ A.charpoly = p ^ 2 := by
  obtain ⟨l, hl, _⟩ := list_unique A
  obtain ⟨as, e, c⟩ := list_polys hl
  rw [h] at e c
  rw [e] at hl
  obtain ⟨m, chain⟩ := list_members hl
  rw [List.pairwise_append] at chain
  have mp := (m p (by simp)).1
  have all (f) (hf : f ∈ as) : f = p := by
    obtain ⟨mf, d⟩ := m f (by simp [hf])
    have dv := chain.2.2 f hf p (by simp)
    have nu : ¬ IsUnit f := fun u => d.ne' (natDegree_eq_zero_of_isUnit u)
    exact eq_of_monic_of_associated mf mp
      ((irreducible.dvd_iff.mp dv).resolve_left nu).symm
  have rep := List.eq_replicate_of_mem all
  have deg := congrArg natDegree c
  rw [List.prod_append, List.prod_singleton, rep, List.prod_replicate, (mp.pow _).natDegree_mul mp,
    mp.natDegree_pow, show p.natDegree = 2 by unfold p; compute_degree!, charpoly_natDegree_eq_dim,
    Fintype.card_fin] at deg
  have len : as.length = 1 := by omega
  rw [len] at rep
  rw [rep] at hl c
  exact ⟨hl, by simpa [sq] using c.symm⟩

private lemma caution : ∃ A B : Q4,
    A.charpoly = B.charpoly ∧ minpoly ℚ A = minpoly ℚ B ∧ ¬ ModulesPid.RationalForm.Similar A B := by
  have hm : (X : ℚ[X]).Monic := monic_X
  have dvd : (X : ℚ[X]) ∣ X ^ 2 := dvd_pow_self X (by decide)
  obtain ⟨A,hA⟩ := exists_of_list (n := 4) (l := ([X,X,X ^ 2] : List ℚ[X]))
    (by simp [hm, hm.pow]) (by simp [dvd]) (by simp)
  obtain ⟨B,hB⟩ := exists_of_list (n := 4) (l := ([X ^ 2,X ^ 2] : List ℚ[X]))
    (by simp [hm.pow]) (by simp) (by simp)
  obtain ⟨_, a, ca⟩ := list_polys hA
  obtain ⟨_, b, cb⟩ := list_polys hB
  refine ⟨A,B,?_,?_,?_⟩
  · rw [← ca, ← cb, ← a, ← b]
    simp [sq, mul_assoc]
  · have ea : X ^ 2 = minpoly ℚ A := by simpa using congrArg List.getLast? a
    have eb : X ^ 2 = minpoly ℚ B := by simpa using congrArg List.getLast? b
    exact ea.symm.trans eb
  · intro h
    have e := (list_unique A).unique hA (list_of_similar h hB)
    exact absurd (congrArg List.length e) (by decide)

theorem least_in_common (A B : Q4) (ha : minpoly ℚ A = p) (hb : minpoly ℚ B = p) :
    Irreducible p ∧ HasList A [p,p] ∧ HasList B [p,p] ∧ A.charpoly = p ^ 2 ∧
    B.charpoly = p ^ 2 ∧ ModulesPid.RationalForm.Similar A B ∧
    ModulesPid.RationalForm.Similar (A.map (algebraMap ℚ ℝ)) (B.map (algebraMap ℚ ℝ)) ∧
    ∃ C D : Q4, C.charpoly = D.charpoly ∧ minpoly ℚ C = minpoly ℚ D ∧ ¬ ModulesPid.RationalForm.Similar C D := by
  obtain ⟨a, ca⟩ := forced A ha
  obtain ⟨b, cb⟩ := forced B hb
  refine ⟨irreducible,a,b,ca,cb,similar_of_list a b,?_,caution⟩
  obtain ⟨s, hs, ea⟩ := a
  obtain ⟨t, ht, eb⟩ := b
  have eq := list_injective (ea.trans eb.symm)
  subst t
  exact (baseChange _ hs).trans (baseChange _ ht).symm

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Common
