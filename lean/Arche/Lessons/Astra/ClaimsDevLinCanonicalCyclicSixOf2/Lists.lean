import Arche.Lessons.Next.LinCanonical.FieldOfTwo

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Lists

open Polynomial Matrix
open Arche.Lessons.Next.LinCanonical.SizeThree
open Arche.Lessons.Next.LinCanonical.FieldOfTwo

def Possible (m : ℝ[X]) (l : List ℝ[X]) : Prop :=
  ∃ A : Matrix (Fin 4) (Fin 4) ℝ, minpoly ℝ A = m ∧ HasList A l

lemma realize {m : ℝ[X]} (l : List ℝ[X])
    (h : ∀ f ∈ l ++ [m], f.Monic ∧ 0 < f.natDegree)
    (c : (l ++ [m]).Pairwise (· ∣ ·)) (d : ((l ++ [m]).map natDegree).sum = 4) :
    Possible m (l ++ [m]) := by
  obtain ⟨A,hA⟩ := exists_of_list h c d
  obtain ⟨as,e,_⟩ := list_polys hA
  refine ⟨A, ?_, hA⟩
  simpa using congrArg List.getLast? e.symm

theorem which_lists :
    let a : ℝ[X] := X - C 1
    let b : ℝ[X] := X - C 2
    let m := a * b
    Possible m [m,m] ∧ ¬ Possible m [a,b,m] ∧ Possible m [a,a,m] ∧
      Possible m [b,b,m] ∧
      ∀ l, Possible m l → l = [m,m] ∨ l = [a,a,m] ∨ l = [b,b,m] := by
  intro a b m
  have ha : a.Monic := monic_X_sub_C _
  have hb : b.Monic := monic_X_sub_C _
  have da : a.natDegree = 1 := natDegree_X_sub_C _
  have db : b.natDegree = 1 := natDegree_X_sub_C _
  have dm : m.natDegree = 2 := by rw [show m = a*b from rfl, ha.natDegree_mul hb, da, db]
  have hm : m.Monic := ha.mul hb
  have am : a ∣ m := dvd_mul_right _ _
  have bm : b ∣ m := dvd_mul_left _ _
  refine ⟨realize [m] ?_ ?_ ?_, ?_, realize [a,a] ?_ ?_ ?_, realize [b,b] ?_ ?_ ?_, ?_⟩
  · simp [hm,dm]
  · simp
  · simp [dm]
  · rintro ⟨A,_,hl⟩
    have d := ((List.pairwise_cons.mp (list_members hl).2).1 b (by simp))
    have e := eq_of_monic_of_dvd_of_natDegree_le ha hb d (by omega)
    norm_num [a,b] at e
    have H := congrArg (eval (0 : ℝ)) e
    norm_num at H
  · simp [ha,da,hm,dm]
  · simp [am]
  · simp [da,dm]
  · simp [hb,db,hm,dm]
  · simp [bm]
  · simp [db,dm]
  rintro l ⟨A,hA,hl⟩
  obtain ⟨as,rfl,hc⟩ := list_polys hl
  rw [hA] at hl hc ⊢
  obtain ⟨mem,chain⟩ := list_members hl
  obtain ⟨pair,_,dvd⟩ := List.pairwise_append.mp chain
  have spec (p) (hp : p ∈ as) : p.Monic ∧ 0 < p.natDegree ∧ p ∣ m :=
    ⟨(mem p (by simp [hp])).1,(mem p (by simp [hp])).2,dvd p hp m (by simp)⟩
  have deg : (as.map natDegree).sum = 2 := by
    have H := natDegree_multiset_prod_of_monic ((as ++ [m]) : Multiset ℝ[X])
      fun f hf => (mem f hf).1
    simpa [hc,dm] using H
  rcases as with _|⟨p,as⟩
  · simp at deg
  have ⟨mp,pp,dp⟩ := spec p (by simp)
  rcases as with _|⟨q,as⟩
  · simp at deg
    have := eq_of_monic_of_dvd_of_natDegree_le mp hm dp (by omega)
    exact Or.inl (by simp [this])
  have ⟨mq,pq,_⟩ := spec q (by simp)
  simp only [List.map_cons,List.sum_cons] at deg
  have ep : p.natDegree = 1 := by omega
  have eq := eq_of_monic_of_dvd_of_natDegree_le mp mq
    ((List.pairwise_cons.mp pair).1 q (by simp)) (by omega)
  rcases as with _|⟨r,rs⟩
  · right
    rcases (irreducible_of_natDegree_eq_one ep).prime.dvd_or_dvd dp with d|d
    · have h := eq_of_monic_of_dvd_of_natDegree_le mp ha d (by omega)
      exact Or.inl (by simp [eq,h])
    · have h := eq_of_monic_of_dvd_of_natDegree_le mp hb d (by omega)
      exact Or.inr (by simp [eq,h])
  · have := (spec r (by simp)).2.1
    simp only [List.map_cons,List.sum_cons] at deg
    omega

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Lists
