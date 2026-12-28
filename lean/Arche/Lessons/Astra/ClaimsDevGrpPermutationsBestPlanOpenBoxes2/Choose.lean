import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Choose
open Set
noncomputable section
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Finset
open scoped Classical
variable {n : ℕ}

/-- Choose the least remaining person, then the earliest remaining slip
in that person's private observation order. -/
def Greedy (P : Fin n → Plan n) (s : Arr n) (S : Finset (Fin n)) (x : Fin n) :=
  ∃ p ∈ S, (∀ y ∈ S, p ≤ y) ∧
    ∀ y ∈ S, (row (P p) s).symm x ≤ (row (P p) s).symm y

lemma enumeration (P : Fin n → Plan n) (s : Arr n) (k : ℕ)
    (S : Finset (Fin n)) (h : S.card = k) :
    ∃ r : Fin k → Fin n, Function.Injective r ∧ univ.image r = S ∧
      ∀ i, Greedy P s ((Ici i).image r) (r i) := by
  induction k generalizing S with
  | zero =>
    subst_vars
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [card_eq_zero.mp h], fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' hs
    obtain ⟨x,hx,least⟩ := exists_min_image S (row (P p) s).symm hs
    obtain ⟨r,hr,he,hg⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    let f : Fin (k+1) → Fin n := Fin.cons x r
    have z : f 0 = x := rfl
    have u (i : Fin k) : f i.succ = r i := Fin.cons_succ _ _ _
    have ne (i : Fin k) : r i ≠ x := by
      have hi : r i ∈ S.erase x := he ▸ mem_image_of_mem r (mem_univ i)
      exact (mem_erase.mp hi).1
    have im : univ.image f = S := by
      rw [Fin.univ_succ, image_insert, z, image_map]
      change insert x (univ.image (fun i => f i.succ)) = S
      simp_rw [u, he, insert_erase hx]
    refine ⟨f, ?_, im, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [z,u,ne,Ne.symm (ne _),hr.eq_iff]
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [z, show Ici (0 : Fin (k+1)) = univ by ext; simp, im]
        exact ⟨p,min'_mem _ _,fun y hy => min'_le _ _ hy,least⟩
      | succ i =>
        have a : (Ici i.succ).image f = (Ici i).image r := by
          ext y
          simp only [mem_image,mem_Ici]
          constructor
          · rintro ⟨j,hj,rfl⟩
            cases j using Fin.cases with
            | zero => omega
            | succ j => exact ⟨j,by omega,(u j).symm⟩
          · rintro ⟨j,hj,rfl⟩
            exact ⟨j.succ,by omega,u j⟩
        rw [a,u]
        exact hg i

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Choose
