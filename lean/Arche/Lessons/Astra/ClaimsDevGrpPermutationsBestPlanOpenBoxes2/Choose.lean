import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Choose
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
      rw [Fin.univ_succ, cons_eq_insert, image_insert, z, map_eq_image, image_image]
      change insert x (univ.image (fun i : Fin k => f i.succ)) = S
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
            | zero => simp at hj
            | succ j => exact ⟨j,Fin.succ_le_succ_iff.mp hj,(u j).symm⟩
          · rintro ⟨j,hj,rfl⟩
            exact ⟨j.succ,Fin.succ_le_succ_iff.mpr hj,u j⟩
        rw [a,u]
        exact hg i

lemma exists_row (P : Fin n → Plan n) (s : Arr n) :
    ∃ r : Arr n, ∀ i, Greedy P s ((Ici i).image r) (r i) := by
  obtain ⟨f,h,_,g⟩ := enumeration P s n univ (by simp)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h), g⟩

def reveal (P : Fin n → Plan n) (s : Arr n) : Arr n := (exists_row P s).choose

lemma picked (P : Fin n → Plan n) (s : Arr n) (i : Fin n) :
    Greedy P s ((Ici i).image (reveal P s)) (reveal P s i) :=
  (exists_row P s).choose_spec i

lemma nextBox (P : Plan n) (s t : Arr n) (S : Finset (Fin n)) (x : Fin n)
    (h : ∀ y ∈ S, (row P s).symm x ≤ (row P s).symm y)
    (agree : ∀ y ∉ S, s.symm y = t.symm y) :
    s.symm x = P.order t ((row P s).symm x) := by
  have aux (i : Fin n) (hi : i ≤ (row P s).symm x) : P.order s i = P.order t i := by
    apply P.causal
    intro j hj
    have lt := hj.trans_le hi
    have out : row P s j ∉ S := fun e => by
      have a := h _ e
      rw [Equiv.symm_apply_apply] at a
      exact lt.not_ge a
    apply t.symm.injective
    change t.symm (row P s j) = _
    rw [Equiv.symm_apply_apply, ← agree (row P s j) out]
    exact s.symm_apply_apply _
  rw [← aux _ le_rfl]
  exact ((P.order s).apply_symm_apply (s.symm x)).symm

lemma index_le (P : Plan n) (s t : Arr n) (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ S)
    (h : ∀ y ∈ S, (row P s).symm x ≤ (row P s).symm y)
    (ht : ∀ y ∈ S, (row P t).symm x ≤ (row P t).symm y)
    (agree : ∀ y ∉ S, s.symm y = t.symm y) :
    (row P t).symm x ≤ (row P s).symm x := by
  let j := (row P s).symm x

  have mem : row P t j ∈ S := by
    by_contra he
    have a := agree _ he
    have e := nextBox P s t S x h agree
    have f : t.symm (row P t j) = s.symm x := (t.symm_apply_apply _).trans e.symm
    exact he ((s.symm.injective (a.trans f)).symm ▸ hx)
  simpa [j] using ht _ mem

theorem inject (P : Fin n → Plan n) : Function.Injective (reveal P) := by
  intro s t e
  let r := reveal P s
  have same (i : Fin n) : s.symm (r i) = t.symm (r i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let S := (Ici i).image r
      have ht : Greedy P t S (r i) := by
        unfold S r
        rw [e]
        exact picked _ _ _
      obtain ⟨p,hp,hmin,h⟩ := picked P s i
      obtain ⟨q,hq,hmin',h'⟩ := ht
      have eq := le_antisymm (hmin q hq) (hmin' p hp)
      subst q
      have agree (y) (hy : y ∉ S) : s.symm y = t.symm y := by
        obtain ⟨j,rfl⟩ := r.surjective y
        exact ih j (lt_of_not_ge fun hj => hy (mem_image_of_mem _ (mem_Ici.mpr hj)))
      have hx : r i ∈ S := mem_image_of_mem _ (mem_Ici.mpr le_rfl)
      have idx := le_antisymm (index_le (P p) s t S _ hx h h' agree)
        (index_le (P p) t s S _ hx h' h fun y hy => (agree y hy).symm)
      rw [nextBox (P p) s t S (r i) h agree, ← idx]
      exact (P p).order t |>.apply_symm_apply (t.symm (r i))
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := r.surjective x
  exact same i

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Choose
