import Mathlib

namespace Arche.Lessons.Matroids.SymmetricExchange
open Finset

variable {E : Type} [DecidableEq E]

structure Rank (E : Type) [DecidableEq E] where
  r : Finset E → ℕ
  bound : ∀ S, r S ≤ S.card
  mono : ∀ {S T}, S ⊆ T → r S ≤ r T
  sub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

variable (M : Rank E)

lemma increment (S : Finset E) (x : E) : M.r (insert x S) ≤ M.r S + 1 := by
  have h := M.sub {x} S
  rw [singleton_union] at h
  have l := M.bound {x}
  rw [card_singleton] at l
  omega

lemma flat (S D : Finset E) (h : ∀ y ∈ D, M.r (insert y S) = M.r S) :
    M.r (S ∪ D) = M.r S := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D _ ih =>
    rw [union_insert]
    have a := ih (fun z hz => h z (mem_insert_of_mem hz))
    have b := h y (mem_insert_self _ _)
    have c := M.sub (insert y S) (S ∪ D)
    rw [show insert y S ∪ (S ∪ D) = insert y (S ∪ D) by ext; simp] at c
    have := M.mono (show S ⊆ insert y S ∩ (S ∪ D) by intro z hz; simp [hz])
    have := M.mono (show S ⊆ insert y (S ∪ D) by intro z hz; simp [hz])
    omega

variable [Fintype E]
def Base (B : Finset E) := M.r B = B.card ∧ B.card = M.r univ

lemma free {B : Finset E} (b : Base M B) {S : Finset E} (s : S ⊆ B) :
    M.r S = S.card := by
  have h := M.sub S (B \ S)
  rw [union_sdiff_of_subset s,b.1] at h
  have := M.bound (B \ S)
  have := card_sdiff_of_subset s
  have := M.bound S
  have := card_le_card s
  omega

/-- comb.matroids.symmetric-exchange.proof -/
theorem certificate {B C : Finset E} (b : Base M B) (c : Base M C)
    {x : E} (hx : x ∈ B) (nx : x ∉ C) :
    ∃ y ∈ C \ B, Base M (insert y (B.erase x)) ∧ Base M (insert x (C.erase y)) := by
  classical
  let D := C.filter fun y => Base M (insert x (C.erase y))
  have ds : D ⊆ C := filter_subset _ _
  let good := fun S : Finset E => M.r (insert x S) = S.card
  have gc : good C := by
    exact le_antisymm ((M.mono (subset_univ _)).trans c.2.ge)
      (c.1 ▸ M.mono (subset_insert x C) : C.card ≤ M.r (insert x C))
  have del (y) (hy : y ∈ C) (ny : y ∉ D) : good (C.erase y) := by
    have e := card_erase_add_one hy
    have l := M.mono (subset_insert x (C.erase y))
    rw [free M c (erase_subset _ _)] at l
    have u := increment M (C.erase y) x
    rw [free M c (erase_subset _ _)] at u
    unfold good
    by_contra hn
    apply ny
    refine mem_filter.mpr ⟨hy,?_⟩
    unfold Base
    rw [card_insert_of_notMem (by simp [nx]),e,c.2]
    have := c.2
    omega
  have both (S T : Finset E) (s : S ⊆ C) (t : T ⊆ C) (p : good S) (q : good T) :
      good (S ∩ T) := by
    have h := M.sub (insert x S) (insert x T)
    rw [show insert x S ∪ insert x T = insert x (S ∪ T) by ext; simp,
        show insert x S ∩ insert x T = insert x (S ∩ T) by ext; simp; tauto] at h
    have u := M.mono (subset_insert x (S ∪ T))
    have v := M.mono (subset_insert x (S ∩ T))
    rw [free M c (union_subset s t)] at u
    rw [free M c (inter_subset_left.trans s)] at v
    have := card_union_add_card_inter S T
    unfold good at *
    omega
  have all (L : Finset E) (l : L ⊆ C \ D) : good (C \ L) := by
    induction L using Finset.induction_on with
    | empty => simpa
    | @insert y L _ ih =>
      obtain ⟨hy,ny⟩ := mem_sdiff.mp (l (mem_insert_self _ _))
      rw [show C \ insert y L = (C \ L) ∩ C.erase y by ext; simp; tauto]
      exact both _ _ sdiff_subset (erase_subset _ _) (ih ((subset_insert _ _).trans l)) (del y hy ny)
  have gd := all _ Subset.rfl
  rw [show C \ (C \ D) = D by ext z; have := @ds z; simp; tauto] at gd
  let F := B.erase x
  have ef : F.card + 1 = B.card := card_erase_add_one hx
  have rf : M.r F = F.card := free M b (erase_subset _ _)
  have ex : ∃ y ∈ D, M.r (insert y F) ≠ M.r F := by
    by_contra! h
    have a := flat M F D h
    have k := M.sub (F ∪ D) (insert x D)
    have n : x ∉ D := fun he => nx (ds he)
    rw [show (F ∪ D) ∩ insert x D = D by ext; simp [F]; aesop,
      free M c ds, show M.r (insert x D) = D.card from gd] at k
    have l := M.mono (show B ⊆ F ∪ D ∪ insert x D by intro z hz; simp [F,hz]; tauto)
    rw [b.1] at l
    omega
  obtain ⟨y,hy,r⟩ := ex
  have nf : y ∉ F := fun he => r (congrArg M.r (insert_eq_of_mem he))
  obtain ⟨yc,bc⟩ := mem_filter.mp hy
  have nb : y ∉ B := fun he => nf (mem_erase.mpr ⟨by aesop,he⟩)
  have := increment M F y
  have := M.mono (subset_insert y F)
  refine ⟨y,mem_sdiff.mpr ⟨yc,nb⟩,?_,bc⟩
  change M.r (insert y F) = _ ∧ (insert y F).card = _
  rw [card_insert_of_notMem nf,ef]
  exact ⟨by omega,b.2⟩

end Arche.Lessons.Matroids.SymmetricExchange
