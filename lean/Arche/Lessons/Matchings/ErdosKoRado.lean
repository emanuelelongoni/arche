import Mathlib
import Arche.Lessons.Matchings.Sperner

namespace Arche.Lessons.Matchings.ErdosKoRado
open Finset Sperner
open scoped Classical
variable {n k : ℕ}

def Meet (F : Family n) := ∀ s ∈ F, ∀ t ∈ F, ∃ x, x ∈ s ∧ x ∈ t

section Circle
variable [NeZero n]

def arc (a : Fin n) (k : ℕ) := (univ : Finset (Fin n)).filter fun x => (x-a).val < k

lemma arc_card (a : Fin n) (h : k ≤ n) : (arc a k).card = k := by
  refine Eq.trans ?_ (first_card h : (first n k).card = k)
  apply card_bij' (fun x _ => x-a) (fun x _ => x+a)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x hx
    simpa [first,arc] using hx
  · exact fun _ _ => sub_add_cancel _ _
  exact fun _ _ => add_sub_cancel_right _ _

-- The two possible starts for a cut differ by k positions.
lemma close {a b x : Fin n} (i : x ∈ arc a k) (j : x ∈ arc b k) :
    (b-a).val < k ∨ n < (b-a).val + k := by
  have r : (x-a).val < k := (mem_filter.mp i).2
  have s : (x-b).val < k := (mem_filter.mp j).2
  have e : (x-a).val = ((x-b)+(b-a)).val := by congr 1; abel
  rw [Fin.val_add_eq_ite] at e
  split at e <;> omega

def slot (k : ℕ) (d : Fin n) := if d.val < k then d.val else d.val+k-n

lemma uniqueSlot (hn : 2*k ≤ n) (a b c : Fin n)
    (_i : (b-a).val < k ∨ n < (b-a).val + k)
    (j : (c-a).val < k ∨ n < (c-a).val + k)
    (r : (c-b).val < k ∨ n < (c-b).val + k)
    (eq : slot k (b-a) = slot k (c-a)) : b = c := by
  have e : (c-a).val = ((c-b)+(b-a)).val := by congr 1; abel
  rw [Fin.val_add_eq_ite] at e
  suffices (b-a).val = (c-a).val from sub_left_inj.mp (Fin.ext this)
  unfold slot at eq
  split_ifs at eq <;> split at e <;> omega

lemma circle {F : Family n} (h : Meet F) (hn : 2*k ≤ n) (p : Equiv.Perm (Fin n)) :
    ((F ×ˢ univ).filter fun z : Finset (Fin n) × Fin n => Hit (arc z.2 k) z.1 p).card ≤ k := by
  let D := (F ×ˢ univ).filter fun z : Finset (Fin n) × Fin n => Hit (arc z.2 k) z.1 p
  have near : ∀ u ∈ D, ∀ v ∈ D,
      (v.2-u.2).val < k ∨ n < (v.2-u.2).val + k := by
    intro u hu v hv
    obtain ⟨i,r⟩ := mem_filter.mp hu
    obtain ⟨j,s⟩ := mem_filter.mp hv
    obtain ⟨x,hx,hy⟩ := h _ (mem_product.mp i).1 _ (mem_product.mp j).1
    obtain ⟨y,rfl⟩ := p.surjective x
    exact close ((r y).mpr hx) ((s y).mpr hy)
  change D.card ≤ k
  by_cases hd : D.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hd]
  obtain ⟨u,i⟩ := hd
  refine le_trans ?_ (card_range k).le
  apply card_le_card_of_injOn (fun z => slot k (z.2-u.2))
  · intro z hz
    have := near u i z hz
    apply mem_range.mpr
    dsimp only [slot]
    split <;> omega
  · intro v j w l eq
    have e := uniqueSlot hn u.2 v.2 w.2 (near u i v j) (near u i w l) (near v j w l) eq
    apply Prod.ext _ e
    ext x
    obtain ⟨y,rfl⟩ := p.surjective x
    rw [← (mem_filter.mp j).2 y,← (mem_filter.mp l).2 y,e]

lemma average (F : Family n) (uniform : ∀ s ∈ F, s.card = k)
    (h : Meet F) (hn : 2*k ≤ n) :
    F.card * n * (k.factorial * (n-k).factorial) ≤ n.factorial * k := by
  let H := fun z : Finset (Fin n) × Fin n => Hit (arc z.2 k) z.1
  have bd := doubleCount (F ×ˢ univ) univ H k (fun p _ => circle h hn p)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin] at bd
  refine le_trans (le_of_eq ?_) bd
  have hh (z : Finset (Fin n) × Fin n) (hz : z ∈ F ×ˢ univ) :
      (univ.filter (H z)).card = k.factorial * (n-k).factorial := by
    have r := arc_card z.2 (show k ≤ n by omega)
    unfold H
    rw [count _ _ (r.trans (uniform _ (mem_product.mp hz).1).symm),r]
  rw [sum_congr rfl hh,sum_const,card_product,card_univ,Fintype.card_fin,smul_eq_mul]
end Circle

def star (a : Fin n) (k : ℕ) := ((univ : Finset (Fin n)).powersetCard k).filter (a ∈ ·)

lemma sharpStar (a : Fin n) (hk : 1 ≤ k) :
    (∀ s ∈ star a k, s.card = k) ∧ Meet (star a k) ∧ (star a k).card = (n-1).choose (k-1) := by
  refine ⟨fun s i => (mem_powersetCard.mp (mem_filter.mp i).1).2,
    fun s i t j => ⟨a,(mem_filter.mp i).2,(mem_filter.mp j).2⟩,?_⟩
  have size : (univ.erase a).card = n-1 := by simp
  refine Eq.trans ?_ (show ((univ.erase a).powersetCard (k-1)).card = _ by
    rw [card_powersetCard,size])
  refine card_bij' (fun s _ => s.erase a) (fun s _ => insert a s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨i,j⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),
      by rw [card_erase_of_mem j,(mem_powersetCard.mp i).2]⟩
  · intro s hs
    obtain ⟨i,j⟩ := mem_powersetCard.mp hs
    have ne : a ∉ s := fun l => (mem_erase.mp (i l)).1 rfl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_notMem ne,j]; omega⟩,mem_insert_self _ _⟩
  · exact fun s hs => insert_erase (mem_filter.mp hs).2
  exact fun s hs => erase_insert (fun l => (mem_erase.mp ((mem_powersetCard.mp hs).1 l)).1 rfl)

/-- comb.order.erdos-ko-rado.proof -/
theorem katona (hk : 1 ≤ k) (hn : 2*k ≤ n) (F : Family n)
    (uniform : ∀ s ∈ F, s.card = k) (h : Meet F) :
    F.card ≤ (n-1).choose (k-1) ∧
    ∀ a : Fin n, (∀ s ∈ star a k, s.card = k) ∧ Meet (star a k) ∧
      (star a k).card = (n-1).choose (k-1) := by
  refine ⟨?_,fun a => sharpStar a hk⟩
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have bd := average F uniform h hn
      simp only [Nat.succ_sub_succ_eq_sub,Nat.factorial_succ] at bd
      simp only [Nat.succ_sub_one]
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (n+1)*(k+1)*(k.factorial*(n-k).factorial)
        by positivity)
      calc
        _ = F.card * (n+1) * ((k+1)*k.factorial * (n-k).factorial) := by ring
        _ ≤ _ := bd
        _ = _ := by
          rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)]
          ring


/-- comb.order.erdos-ko-rado.proof, complementary choices in the boundary case. -/
theorem complementary (hk : 1 ≤ k) (hn : n = 2*k) (F : Family n)
    (uniform : ∀ s ∈ F, s.card = k)
    (pick : ∀ s : Finset (Fin n), s.card = k → (s ∈ F ↔ sᶜ ∉ F)) :
    Meet F ∧ F.card = (n-1).choose (k-1) := by
  have meet : Meet F := by
    intro s i t j
    by_contra! h
    have sub : s ⊆ tᶜ := fun x hx => mem_compl.mpr (h x hx)
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_compl,Fintype.card_fin,uniform t j,uniform s i]
      omega)
    exact (pick t (uniform t j)).mp j (eq ▸ i)
  refine ⟨meet,le_antisymm (katona hk hn.ge F uniform meet).1 ?_⟩
  let a : Fin n := ⟨0,by omega⟩
  rw [← (sharpStar a hk).2.2]
  apply card_le_card_of_injOn (fun s => if s ∈ F then s else sᶜ)
  · intro s i
    dsimp
    split
    · assumption
    exact of_not_not (mt (pick s ((sharpStar a hk).1 s i)).mpr ‹_›)
  · intro s i t j e
    have u := (mem_filter.mp i).2
    have v := (mem_filter.mp j).2
    dsimp at e
    split_ifs at e
    · exact e
    · exact (mem_compl.mp (e ▸ u) v).elim
    · exact (mem_compl.mp (e.symm ▸ v) u).elim
    exact compl_injective e

/-- comb.order.erdos-ko-rado.proof, the triangle on four points. -/
theorem triangle :
    let F : Family 4 := {{0,1},{0,2},{1,2}}
    (∀ s ∈ F, s.card = 2) ∧ Meet F ∧ F.card = Nat.choose 3 1 ∧
      ¬∃ x, ∀ s ∈ F, x ∈ s := by
  dsimp [Meet]
  decide

end Arche.Lessons.Matchings.ErdosKoRado
