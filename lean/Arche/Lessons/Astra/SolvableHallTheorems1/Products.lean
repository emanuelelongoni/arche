import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! The product set of pairwise permuting subgroups and its order. -/
namespace Arche.Lessons.Astra.SolvableHallTheorems1.Products
open scoped Pointwise

variable {G : Type*} [Group G]

/-- For two permuting subgroups the product set already is their join. -/
theorem pair (H K : Subgroup G)
    (h : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (H : Set G) * (K : Set G) = ↑(H ⊔ K : Subgroup G) := by
  let L : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      one_mem' := ⟨1,H.one_mem,1,K.one_mem,one_mul _⟩
      inv_mem' := by
        rintro _ ⟨a,ha,b,hb,rfl⟩
        rw [h]
        exact ⟨b⁻¹,K.inv_mem hb,a⁻¹,H.inv_mem ha,(mul_inv_rev _ _).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
        have mid : b*c ∈ (K : Set G) * (H : Set G) := ⟨b,hb,c,hc,rfl⟩
        rw [←h] at mid
        obtain ⟨e,he,f,hf,ef⟩ := mid
        refine ⟨a*e,H.mul_mem ha he,f*d,K.mul_mem hf hd,?_⟩
        change e*f = b*c at ef
        simpa only [mul_assoc] using congrArg (fun x => a*x*d) ef }
  rw [Subgroup.sup_eq_closure_mul]
  exact congrArg SetLike.coe (Subgroup.closure_eq L).symm

/-- Multiplication is bijective onto the product if the orders are coprime. -/
theorem pair_card (H K : Subgroup G) (h : (Nat.card H).Coprime (Nat.card K)) :
    Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card H * Nat.card K := by
  let m : H × K → ↥((H : Set G) * (K : Set G)) := fun p =>
    ⟨p.1.val * p.2.val, p.1.val,p.1.property,p.2.val,p.2.property,rfl⟩
  have bij : Function.Bijective m := by
    constructor
    · intro p q he
      exact Subgroup.mul_injective_of_disjoint (Subgroup.disjoint_of_coprime_natCard h)
        (congrArg Subtype.val he)
    · rintro ⟨_,a,ha,b,hb,rfl⟩
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective m bij)).symm.trans (Nat.card_prod _ _)

variable (S : ℕ → Subgroup G)

private theorem head_comm (i : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, i ≠ j → (S i : Set G) * (S j : Set G) = (S j : Set G) * (S i : Set G)) :
    Commute (S i : Set G) (l.map (fun j => (S j : Set G))).prod := by
  apply Commute.list_prod_right
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  rcases eq_or_ne i j with rfl|ne
  · exact Commute.refl _
  · exact h j hj ne

/-- Order independence and the subgroup property need no finiteness or
coprimality assumptions, and even allow repeated indices. -/
theorem product_set (l : List ℕ)
    (comm : ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
      (S i : Set G) * (S j : Set G) = (S j : Set G) * (S i : Set G)) :
    (l.map (fun i => (S i : Set G))).prod = ↑(⨆ i ∈ l.toFinset, S i : Subgroup G) := by
  induction l with
  | nil => simp; rfl
  | cons i l ih =>
    have ht := ih fun a ha b hb => comm a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    have h := head_comm S i l fun j hj => comm i (by simp) j (List.mem_cons_of_mem i hj)
    rw [ht] at h
    rw [List.map_cons,List.prod_cons,ht,List.toFinset_cons,Finset.iSup_insert]
    exact pair _ _ h.eq

theorem products [Finite G] (l : List ℕ) (nd : l.Nodup)
    (comm : ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
      (S i : Set G) * (S j : Set G) = (S j : Set G) * (S i : Set G))
    (cop : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → (Nat.card (S i)).Coprime (Nat.card (S j))) :
    (l.map (fun i => (S i : Set G))).prod = ↑(⨆ i ∈ l.toFinset, S i : Subgroup G) ∧
    Nat.card (⨆ i ∈ l.toFinset, S i : Subgroup G) = ∏ i ∈ l.toFinset, Nat.card (S i) := by
  refine ⟨product_set S l comm,?_⟩
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have hc := fun a ha b hb => comm a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    have ht := ih hd hc fun a ha b hb => cop a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    have h := head_comm S i l fun j hj => comm i (by simp) j (List.mem_cons_of_mem i hj)
    rw [product_set S l hc] at h
    have cp : (Nat.card (S i)).Coprime (Nat.card (⨆ j ∈ l.toFinset, S j : Subgroup G)) := by
      rw [ht,Nat.coprime_prod_right_iff]
      intro j hj
      have hm := List.mem_toFinset.mp hj
      exact cop i (by simp) j (List.mem_cons_of_mem i hm) (by rintro rfl; contradiction)
    have key := pair_card _ _ cp
    rw [pair _ _ h.eq,ht] at key
    rw [List.toFinset_cons,Finset.iSup_insert,Finset.prod_insert (by simpa)]
    exact key

end Arche.Lessons.Astra.SolvableHallTheorems1.Products
