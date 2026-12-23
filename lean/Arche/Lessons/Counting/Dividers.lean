import Mathlib

namespace Arche.Lessons.Counting.Dividers
open Finset

private def gaps (n : ℕ) := (compositionEquiv n).trans (compositionAsSetEquiv n)

private lemma blocks (n : ℕ) (hn : 0 < n) (s : Finset (Fin (n-1))) :
    ((gaps n).symm s).length = #s + 1 := by
  let f : Fin (n-1) → Fin (n+1) := fun i => ⟨i.val+1, by omega⟩
  have inj : Function.Injective f := by
    intro i j e
    simpa [f,Fin.ext_iff] using e
  have zero : (0 : Fin (n+1)) ∉ insert (Fin.last n) (s.image f) := by
    simp [Fin.ext_iff,f]
    omega
  have last : Fin.last n ∉ s.image f := by
    simp [Fin.ext_iff,f]
    intros; omega
  let c := (compositionAsSetEquiv n).symm s
  have desc : c.boundaries = insert 0 (insert (Fin.last n) (s.image f)) := by
    ext i
    unfold c compositionAsSetEquiv
    simp only [Equiv.coe_fn_symm_mk, Set.mem_toFinset, Set.mem_ofPred_eq, mem_insert, mem_image]
    simp only [f,Fin.ext_iff]
    grind
  change c.toComposition.length = _
  rw [CompositionAsSet.toComposition_length, CompositionAsSet.length, desc,
    card_insert_of_notMem zero, card_insert_of_notMem last, card_image_of_injective _ inj]
  omega

private lemma positive (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    Nat.card {c : Composition n // c.length = k} = (n-1).choose (k-1) := by
  let S := (univ : Finset (Fin (n-1))).powersetCard (k-1)
  have e : {c : Composition n // c.length = k} ≃ ↥S :=
    (gaps n).subtypeEquiv (by
      intro c
      have h := blocks n hn (gaps n c)
      rw [Equiv.symm_apply_apply] at h
      simp only [S, mem_powersetCard, subset_univ, true_and]
      omega)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [S]

def weak (n k : ℕ) := {l : List ℕ // l.length = k ∧ l.sum = n}

private lemma shiftSum (l : List ℕ) : (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private lemma undo (l : List ℕ) (h : ∀ i ∈ l, 0 < i) :
    (l.map Nat.pred).map Nat.succ = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [ih h.2]; omega

private def shift (n k : ℕ) : weak n k ≃ {c : Composition (n+k) // c.length = k} where
  toFun l := ⟨⟨l.val.map Nat.succ, by simp, by rw [shiftSum,l.property.1,l.property.2]⟩,
    by simp [Composition.length,l.property.1]⟩
  invFun c := ⟨c.val.blocks.map Nat.pred, by
    have h : c.val.blocks.length = k := c.property
    have e := shiftSum (c.val.blocks.map Nat.pred)
    rw [undo _ (fun _ hi => c.val.blocks_pos hi), Composition.blocks_sum, List.length_map,h] at e
    exact ⟨by simp [h], by omega⟩⟩
  left_inv l := by apply Subtype.ext; simp [show Nat.pred ∘ Nat.succ = id from rfl]
  right_inv c := by
    apply Subtype.ext
    ext1
    exact undo _ (fun _ hi => c.val.blocks_pos hi)

/-- comb.count.stars-and-bars.proof. Positive lists via gaps, then add one to each entry. -/
theorem dividers (n k : ℕ) (hk : 0 < k) :
    (0 < n → Nat.card {c : Composition n // c.length = k} = (n-1).choose (k-1)) ∧
    Nat.card (weak n k) = (n+k-1).choose (k-1) := by
  refine ⟨fun hn => positive n k hn hk, ?_⟩
  rw [Nat.card_congr (shift n k), positive _ _ (by omega) hk]

private lemma marked (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) :
    #(s.powerset.filter (fun t => a ∈ t)) = 2^(#s-1) := by
  rw [← card_erase_of_mem ha, ← card_powerset]
  apply card_bij' (fun t _ => t.erase a) (fun u _ => insert a u)
  · exact fun t ht => insert_erase (mem_filter.mp ht).2
  · exact fun u hu => erase_insert (fun h => notMem_erase a s ((mem_powerset.mp hu) h))
  · intro t ht
    exact mem_powerset.mpr (erase_subset_erase a (mem_powerset.mp (mem_filter.mp ht).1))
  · intro u hu
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha
      ((mem_powerset.mp hu).trans (erase_subset ..))),mem_insert_self a u⟩


/-- x.comb.count.weighted-sum.solution. Count incidences in both orders and divide by the total. -/
theorem weighted (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range (n+1), k * n.choose k) = n*2^(n-1) ∧
    (∑ t ∈ (range n).powerset, (#t : ℚ)) / #((range n).powerset) = (n : ℚ)/2 := by
  let s := range n
  have pairs : (∑ t ∈ s.powerset, #t) = n*2^(n-1) := by
    calc
      _ = ∑ t ∈ s.powerset, ∑ a ∈ s, if a ∈ t then 1 else 0 := by
        apply sum_congr rfl
        intro t ht
        rw [sum_boole, show s.filter (· ∈ t) = t by
          ext a; simp; exact fun h => (mem_powerset.mp ht) h]
        simp
      _ = _ := by
        rw [sum_comm]
        simp only [sum_boole, Nat.cast_id]
        rw [sum_congr rfl (fun a ha => marked s a ha)]
        simp [s]
  constructor
  · rw [← pairs, sum_powerset, show #s = n by simp [s]]
    apply sum_congr rfl
    intro k _
    simpa [s,mul_comm] using (sum_powersetCard k s id).symm
  · have h : (∑ t ∈ s.powerset, (#t : ℚ)) = n*(2:ℚ)^(n-1) := by exact_mod_cast pairs
    change (∑ t ∈ s.powerset, (#t : ℚ)) / #(s.powerset) = _
    rw [h,card_powerset,show #s = n by simp [s], Nat.cast_pow, Nat.cast_ofNat]
    have p : (2:ℚ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
    rw [p]
    field_simp

end Arche.Lessons.Counting.Dividers
