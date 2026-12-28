import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.PermutationsBoxesAndNails1.Orders

open Shared Equiv Finset
variable {X : Type*} [LinearOrder X]

/-- Replay the trace with the same plan. The placements agree outside the
closed boxes and the same set of slips remains unseen. The next box is
therefore the same, and the head of the trace gives its content. -/
private theorem replay (P : Pick X) (s r : Perm X) (n : ℕ) (B : Finset X)
    (p b : X) (k : ℕ) (hc : B.card = n)
    (known : ∀ a, a ∉ B → s a = r a) (unseen : B.image s = B.image r)
    (h : trace P s n B p b k = trace P r n B p b k) : s = r := by
  induction n generalizing B p b k with
  | zero =>
    ext a
    exact known a (by simp [card_eq_zero.mp hc])
  | succ n ih =>
    let a := P.next s B p b k
    have ha : a ∈ B := P.fresh _ _ _ _ _ (card_pos.mp (by omega))
    have step : P.next r B p b k = a := (P.known _ _ _ _ _ _ known).symm
    rw [trace, trace] at h
    simp only [step, ← show a = P.next s B p b k from rfl, List.cons.injEq] at h
    have ht : s a = r a := h.1
    have hc' : (B.erase a).card = n := by rw [card_erase_of_mem ha, hc, Nat.add_sub_cancel]
    have known' : ∀ x, x ∉ B.erase a → s x = r x := by
      intro x hx
      by_cases eq : x = a
      · exact eq ▸ ht
      · exact known x fun hB => hx (mem_erase.mpr ⟨eq, hB⟩)
    have unseen' : (B.erase a).image s = (B.erase a).image r := by
      rw [Shared.image_erase, Shared.image_erase, unseen, ht]
    have tail := h.2
    rw [ht, unseen'] at tail
    split at tail <;> exact ih _ _ _ _ hc' known' unseen' tail

/-- Each opening removes its slip from the remaining set, without repetition. -/
private theorem trace_info (P : Pick X) (s : Perm X) (n : ℕ) (B : Finset X)
    (p b : X) (k : ℕ) (hc : B.card = n) :
    (trace P s n B p b k).Nodup ∧ (trace P s n B p b k).toFinset = B.image s := by
  induction n generalizing B p b k with
  | zero => simp [trace, card_eq_zero.mp hc]
  | succ n ih =>
    let a := P.next s B p b k
    have ha : a ∈ B := P.fresh _ _ _ _ _ (card_pos.mp (by omega))
    have hc' : (B.erase a).card = n := by rw [card_erase_of_mem ha, hc, Nat.add_sub_cancel]
    have cons (q t : X) (j : ℕ) :
        (s a :: trace P s n (B.erase a) q t j).Nodup ∧
        (s a :: trace P s n (B.erase a) q t j).toFinset = B.image s := by
      obtain ⟨nd, eq⟩ := ih _ q t j hc'
      rw [Shared.image_erase] at eq
      rw [List.nodup_cons, List.toFinset_cons, eq, insert_erase (mem_image_of_mem s ha)]
      refine ⟨⟨?_, nd⟩, rfl⟩
      rw [← List.mem_toFinset, eq]
      exact notMem_erase _ _
    rw [trace]
    dsimp only
    split <;> exact cons _ _ _

variable [Fintype X]

theorem inject (P : Pick X) (u : X) : Function.Injective (order P u) := by
  intro s r h
  exact replay P s r _ univ _ _ _ card_univ (by simp) (by rw [image_all, image_all]) h

theorem order_perm (P : Pick X) (u : X) (s : Perm X) :
    (order P u s).Perm (univ : Finset X).toList := by
  let p := first univ u
  obtain ⟨nd, eq⟩ := trace_info P s _ univ p p 0 card_univ
  apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
  intro x
  rw [← List.mem_toFinset, eq, image_all, mem_toList]

/-- The injective map hits every order, since both sides have n! elements. -/
theorem every (P : Pick X) (u : X) (l : List X) (h : l.Perm (univ : Finset X).toList) :
    ∃! s, order P u s = l := by
  let L := (univ : Finset X).toList
  have orders : univ.image (order P u) = L.permutations.toFinset := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s, _, rfl⟩ := mem_image.mp ht
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (order_perm P u s))
    · rw [card_image_of_injective _ (inject P u), card_univ, Fintype.card_perm,
        List.toFinset_card_of_nodup (List.nodup_permutations L (nodup_toList _)),
        List.length_permutations]
      simp [L]
  have hl : l ∈ univ.image (order P u) := by
    rw [orders]
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr h)
  obtain ⟨s, _, hs⟩ := mem_image.mp hl
  exact ⟨s, hs, fun t ht => inject P u (ht.trans hs.symm)⟩

theorem onto (P Q : Pick X) (u : X) (s : Perm X) :
    ∃ r, order P u s = order Q u r := by
  obtain ⟨r, hr, _⟩ := every Q u _ (order_perm P u s)
  exact ⟨r, hr.symm⟩

end Arche.Lessons.Astra.PermutationsBoxesAndNails1.Orders
