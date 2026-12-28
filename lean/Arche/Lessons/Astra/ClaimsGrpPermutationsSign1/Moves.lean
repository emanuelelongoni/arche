import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign1.Moves

open Equiv Equiv.Perm

def circle {n : ℕ} (k : ℕ) (p : Perm (Fin n)) : Prop :=
  p.IsCycle ∧ p.supportFinset.card = k

private theorem decompose {n : ℕ} (l : List (Fin n)) (h : l.Nodup) :
    ∃ s : List (Perm (Fin n)), s.length = l.length - 1 ∧
      (∀ p ∈ s, p.IsSwap) ∧ s.prod = l.formPerm := by
  induction l with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons x l ih =>
    cases l with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons y l =>
      obtain ⟨s,hs,hsw,he⟩ := ih h.of_cons
      refine ⟨swap x y :: s, by simp [hs], ?_, by rw [List.prod_cons,he]; rfl⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨x,y,fun e => (List.nodup_cons.mp h).1 (by simp [e]),rfl⟩
      · exact hsw p hp

theorem five_in_a_circle :
    (∀ p : Perm (Fin 7), circle 5 p →
      ∃ s : List (Perm (Fin 7)), s.length = 4 ∧ (∀ a ∈ s, a.IsSwap) ∧ s.prod = p) ∧
    (∀ moves : List (Perm (Fin 7)), (∀ p ∈ moves, circle 5 p) →
      sign moves.prod = 1 ∧ ¬ moves.prod.IsSwap) := by
  constructor
  · rintro p ⟨hc,hs⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < p.supportFinset.card by omega)
    have he := hc.cycleOf_eq (mem_supportFinset_iff.mp hx)
    have d := decompose (p.toList x) (nodup_toList p x)
    rwa [length_toList,formPerm_toList,he,hs] at d
  · intro moves h
    have he : sign moves.prod = 1 := by
      induction moves with
      | nil => simp
      | cons p l ih =>
        obtain ⟨hc,hs⟩ := h p (by simp)
        rw [List.prod_cons,map_mul,hc.sign,hs,ih (fun a ha => h a (by simp [ha]))]
        decide
    exact ⟨he, fun hs => (by decide : (1 : ℤˣ) ≠ -1) (he.symm.trans hs.sign_eq)⟩

private theorem list_circle {n k : ℕ} (l : List (Fin n)) (h : l.Nodup)
    (hk : l.length = k) (h2 : 2 ≤ k) : circle k l.formPerm := by
  refine ⟨List.isCycle_formPerm h (by omega), ?_⟩
  rw [List.supportFinset_formPerm_of_nodup l h, List.toFinset_card_of_nodup h, hk]
  intro x hx
  simp [hx] at hk
  omega

-- Chair i is encoded by i-1. The rightmost move acts first.
theorem four_in_a_circle :
    let p := ([0,3,1,2] : List (Fin 4)).formPerm
    let q := ([0,1,2,3] : List (Fin 4)).formPerm
    (∀ a : Perm (Fin 4), circle 4 a → sign a = -1) ∧
    circle 4 p ∧ circle 4 q ∧ q*q = swap 0 2 * swap 1 3 ∧
    q*q*p = swap 0 1 ∧ (q*q*p).IsSwap := by
  intro p q
  have he : q*q*p = swap 0 1 := by ext i; fin_cases i <;> decide
  refine ⟨?_, list_circle _ (by decide) rfl (by decide),
    list_circle _ (by decide) rfl (by decide), ?_, he, ⟨0,1,by decide,he⟩⟩
  · rintro a ⟨hc,hs⟩
    rw [hc.sign,hs]
    decide
  · ext i; fin_cases i <;> decide

theorem number_of_three_cycles :
    let p := ([0,1,2] : List (Fin 3)).formPerm
    let q := ([0,2,1] : List (Fin 3)).formPerm
    (∀ n, ∀ a : Perm (Fin n), circle 3 a → sign a = 1) ∧
    circle 3 p ∧ circle 3 q ∧ [p].prod = [q,q].prod ∧
    ¬ Even (([p].length : ℤ) - [q,q].length) := by
  intro p q
  refine ⟨?_, list_circle _ (by decide) rfl (by decide),
    list_circle _ (by decide) rfl (by decide), ?_, ?_⟩
  · rintro n a ⟨hc,hs⟩
    rw [hc.sign,hs]
    decide
  · ext i; fin_cases i <;> decide
  · norm_num [Int.even_iff]

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign1.Moves
