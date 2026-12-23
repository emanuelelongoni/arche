import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.Airplane
open Finset Arche.Lessons.FiniteChance.Space

variable {V : Type} [DecidableEq V] (a b : V)

-- a lost the ticket. The list ends just before b boards.
def win : List V → Finset V → ℝ
  | [], s => if b ∈ s then 1 else 0
  | x :: l, s =>
    if x ≠ a ∧ x ∈ s then win l (s.erase x)
    else (∑ y ∈ s, win l (s.erase y)) / s.card

def free (v : V) (s : Finset V) : ℝ := if v ∈ s then 1 else 0
def value (s : Finset V) := (1 + free b s - free a s) / 2

lemma last (s : Finset V) (size : s.card = 1) (sub : s ⊆ {a,b}) (ne : a ≠ b) :
    (s = {a} ∨ s = {b}) ∧ win a b [] s = value a b s := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp size
  have h := sub (mem_singleton_self x)
  simp at h
  rcases h with rfl|rfl <;> norm_num [win,value,free,ne,Ne.symm ne]

lemma fair (s : Finset V) (ha : a ∈ s) (hb : b ∈ s) :
    (∑ y ∈ s, value a b (s.erase y)) / s.card = value a b s := by
  have eq (y : V) : value a b (s.erase y) =
      (1 + (if a = y then 1 else 0) - (if b = y then 1 else 0)) / 2 := by
    by_cases h : a = y <;> by_cases k : b = y <;>
      norm_num [value,free,mem_erase,ha,hb,h,k]
  have nz : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨a,ha⟩).ne'
  simp_rw [eq]
  rw [← sum_div,sum_sub_distrib,sum_add_distrib]
  simp [ha,hb,value,free]
  field_simp

lemma invariant (ne : a ≠ b) (l : List V) (s : Finset V) (hb : b ∉ l)
    (size : s.card = l.length + 1) (sub : s ⊆ insert a (insert b l.toFinset)) :
    win a b l s = value a b s := by
  induction l generalizing s with
  | nil =>
    simp at sub size
    exact (last a b s size sub ne).2
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at hb
    simp only [List.length_cons] at size
    let t := insert a (insert b l.toFinset)
    have next (y : V) (hy : y ∈ s) (hs : s.erase y ⊆ t) :
        win a b l (s.erase y) = value a b (s.erase y) := by
      apply ih _ hb.2 _ hs
      rw [card_erase_of_mem hy,size]
      omega
    rw [win]
    split
    · next h =>
        have hs : s.erase x ⊆ t := by
          intro z hz
          have u := sub (mem_erase.mp hz).2
          simp [t] at u ⊢
          grind
        rw [next x h.2 hs]
        simp [value,free,mem_erase,h.1.symm,hb.1]
    · next h =>
        have hs : s ⊆ t := by
          intro z hz
          have u := sub hz
          simp [t] at u ⊢
          grind
        have eq : s = t := by
          apply eq_of_subset_of_card_le hs
          have c := card_insert_le a (insert b l.toFinset)
          have d := card_insert_le b l.toFinset
          have e := List.toFinset_card_le l
          unfold t
          omega
        have ha : a ∈ s := by rw [eq]; simp [t]
        have hb' : b ∈ s := by rw [eq]; simp [t]
        rw [sum_congr rfl (fun y hy => next y hy ((erase_subset y s).trans hs))]
        exact fair a b s ha hb'

/-- x.prob.finite.airplane.solution, any two distinct ends and any list of middle seats. -/
theorem airplane (ne : a ≠ b) (l : List V) (nd : l.Nodup) (ha : a ∉ l) (hb : b ∉ l) :
    win a b (a :: l) (insert a (insert b l.toFinset)) = 1/2 := by
  have size : (insert a (insert b l.toFinset)).card = (a :: l).length + 1 := by
    rw [card_insert_of_notMem (by simp [ne,ha]),card_insert_of_notMem (by simp [hb]),
      List.toFinset_card_of_nodup nd]
    simp
  rw [invariant a b ne _ _ (by simp [ne.symm,hb]) size (by simp [insert_comm])]
  norm_num [value,free]
end Arche.Lessons.FiniteChance.Airplane
