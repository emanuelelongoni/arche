import Arche.Lessons.Astra.ClassificationListUpTo1.Powers
import Arche.Lessons.Astra.ClassificationListUpTo1.Rows

namespace Arche.Lessons.Astra.ClassificationListUpTo1.Test

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ
open Shared Arche.Lessons.Astra.ZooPlan1.Statistics

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def others : Finset (Fin 28) := {7,12,13,17,21,22,23,26}

noncomputable def solutions (i : Fin 28) (d : ℕ) := Nat.card {x : M i // x^d = 1}

-- The twenty commutative models pass the subgroup test for every d.
lemma passes (i : Fin 28) (hi : i ∉ others) (d : ℕ) (hd : 0 < d) :
    solutions i d ∣ Nat.card (M i) := by
  fin_cases i
  · exact Powers.divides (G := C 1) d hd
  · exact Powers.divides (G := C 2) d hd
  · exact Powers.divides (G := C 3) d hd
  · exact Powers.divides (G := C 4) d hd
  · exact Powers.divides (G := C 2 × C 2) d hd
  · exact Powers.divides (G := C 5) d hd
  · exact Powers.divides (G := C 6) d hd
  · exact (hi (by decide)).elim
  · exact Powers.divides (G := C 7) d hd
  · exact Powers.divides (G := C 8) d hd
  · exact Powers.divides (G := C 4 × C 2) d hd
  · exact Powers.divides (G := Triples) d hd
  · exact (hi (by decide)).elim
  · exact (hi (by decide)).elim
  · exact Powers.divides (G := C 9) d hd
  · exact Powers.divides (G := C 3 × C 3) d hd
  · exact Powers.divides (G := C 10) d hd
  · exact (hi (by decide)).elim
  · exact Powers.divides (G := C 11) d hd
  · exact Powers.divides (G := C 12) d hd
  · exact Powers.divides (G := C 6 × C 2) d hd
  · exact (hi (by decide)).elim
  · exact (hi (by decide)).elim
  · exact (hi (by decide)).elim
  · exact Powers.divides (G := C 13) d hd
  · exact Powers.divides (G := C 14) d hd
  · exact (hi (by decide)).elim
  · exact Powers.divides (G := C 15) d hd

-- Seven witnesses d for the test x ^ d = 1, with d = 3 for A₄ and d = 4 for Dic₃.
lemma fails (i : Fin 28) (hi : i ∈ others) (hq : i ≠ 13) :
    ∃ d : ℕ, 0 < d ∧ ¬ solutions i d ∣ Nat.card (M i) := by
  rw [card]
  simp only [others,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h : solutions 7 2 = 4 := by
      change Nat.card {x : Equiv.Perm (Fin 3) // x^2 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨2,by decide,by rw [h]; decide⟩
  · have h : solutions 12 2 = 6 := by
      change Nat.card {x : DihedralGroup 4 // x^2 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨2,by decide,by rw [h]; decide⟩
  · contradiction
  · have h : solutions 17 2 = 6 := by
      change Nat.card {x : DihedralGroup 5 // x^2 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨2,by decide,by rw [h]; decide⟩
  · have h : solutions 21 3 = 9 := by
      change Nat.card {x : A4 // x^3 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨3,by decide,by rw [h]; decide⟩
  · have h : solutions 22 2 = 8 := by
      change Nat.card {x : DihedralGroup 6 // x^2 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨2,by decide,by rw [h]; decide⟩
  · have h : solutions 23 4 = 8 := by
      change Nat.card {x : QuaternionGroup 3 // x^4 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨4,by decide,by rw [h]; decide⟩
  · have h : solutions 26 2 = 8 := by
      change Nat.card {x : DihedralGroup 7 // x^2 = 1} = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact ⟨2,by decide,by rw [h]; decide⟩

-- Q₈ has the same number of square roots of 1 as C₈, but twice as many fourth roots.
lemma exception (i : Fin 28) (hi : i ∉ others) (h : size i = 8) :
    ∃ d, solutions i d ≠ solutions 13 d := by
  have small : ∀ j, j ∉ others → size j = 8 → j = 9 ∨ j = 10 ∨ j = 11 := by decide
  have q2 : solutions 13 2 = 2 := by
    change Nat.card {x : QuaternionGroup 2 // x^2 = 1} = _
    rw [Nat.card_eq_fintype_card]; decide +kernel
  rcases small i hi h with rfl|rfl|rfl
  · have q4 : solutions 13 4 = 8 := by
      change Nat.card {x : QuaternionGroup 2 // x^4 = 1} = _
      rw [Nat.card_eq_fintype_card]; decide +kernel
    refine ⟨4,?_⟩
    rw [q4]
    change Nat.card {x : C 8 // x^4 = 1} ≠ 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · refine ⟨2,?_⟩
    rw [q2]
    change Nat.card {x : C 4 × C 2 // x^2 = 1} ≠ 2
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · refine ⟨2,?_⟩
    rw [q2]
    change Nat.card {x : Triples // x^2 = 1} ≠ 2
    rw [Nat.card_eq_fintype_card]; decide +kernel

lemma mixed (i j : Fin 28) (hi : i ∉ others) (hj : j ∈ others)
    (n : Nat.card (M i) = Nat.card (M j)) (eq : ∀ k, count (M i) k = count (M j) k) : False := by
  have same (d : ℕ) : solutions i d = solutions j d := Powers.same eq d
  by_cases q : j = 13
  · subst j
    rw [card,card] at n
    obtain ⟨d,h⟩ := exception i hi n
    exact h (same d)
  obtain ⟨d,hd,bad⟩ := fails j hj q
  rw [← same,← n] at bad
  exact bad (passes i hi d hd)

theorem certificate (i j : Fin 28) (ne : i ≠ j) (n : Nat.card (M i) = Nat.card (M j)) :
    ∃ k, count (M i) k ≠ count (M j) k := by
  by_contra! h
  have cards := n
  rw [card,card] at cards
  by_cases hi : i ∈ others <;> by_cases hj : j ∈ others
  · -- Within the non-abelian rows, count the involutions.
    have unique : ∀ a b, a ∈ others → b ∈ others → size a = size b →
        Rows.two a = Rows.two b → a = b := by decide +kernel
    have e := compareRows h
    rw [Rows.data,Rows.data] at e
    exact ne (unique i j hi hj cards (congrArg Prod.snd e))
  · exact mixed j i hj hi n.symm (fun k => (h k).symm)
  · exact mixed i j hi hj n h
  · -- Within the abelian rows, compare largest orders.
    have unique : ∀ a b, a ∉ others → b ∉ others → size a = size b →
        Rows.peak a = Rows.peak b → a = b := by decide +kernel
    have e := compareRows h
    rw [Rows.data,Rows.data] at e
    exact ne (unique i j hi hj cards (congrArg Prod.fst e))

end Arche.Lessons.Astra.ClassificationListUpTo1.Test
