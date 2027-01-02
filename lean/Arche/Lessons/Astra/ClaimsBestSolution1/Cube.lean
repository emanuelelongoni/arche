import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Cube
set_option autoImplicit false

open Finset

abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n

/-- Each shared face joins consecutive coordinates along one of the three axes.
Orient towards the higher coordinate, so each pair occurs in only one order. -/
def faces (n : ℕ) : Finset (Cell n × Cell n) :=
  match n with
  | 0 => ∅
  | m+1 => (univ : Finset (Fin 3 × Fin m × Fin (m+1) × Fin (m+1))).image
      fun (axis,i,j,k) =>
        if axis = 0 then ((i.castSucc,j,k),(i.succ,j,k))
        else if axis = 1 then ((j,i.castSucc,k),(j,i.succ,k))
        else ((j,k,i.castSucc),(j,k,i.succ))

variable {n : ℕ}

def internal (S : Finset (Cell n)) :=
  (faces n).filter fun e => e.1 ∈ S ∧ e.2 ∈ S

def contacts (x : Cell n) (S : Finset (Cell n)) :=
  (faces n).filter fun e => (e.1 = x ∧ e.2 ∈ S) ∨ (e.2 = x ∧ e.1 ∈ S)

/-- A finite sequence of legal ignitions from the initially lit set. -/
inductive Burns (A : Finset (Cell n)) : Finset (Cell n) → Prop
  | start : Burns A A
  | ignite {S : Finset (Cell n)} {x : Cell n} : Burns A S → x ∉ S →
      3 ≤ (contacts x S).card → Burns A (insert x S)

private theorem bound {A S : Finset (Cell n)} (h : Burns A S) :
    3 * S.card ≤ 3 * A.card + (internal S).card := by
  induction h with
  | start => omega
  | @ignite S x _ hx h3 ih =>
    have dis : Disjoint (internal S) (contacts x S) := by
      rw [disjoint_left]
      intro e he hf
      obtain ⟨_,ha,hb⟩ := mem_filter.mp he
      rcases (mem_filter.mp hf).2 with h|h
      · exact hx (h.1 ▸ ha)
      · exact hx (h.1 ▸ hb)
    have sub : internal S ∪ contacts x S ⊆ internal (insert x S) := by
      intro e he
      simp only [mem_union, internal, contacts, mem_filter, mem_insert] at he ⊢
      tauto
    have le := card_le_card sub
    rw [card_union_of_disjoint dis] at le
    rw [card_insert_of_notMem hx]
    omega

theorem lower (A : Finset (Cell n)) (h : Burns A univ) : n^2 ≤ A.card := by
  have le : (faces n).card + 3*n^2 ≤ 3*n^3 := by
    cases n with
    | zero => simp [faces]
    | succ m =>
      unfold faces
      refine (Nat.add_le_add_right card_image_le _).trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact le_of_eq (by ring)
  have bd := bound h
  have sub : internal (univ : Finset (Cell n)) ⊆ faces n := filter_subset _ _
  have small := card_le_card sub
  rw [card_univ, show Fintype.card (Cell n) = n^3 by simp [Cell]; ring] at bd
  omega

def seeds : Finset (Cell 3) :=
  univ.filter fun (i,j,k) => (i.val+j.val+k.val) % 3 = 0

def order : List (Cell 3) :=
  [(0,1,1),(1,0,1),(1,1,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),
   (2,1,1),(1,2,1),(1,1,2),(1,2,2),(2,1,2),(2,2,1),(0,2,2),(2,0,2),(2,2,0)]

def check (S : Finset (Cell 3)) : List (Cell 3) → Bool
  | [] => decide (S = univ)
  | x :: xs => decide (x ∉ S ∧ 3 ≤ (contacts x S).card) && check (insert x S) xs

private theorem sound (xs : List (Cell 3)) (S : Finset (Cell 3))
    (h : Burns seeds S) (hc : check S xs = true) : Burns seeds univ := by
  induction xs generalizing S with
  | nil =>
    simp [check] at hc
    exact hc ▸ h
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ih _ (h.ignite hc.1.1 hc.1.2) hc.2

set_option maxHeartbeats 1500000 in
theorem certificate :
    (∀ n (A : Finset (Cell n)), Burns A univ → n^2 ≤ A.card) ∧
    seeds.card = 9 ∧ Burns seeds univ := by
  refine ⟨fun _ => lower, ?_, sound order seeds .start ?_⟩
  · decide +kernel
  · decide +kernel

end Arche.Lessons.Astra.ClaimsBestSolution1.Cube
