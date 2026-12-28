import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Picture
open Equiv Equiv.Perm
abbrev Row := Fin 5 → Fin 5
def inv (f : Row) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ f p.2 < f p.1).card

def exampleRow : Perm (Fin 5) := swap 0 1 * swap 0 3 * swap 0 4 * swap 0 2

theorem row :
    (∀ i, exampleRow i = ![2,0,4,1,3] i) ∧ inv exampleRow = 4 ∧ sign exampleRow = 1 := by
  refine ⟨by decide,by decide,?_⟩
  simp [exampleRow]

/-- Normalized x coordinates of each strand at successive cubic endpoints. -/
def start : Row := ![0,1,2,3,4]
def finish : Row := ![1,2,0,4,3]
def left : List Row := [start,![0,2,1,3,4],![1,2,0,3,4],finish]
def right : List Row := [start,![0,1,2,4,3],![0,2,1,4,3],![0,3,1,4,2],
  ![0,2,1,4,3],finish,![2,1,0,4,3],finish]

def crosses (a b : Row) (i j : Fin 5) := (a i < a j ∧ b j < b i) ∨ (a j < a i ∧ b i < b j)
instance (a b : Row) (i j : Fin 5) : Decidable (crosses a b i j) := by unfold crosses; infer_instance

def count (a b : Row) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ crosses a b p.1 p.2).card
def total (l : List Row) := ((l.zip l.tail).map fun t => count t.1 t.2).sum

lemma discrete :
    left.head? = some start ∧ right.head? = some start ∧
    left.getLast? = some finish ∧ right.getLast? = some finish ∧
    Function.Bijective finish ∧ inv finish = 3 ∧ total left = 3 ∧ total right = 7 := by
  refine ⟨rfl,rfl,rfl,rfl,Finite.injective_iff_bijective.mp ?_,by decide,by decide,by decide⟩
  unfold Function.Injective
  decide

def valid (l : List Row) : Prop :=
  ∀ z ∈ l.zip l.tail, count z.1 z.2 = 1 ∧ ∀ i j : Fin 5, i < j →
    (z.1 i < z.1 j ∧ z.2 i < z.2 j) ∨ (z.1 j < z.1 i ∧ z.2 j < z.2 i) ∨
    (z.1 i = z.2 j ∧ z.1 j = z.2 i ∧ z.1 i ≠ z.1 j)

def coord (a b : Row) (i : Fin 5) (t : ℝ) :=
  ((1-t)^3+3*(1-t)^2*t)*(a i).val+(3*(1-t)*t^2+t^3)*(b i).val

lemma ordered {a b : Row} {i j : Fin 5} (h : a i < a j) (k : b i < b j)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : coord a b i t < coord a b j t := by
  have ha : ((a i).val : ℝ) < (a j).val := by exact_mod_cast h
  have hb : ((b i).val : ℝ) < (b j).val := by exact_mod_cast k
  obtain ⟨hl,hu⟩ := ht
  rcases hu.eq_or_lt with rfl|hu
  · simpa [coord] using hb
  have hh : 0 < 1-t := by linarith
  unfold coord
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb.le (by positivity))

lemma geometry (l : List Row) (hl : valid l) :
    ∀ z ∈ l.zip l.tail, count z.1 z.2 = 1 ∧ ∀ i j : Fin 5, i < j →
    ∀ t ∈ Set.Icc (0:ℝ) 1, (coord z.1 z.2 i t = coord z.1 z.2 j t ↔
      crosses z.1 z.2 i j ∧ t = 1/2) := by
  rintro ⟨a,b⟩ hz
  obtain ⟨c,h⟩ := hl _ hz
  refine ⟨c,fun i j hij t ht => ?_⟩
  rcases h i j hij with ⟨u,v⟩|⟨u,v⟩|⟨u,v,ne⟩ <;> dsimp only at *
  · simp [crosses,u,v,not_lt.mpr u.le,not_lt.mpr v.le,(ordered u v t ht).ne]
  · simp [crosses,u,v,not_lt.mpr u.le,not_lt.mpr v.le,(ordered u v t ht).ne']
  have cross : crosses a b i j := by
    unfold crosses
    rw [← u,← v]
    rcases lt_or_gt_of_ne ne with e|e <;> simp [e]
  have nz : ((a i).val : ℝ) - (a j).val ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show (a i).val ≠ (a j).val from fun e => ne (Fin.ext e)))
  have pos : 0 < 1+2*t*(1-t) := by
    have := ht.1
    have hu := sub_nonneg.mpr ht.2
    positivity
  rw [and_iff_right cross,← sub_eq_zero]
  unfold coord
  rw [← u,← v]
  ring_nf
  constructor
  · intro eq
    have zero : (((a i).val : ℝ) - (a j).val) * (1+2*t*(1-t)) * (1-2*t) = 0 := by
      linear_combination eq
    linarith [(mul_eq_zero.mp zero).resolve_left (mul_ne_zero nz pos.ne')]
  · intro eq
    rw [eq]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem picture : (type_of% discrete) ∧ (∀ l ∈ [left,right], valid l) ∧ (type_of% geometry) := by
  refine ⟨discrete,?_,geometry⟩
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl <;>
    simp only [valid,left,right,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,
      List.forall_mem_cons] <;> repeat' apply And.intro
  all_goals first | exact fun _ h => False.elim (List.not_mem_nil h) | decide

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Picture
