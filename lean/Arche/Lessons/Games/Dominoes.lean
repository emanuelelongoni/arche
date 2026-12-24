import Mathlib
namespace Arche.Lessons.Games.Dominoes
open List
abbrev Cell := Fin 8 × Fin 8
def colour (p : Cell) : ℤ := if (p.1.val+p.2.val)%2=0 then 1 else -1
def edge (p q : Cell) : Prop :=
  Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1
instance (p q : Cell) : Decidable (edge p q) := by unfold edge; infer_instance

lemma alternate {p q : Cell} (h : edge p q) : colour p = -colour q := by
  unfold edge Nat.dist at h
  unfold colour
  split_ifs <;> omega

inductive Paired : List Cell → Prop
| nil : Paired []
| pair {x y l} : edge x y → Paired l → Paired (x::y::l)

def path : List Cell :=
 [(0,0),
  (1,0),
  (2,0),
  (3,0),
  (4,0),
  (5,0),
  (6,0),
  (7,0),
  (7,1),
  (7,2),
  (7,3),
  (7,4),
  (7,5),
  (7,6),
  (7,7),
  (6,7),
  (6,6),
  (6,5),
  (6,4),
  (6,3),
  (6,2),
  (6,1),
  (5,1),
  (5,2),
  (5,3),
  (5,4),
  (5,5),
  (5,6),
  (5,7),
  (4,7),
  (4,6),
  (4,5),
  (4,4),
  (4,3),
  (4,2),
  (4,1),
  (3,1),
  (3,2),
  (3,3),
  (3,4),
  (3,5),
  (3,6),
  (3,7),
  (2,7),
  (2,6),
  (2,5),
  (2,4),
  (2,3),
  (2,2),
  (2,1),
  (1,1),
  (1,2),
  (1,3),
  (1,4),
  (1,5),
  (1,6),
  (1,7),
  (0,7),
  (0,6),
  (0,5),
  (0,4),
  (0,3),
  (0,2),
  (0,1)]

lemma visits : path.Nodup ∧ ∀ x : Cell, x ∈ path := by decide
lemma circuit : (path ++ path).IsChain edge := by decide

def tiling (x y : Cell) := ∃ l, path.Perm (x::y::l) ∧ Paired l ∧ l.length = 62

lemma balance {l} (h : Paired l) : (l.map colour).sum = 0 := by
  induction h with
  | nil => rfl
  | pair a _ ih => simp [ih, alternate a]

lemma obstruction {x y} (e : colour x = colour y) : ¬tiling x y := by
  rintro ⟨l,h,t,_⟩
  have b : (path.map colour).sum = 0 := by decide
  rw [(h.map colour).sum_eq] at b
  simp [balance t,e] at b
  unfold colour at b
  split at b <;> omega

lemma joinPairs {u v} (h : Paired u) (k : Paired v) : Paired (u++v) := by
  induction h with
  | nil => exact k
  | pair a _ ih => exact .pair a ih

lemma piece (l : List Cell) (x y : Cell) (e : colour x ≠ colour y)
    (h : (x::(l++[y])).IsChain edge) : Paired l := by
  match l with
  | [] => exact .nil
  | [z] =>
    simp only [cons_append, nil_append, isChain_cons_cons] at h
    exact False.elim (e (by rw [alternate h.1, alternate h.2.1, neg_neg]))
  | z::w::u =>
    simp only [cons_append, isChain_cons_cons] at h
    have eq : colour x = colour w := by rw [alternate h.1, alternate h.2.1, neg_neg]
    exact .pair h.2.1 (piece u w y (eq ▸ e) h.2.2)

lemma cut (x y : Cell) (e : colour x ≠ colour y) : tiling x y := by
  obtain ⟨a,b,eq⟩ := mem_iff_append.mp (visits.2 x)
  have rot : path.Perm (x::(b++a)) := by
    rw [eq]
    exact perm_append_comm
  have chain : ((x::(b++a))++[x]).IsChain edge := by
    have h := circuit
    rw [eq] at h
    have h' : (a ++ (((x::(b++a))++[x]) ++ b)).IsChain edge := by
      simpa only [append_assoc, cons_append, nil_append] using h
    exact h'.right_of_append.left_of_append
  have hy : y ∈ b++a := (mem_cons.mp (rot.mem_iff.mp (visits.2 y))).resolve_left
    (fun h => e (by rw [h]))
  obtain ⟨u,v,f⟩ := mem_iff_append.mp hy
  rw [f] at rot chain
  have first : (x::(u++[y])).IsChain edge := by
    have h : ((x::(u++[y])) ++ (v++[x])).IsChain edge := by
      simpa only [append_assoc, cons_append, nil_append] using chain
    exact h.left_of_append
  have second : (y::(v++[x])).IsChain edge := by
    have h : ((x::u) ++ (y::(v++[x]))).IsChain edge := by
      simpa only [append_assoc, cons_append] using chain
    exact h.right_of_append
  have perm : path.Perm (x::y::(u++v)) := rot.trans (perm_middle.cons _)
  refine ⟨_,perm,joinPairs (piece u x y e first) (piece v y x (Ne.symm e) second),?_⟩
  have len := perm.length_eq
  rw [show path.length = 64 by decide, length_cons, length_cons] at len
  omega

/-- comb.games.dominoes.proof. Both diagonals and all opposite-colour removals. -/
theorem dominoes : ¬tiling (0,0) (7,7) ∧ ¬tiling (0,7) (7,0) ∧
    ∀ x y, colour x ≠ colour y → tiling x y :=
  ⟨obstruction (by decide), obstruction (by decide), cut⟩
end Arche.Lessons.Games.Dominoes
