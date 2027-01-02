import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsHard1.Shred

abbrev Triple := Char × Char × Char
def pieces : List Triple :=
  [('I','P','P'), ('I','S','S'), ('I','S','S'), ('M','I','S'), ('P','P','I'),
   ('S','I','P'), ('S','I','S'), ('S','S','I'), ('S','S','I')]

def groups : List Char → List Triple
  | a :: b :: c :: t => (a,b,c) :: groups (b :: c :: t)
  | _ => []

def extend : ℕ → Char → Char → List Triple → List (List Char)
  | 0, a, b, _ => [[a,b]]
  | n+1, a, b, l => l.flatMap fun p =>
      if p.1 = a ∧ p.2.1 = b then
        (extend n b p.2.2 (l.erase p)).map (a :: ·)
      else []

lemma complete (n : ℕ) (a b : Char) (t : List Char) (l : List Triple)
    (ht : t.length = n) (h : (groups (a :: b :: t)).Perm l) :
    a :: b :: t ∈ extend n a b l := by
  induction n generalizing a b t l with
  | zero => simp at ht; simp [ht, extend]
  | succ n ih =>
    cases t with
    | nil => simp at ht
    | cons c t =>
      rw [groups] at h
      rw [extend]
      refine List.mem_flatMap.mpr ⟨(a,b,c), h.mem_iff.mp (by simp), ?_⟩
      simp only [and_self, ite_true]
      apply List.mem_map_of_mem
      apply ih _ _ _ _ (by simpa using ht)
      simpa only [List.erase_cons_head] using h.erase (a,b,c)

def candidates := pieces.flatMap fun p =>
  (extend 8 p.2.1 p.2.2 (pieces.erase p)).map (p.1 :: ·)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem check : candidates.all (· == "MISSISSIPPI".toList) = true := by decide +kernel

lemma length_groups (w : List Char) : (groups w).length = w.length - 2 := by
  match w with
  | [] | [_] | [_,_] => simp [groups]
  | a :: b :: c :: t =>
    rw [groups, List.length_cons, length_groups (b :: c :: t)]
    simp

theorem certificate (w : List Char) :
    (groups w).Perm pieces ↔ w = "MISSISSIPPI".toList := by
  constructor
  · intro h
    have len := h.length_eq
    rw [length_groups, show pieces.length = 9 by rfl] at len
    match w with
    | [] | [_] | [_,_] => simp at len
    | a :: b :: c :: t =>
      rw [groups] at h
      have mem : a :: b :: c :: t ∈ candidates := by
        refine List.mem_flatMap.mpr ⟨(a,b,c), h.mem_iff.mp (by simp), ?_⟩
        apply List.mem_map_of_mem
        apply complete _ _ _ _ _ (by simp only [List.length_cons] at len; omega)
        simpa only [List.erase_cons_head] using h.erase (a,b,c)
      exact beq_iff_eq.mp (List.all_eq_true.mp check _ mem)
  · rintro rfl
    decide +kernel

end Arche.Lessons.Astra.ClaimsHard1.Shred
