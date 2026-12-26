import Arche.Lessons.Quivers.Graphs

namespace Arche.Lessons.Astra.LevelsAboveTreatises.CountsPoints

open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Finset
noncomputable section

abbrev Pair (n : ℕ) := {s : Finset (Fin n) // s.card = 2}
abbrev Point (n : ℕ) (b : Bool) :=
  {y : Fin n → ℤ // (∑ i, y i ^ 2) = 2 ∧ (b = true → (∑ i, y i) = 0)}

def sign (x : Bool) : ℤ := if x then 1 else -1
abbrev Signs (b : Bool) := {p : Bool × Bool // b = true → sign p.1 + sign p.2 = 0}

variable {n : ℕ} {b : Bool}

lemma choosePair (s : Pair n) : ∃ i j, i ≠ j ∧ s.val = {i,j} :=
  card_eq_two.mp s.property

def fst (s : Pair n) := (choosePair s).choose
def snd (s : Pair n) := (choosePair s).choose_spec.choose

lemma spec (s : Pair n) : fst s ≠ snd s ∧ s.val = {fst s,snd s} :=
  (choosePair s).choose_spec.choose_spec

def put (s : Pair n) (p : Signs b) (i : Fin n) : ℤ :=
  if i = fst s then sign p.val.1 else if i = snd s then sign p.val.2 else 0

lemma first (s : Pair n) (p : Signs b) : put s p (fst s) = sign p.val.1 := by simp [put]
lemma second (s : Pair n) (p : Signs b) : put s p (snd s) = sign p.val.2 := by
  simp [put, (spec s).1.symm]

lemma sumPair (s : Pair n) (f : Fin n → ℤ) (h : ∀ i, i ∉ s.val → f i = 0) :
    ∑ i, f i = f (fst s) + f (snd s) := by
  rw [← sum_subset (subset_univ s.val) (fun i _ => h i), (spec s).2,
    sum_pair (spec s).1]

lemma support (s : Pair n) (p : Signs b) (i : Fin n) : put s p i ≠ 0 ↔ i ∈ s.val := by
  rw [(spec s).2]
  simp [put, sign]
  split_ifs <;> simp_all

lemma square (x : Bool) : sign x ^ 2 = 1 := by cases x <;> decide

def make (z : Pair n × Signs b) : Point n b := by
  obtain ⟨s,p⟩ := z
  have zero (i) (hi : i ∉ s.val) : put s p i = 0 := not_ne_iff.mp (mt (support s p i).mp hi)
  refine ⟨put s p, ?_, ?_⟩
  · rw [sumPair s _ (fun i hi => by simp [zero i hi]), first, second, square, square]
    norm_num
  · rw [sumPair s _ zero, first, second]
    exact p.property

theorem twoSquares (y : Fin n → ℤ) (h : ∑ i, y i ^ 2 = 2) :
    (univ.filter fun i => y i ≠ 0).card = 2 ∧
    ∀ i, y i ≠ 0 → ∃ t, sign t = y i := by
  have small (i : Fin n) : y i = -1 ∨ y i = 0 ∨ y i = 1 := by
    have le : y i ^ 2 ≤ 2 := h ▸ single_le_sum (f := fun i => y i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ i)
    by_contra hn
    rcases show y i ≤ -2 ∨ 2 ≤ y i by omega with hi|hi <;> nlinarith
  constructor
  · have eq (i) : y i ^ 2 = if y i ≠ 0 then 1 else 0 := by
      rcases small i with hi|hi|hi <;> norm_num [hi]
    simp_rw [eq] at h
    rw [← sum_filter] at h
    simpa using h
  · intro i hi
    rcases small i with e|e|e
    · exact ⟨false,e.symm⟩
    · contradiction
    · exact ⟨true,e.symm⟩

end
end Arche.Lessons.Astra.LevelsAboveTreatises.CountsPoints
