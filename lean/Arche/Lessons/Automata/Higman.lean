import Mathlib

namespace Arche.Lessons.Automata.Higman

open Set.PartiallyWellOrderedOn
variable {α : Type}

abbrev Bad (f : ℕ → List α) := IsBadSeq List.Sublist Set.univ f

-- At stage n retain an entire bad extension, choosing a shortest next word.
lemma minimalSequence (f : ℕ → List α) (hf : Bad f) :
    ∃ w : ℕ → List α, Bad w ∧
      ∀ n, IsMinBadSeq List.Sublist List.length Set.univ n w := by
  let next (n : ℕ) (s : {s : ℕ → List α // Bad s}) :=
    minBadSeqOfBadSeq List.Sublist List.length Set.univ n s.val s.property
  let stage : ℕ → {s : ℕ → List α // Bad s} :=
    Nat.rec ⟨f,hf⟩ fun n s => ⟨(next n s).val,(next n s).property.2.1⟩
  let w := fun i => (stage (i+1)).val i
  have stable (i n : ℕ) (h : i < n) : w i = (stage n).val i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans ((next n (stage n)).property.1 i h)
  refine ⟨w, ⟨fun _ => trivial, ?_⟩, ?_⟩
  · intro i j hij
    rw [stable i (j+1) (by omega), stable j (j+1) (by omega)]
    exact (stage (j+1)).property.2 i j hij
  · intro n g hg hl
    apply (next n (stage n)).property.2.2 g _ hl
    exact fun i hi => (stable i (n+1) (by omega)).symm.trans (hg i hi)

variable [Finite α]

lemma good (f : ℕ → List α) : ∃ i j, i < j ∧ (f i).Sublist (f j) := by
  by_contra! h
  obtain ⟨w, hw, shortest⟩ := minimalSequence f ⟨fun _ => trivial,h⟩
  have ne (i : ℕ) : w i ≠ [] := by
    intro e
    apply hw.2 i (i+1) (by omega)
    rw [e]
    simp
  let head := fun i => (w i).head (ne i)
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber head
  have inf : (Set.ofPred fun i => head i = a).Infinite := Set.infinite_coe_iff.mp ha
  let g := Nat.nth fun i => head i = a
  have inc : StrictMono g := Nat.nth_strictMono inf
  have cons (i : ℕ) : a :: (w (g i)).tail = w (g i) := by
    have e : head (g i) = a := Nat.nth_mem_of_infinite inf i
    rw [← e]
    exact List.cons_head_tail (ne _)
  let v := fun i => if i < g 0 then w i else (w (g (i - g 0))).tail
  have shorter : (v (g 0)).length < (w (g 0)).length := by
    simp [v, List.length_tail]
    have := List.length_pos_of_ne_nil (ne (g 0))
    omega
  have notbad := shortest (g 0) v (fun i hi => by simp [v,hi]) shorter
  apply notbad
  refine ⟨fun _ => trivial, ?_⟩
  intro i j hij sub
  by_cases hj : j < g 0
  · simp only [v, ite_eq_left hj, ite_eq_left (hij.trans hj)] at sub
    exact hw.2 i j hij sub
  simp only [v, ite_eq_right hj] at sub
  by_cases hi : i < g 0
  · rw [ite_eq_left hi] at sub
    apply hw.2 i (g (j - g 0)) (hi.trans_le (inc.monotone (Nat.zero_le _)))
    rw [← cons]
    exact sub.cons a
  rw [ite_eq_right hi] at sub
  apply hw.2 _ _ (inc (show i - g 0 < j - g 0 by omega))
  rw [← cons, ← cons (j - g 0)]
  exact sub.cons_cons a

def minima (S : Set (List α)) :=
  {v | v ∈ S ∧ ∀ u ∈ S, List.Sublist u v → u = v}

/-- logic.automata.higman.proof -/
theorem higman :
    (∀ f : ℕ → List α, ∃ i j, i < j ∧ (f i).Sublist (f j)) ∧
    ∀ S : Set (List α), (minima S).Finite := by
  refine ⟨good, fun S => ?_⟩
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  obtain ⟨i,j,hij,sub⟩ := good fun n => (e n).val
  exact hij.ne (e.injective (Subtype.ext ((e j).property.2 _ (e i).property.1 sub)))

end Arche.Lessons.Automata.Higman
