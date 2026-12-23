import Mathlib
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.TableauxAndPaths.Growth
open Arche.Lessons.TableauxAndPaths.Tableaux YoungDiagram Finset
variable {n : ℕ}

/-- The box count at an interior vertex, by summing the cell identity. -/
lemma boxes {F : Grid} {M : Marks} (h : Valid n M F) :
    ∀ i ≤ n, ∀ j ≤ n, sz (F i j) = ∑ u ∈ range i, ∑ v ∈ range j, M u v := by
  intro i hi
  induction i with
  | zero =>
    intro j hj
    rw [h.2.1 j hj,sum_range_zero]
    rfl
  | succ i ih =>
    intro j hj
    have strip : ∀ k ≤ n, sz (F (i+1) k) = sz (F i k) + ∑ v ∈ range k, M i v := by
      intro k hk
      induction k with
      | zero => rw [h.1 _ hi,h.1 i (by omega),sum_range_zero,add_zero]
      | succ k ik =>
        have := balance (h.2.2 i hi k hk)
        have := ik (by omega)
        rw [sum_range_succ]
        omega
    rw [strip j hj,ih (by omega) j hj,sum_range_succ]

/-- The rule as stated, before proving the incoming edges have size at
most one. In the first two cases the mark is immaterial to the formula. -/
inductive Rule : Y → Y → Y → Y → ℕ → Prop
| different {a b c d : Y} {m : ℕ} (ne : b ≠ c) (hi : d = b ⊔ c) : Rule a b c d m
| equal {a b d : Y} {m r : ℕ} (t : AddRow a b r) (u : AddRow b d (r+1)) : Rule a b b d m
| empty (a : Y) : Rule a a a a 0
| marked {a d : Y} (t : AddRow a d 0) : Rule a a a d 1

lemma ordinary {a b c d : Y} {m : ℕ} (h : Cell a b c d m) : Rule a b c d m := by
  cases h with
  | join ne _ hi => exact .different ne hi
  | bump t u => exact .equal t u
  | idle => exact .empty _
  | mark t => exact .marked t

lemma noLoop {a : Y} {r : ℕ} (h : AddRow a a r) : False := by
  have := (addFacts h).2.1
  omega

lemma forced {a b c d e : Y} {m : ℕ} (h : Rule a b c d m) (g : Rule a b c e m) :
    d = e := by
  cases h <;> cases g <;> grind [noLoop,rowUnique,nextUnique]

def Square (w : Perm n) (F : Grid) :=
  (∀ i ≤ n, F i 0 = ⊥) ∧ (∀ j ≤ n, F 0 j = ⊥) ∧
  ∀ i < n, ∀ j < n, Rule (F i j) (F (i+1) j) (F i (j+1)) (F (i+1) (j+1)) (marks w i j)

lemma determined {w : Perm n} {F G : Grid} (h : Square w F) (g : Square w G) :
    ∀ i ≤ n, ∀ j ≤ n, F i j = G i j := by
  apply gridInd (fun i j => F i j = G i j)
  · intro i hi; rw [h.1 i hi,g.1 i hi]
  · intro j hj; rw [h.2.1 j hj,g.2.1 j hj]
  intro i hi j hj a b c
  have t := h.2.2 i hi j hj
  rw [a,b,c] at t
  exact forced t (g.2.2 i hi j hj)

/-- comb.tableaux.growth.proof. Uniqueness is on the closed square only.
The two boundary chains are ordered right, top. -/
theorem growth (n : ℕ) :
    (∀ w : Perm n, ∃ F, Square w F ∧ Boundary F (pair w) ∧
      (∀ i ≤ n, ∀ j ≤ n, sz (F i j) = ∑ u ∈ range i, ∑ v ∈ range j, marks w u v) ∧
      ∀ G, Square w G → ∀ i ≤ n, ∀ j ≤ n, F i j = G i j) ∧
    Function.Bijective (pair (n := n)) := by
  have forwardSquare : ∀ w : Perm n, records w (pair w) := diagram
  have backwardSquare : Function.Surjective (pair (n := n)) := onto
  have inverseCells : Function.Injective (pair (n := n)) := oneToOne
  refine ⟨?_,inverseCells,backwardSquare⟩
  intro w
  obtain ⟨F,h,b⟩ := forwardSquare w
  have s : Square w F := ⟨h.1,h.2.1,fun i hi j hj => ordinary (h.2.2 i hi j hj)⟩
  exact ⟨F,s,b,boxes h,fun _ g => determined s g⟩

end Arche.Lessons.TableauxAndPaths.Growth
