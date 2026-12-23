import Mathlib

namespace Arche.Lessons.Complexity.Savitch

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (E : V → V → Bool)

def step (S : Finset V) := univ.filter fun v => ∃ u ∈ S, u = v ∨ E u v

def reach (a : V) : ℕ → Finset V
| 0 => {a}
| i+1 => step E (reach a i)

lemma next (a v : V) (i : ℕ) :
    v ∈ reach E a (i+1) ↔ ∃ u ∈ reach E a i, u = v ∨ E u v := by
  simp [reach, step]

lemma grows (a : V) (i : ℕ) : reach E a i ⊆ reach E a (i+1) :=
  fun v h => (next E a v i).mpr ⟨v,h,.inl rfl⟩

lemma stable (a : V) (i : ℕ) :
    i < (reach E a i).card ∨ reach E a (i+1) = reach E a i := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    rcases ih with h | h
    · by_cases eq : reach E a (i+1) = reach E a i
      · exact Or.inr (congrArg (step E) eq)
      · have lt := card_lt_card (show reach E a i ⊂ reach E a (i+1) from
          ⟨grows E a i, fun rev => eq (Subset.antisymm rev (grows E a i))⟩)
        left
        omega
    · exact Or.inr (congrArg (step E) h)

lemma cutoff (a z : V) (N : ℕ) (bound : Fintype.card V ≤ N) :
    (∃ i, z ∈ reach E a i) ↔ z ∈ reach E a N := by
  have fix := (stable E a N).resolve_left (not_lt.mpr ((card_le_univ _).trans bound))
  have sub : ∀ i, reach E a i ⊆ reach E a N := by
    intro i
    induction i with
    | zero => exact monotone_nat_of_le_succ (grows E a) (Nat.zero_le N)
    | succ i ih =>
      intro v hv
      obtain ⟨u,hu,e⟩ := (next E a v i).mp hv
      exact fix ▸ (next E a v N).mpr ⟨u,ih hu,e⟩
  exact ⟨fun ⟨i,h⟩ => sub i h, fun h => ⟨N,h⟩⟩

lemma splitPath (a z : V) (i j : ℕ) :
    z ∈ reach E a (i+j) ↔ ∃ w ∈ reach E a i, z ∈ reach E w j := by
  induction j generalizing z with
  | zero => simp [reach]
  | succ j ih =>
    rw [← Nat.add_assoc, next]
    constructor
    · rintro ⟨u,h,e⟩
      obtain ⟨w,hw,p⟩ := (ih u).mp h
      exact ⟨w,hw,(next E w z j).mpr ⟨u,p,e⟩⟩
    · rintro ⟨w,hw,p⟩
      obtain ⟨u,h,e⟩ := (next E w z j).mp p
      exact ⟨u,(ih u).mpr ⟨w,hw,h⟩,e⟩

def test : ℕ → V → V → Bool
| 0, u, v => decide (u = v) || E u v
| k+1, u, v => decide (∃ w, test k u w = true ∧ test k w v = true)

lemma halves (k : ℕ) (u v : V) : test E k u v ↔ v ∈ reach E u (2^k) := by
  induction k generalizing u v with
  | zero => simp [test, reach, step]
  | succ k ih =>
    rw [pow_succ, mul_two, splitPath]
    simp [test, ih]

-- The second child reuses the first child's storage.
def stack (frame : ℕ) : ℕ → ℕ
| 0 => frame
| k+1 => frame + max (stack frame k) (stack frame k)

/-- logic.complexity.savitch.proof. Finite graph decision and peak frame cost. -/
theorem savitch (a z : V) (s c d : ℕ) (hs : 1 ≤ s)
    (bound : Fintype.card V ≤ 2^(c*s)) :
    (test E (c*s) a z ↔ ∃ i, z ∈ reach E a i) ∧
    stack (d*s) (c*s) ≤ (c+1)*d*s^2 := by
  have count : ∀ k, stack (d*s) k = (k+1)*(d*s) := by
    intro k
    induction k with
    | zero => simp [stack]
    | succ k ih => rw [stack, max_self, ih]; ring
  refine ⟨(halves E _ _ _).trans (cutoff E a z _ bound).symm, ?_⟩
  rw [count]
  calc
    _ ≤ (c*s+s)*(d*s) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Arche.Lessons.Complexity.Savitch
