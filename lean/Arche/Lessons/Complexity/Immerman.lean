import Mathlib

namespace Arche.Lessons.Complexity.Immerman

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

variable (a : V)

-- S records the yes answers in one scan, for reasoning about a run.
def negative (i r : ℕ) (v : V) :=
  ∃ S : Finset V, S.card = r ∧
    ∀ u ∈ S, u ∈ reach E a i ∧ u ≠ v ∧ E u v ≠ true

lemma scan (i : ℕ) (v : V) :
    negative E a i (reach E a i).card v ↔ v ∉ reach E a (i+1) := by
  constructor
  · rintro ⟨S,h,ok⟩ p
    have eq := eq_of_subset_of_card_le (show S ⊆ reach E a i from
      fun u hu => (ok u hu).1) h.ge
    obtain ⟨u,hu,e⟩ := (next E a v i).mp p
    obtain ⟨_,ne,no⟩ := ok u (eq.symm ▸ hu)
    exact e.elim ne no
  · intro h
    refine ⟨reach E a i,rfl,fun u hu => ⟨hu,?_,?_⟩⟩
    · exact fun e => h ((next E a v i).mpr ⟨u,hu,.inl e⟩)
    · exact fun e => h ((next E a v i).mpr ⟨u,hu,.inr e⟩)

def countRun : ℕ → ℕ → Prop
| 0, r => r = 1
| i+1, r => ∃ old, countRun i old ∧ ∃ S : Finset V, S.card = r ∧
    (∀ v ∈ S, v ∈ reach E a (i+1)) ∧ (∀ v ∉ S, negative E a i old v)

lemma counts (i r : ℕ) : countRun E a i r ↔ r = (reach E a i).card := by
  induction i generalizing r with
  | zero => simp [countRun, reach]
  | succ i ih =>
    rw [countRun]
    constructor
    · rintro ⟨old,h,S,e,y,n⟩
      subst r
      rw [ih] at h
      subst old
      have eq : S = reach E a (i+1) := by
        ext v
        exact ⟨y v, fun p => Classical.byContradiction fun q => (scan E a i v).mp (n v q) p⟩
      rw [eq]
    · intro h
      exact ⟨_,(ih _).mpr rfl,_,h.symm,fun _ p => p,fun v => (scan E a i v).mpr⟩

/-- logic.complexity.immerman.proof. Successful counting runs recognize nonreachability. -/
theorem immerman (z : V) :
    (∃ r, countRun E a (Fintype.card V - 1) r ∧
      negative E a (Fintype.card V - 1) r z) ↔ ¬ ∃ i, z ∈ reach E a i := by
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro a)
  simp only [counts, exists_eq_left, scan, Nat.sub_add_cancel pos,
    cutoff E a z (Fintype.card V) le_rfl]

end Arche.Lessons.Complexity.Immerman
