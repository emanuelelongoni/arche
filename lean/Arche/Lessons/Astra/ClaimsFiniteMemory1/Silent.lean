import Arche.Lessons.Automata.FalsePumping

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Silent

open List Arche.Lessons.Automata.FalsePumping

-- The witness in the library calls the three consecutive blocks a,b,c.
-- In the order of the inquiry these same letters are called c,a,b.
abbrev c := Letter.a
abbrev a := Letter.b
abbrev b := Letter.c

def silent : Language Letter :=
  {w | ∃ i j k : ℕ, w = replicate i c ++ replicate j a ++ replicate k b ∧ (i = 1 → j = k)}

def starts (w : List Letter) : Prop :=
  ∃ y z : List Letter, w = y ++ z ∧ y ≠ [] ∧ y.length ≤ 2 ∧
    ∀ n : ℕ, (replicate n y).flatten ++ z ∈ silent

private lemma first (d : ℕ) (s : Letter) (z : List Letter)
    (lo : 0 < d) (hi : d ≤ 2) (h : ∀ n : ℕ, replicate (n*d) s ++ z ∈ silent) :
    starts (replicate d s ++ z) := by
  refine ⟨replicate d s,z,rfl,?_,by simpa,fun n => ?_⟩
  · intro e
    simpa [lo.ne'] using congrArg List.length e
  · rw [copies]
    exact h n

private lemma front (d i j k : ℕ) (lo : 0 < d) (hi : d ≤ 2)
    (h : ∀ n : ℕ, n*d+i = 1 → j = k) : starts (block (d+i) j k) := by
  unfold block
  rw [replicate_add, append_assoc, append_assoc]
  apply first d c _ lo hi
  intro n
  exact ⟨n*d+i,j,k,by simp [replicate_add,-replicate_append_replicate],h n⟩

/-- The pumped part is a prefix of one or two letters, even for one-letter
inputs. The distinguishing continuations after c aⁿ preclude a finite DFA. -/
theorem certificate :
    (∀ w ∈ silent, w ≠ [] → starts w) ∧ ¬ silent.IsRegular := by
  refine ⟨?_,cert.2⟩
  intro w hw ne
  obtain ⟨i,j,k,rfl,h⟩ := hw
  match i with
  | 1 => exact front 1 0 j k (by decide) (by decide) fun _ _ => h rfl
  | 2 => exact front 2 0 j k (by decide) (by decide) fun _ _ => by omega
  | i+3 =>
    rw [show i+3 = 1+(i+2) by omega]
    exact front 1 (i+2) j k (by decide) (by decide) fun _ _ => by omega
  | 0 =>
    cases j with
    | succ j =>
      apply first 1 a (replicate j a ++ replicate k b) (by decide) (by decide)
      exact fun n => ⟨0,n*1+j,k,by simp [replicate_add,-replicate_append_replicate],by simp⟩
    | zero =>
      cases k with
      | zero => exact (ne rfl).elim
      | succ k =>
        apply first 1 b (replicate k b) (by decide) (by decide)
        exact fun n => ⟨0,0,n*1+k,by simp [replicate_add,-replicate_append_replicate],by simp⟩

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Silent
