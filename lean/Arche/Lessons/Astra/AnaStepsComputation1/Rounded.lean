import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation1.Rounded
open Function
variable {G : Type*} [AddGroup G] (a b : G → G)
def step (x : G × G) := (x.1 + a (x.2 + b x.1), x.2 + b x.1)
def undo (x : G × G) := (x.1 - a x.2, x.2 - b (x.1 - a x.2))

theorem certificate :
    LeftInverse (undo a b) (step a b) ∧ RightInverse (undo a b) (step a b) ∧
    Bijective (step a b) ∧ ∀ x : G × G,
    (Set.range fun n : ℕ => (step a b)^[n] x).Finite →
    ∃ p : ℕ, 0 < p ∧ (step a b)^[p] x = x ∧
      ∀ n : ℕ, (step a b)^[n+p] x = (step a b)^[n] x := by
  have l : LeftInverse (undo a b) (step a b) := by intro x; simp [step,undo]
  have r : RightInverse (undo a b) (step a b) := by intro x; simp [step,undo]
  refine ⟨l,r,⟨l.injective,r.surjective⟩,?_⟩
  intro x fin
  let f := step a b
  let _ := fin.fintype
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (Set.rangeFactorization fun n : ℕ => f^[n] x)
  have he : f^[i] x = f^[j] x := congrArg Subtype.val e
  have pair : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
    rcases h.lt_or_gt with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨u,v,lt,eq⟩ := pair
  have ret : f^[v-u] x = x := by
    apply l.injective.iterate u
    rw [← iterate_add_apply, Nat.add_sub_of_le lt.le, eq]
  exact ⟨v-u,by omega,ret,fun n => by rw [iterate_add_apply,show (step a b)^[v-u] x = x from ret]⟩
end Arche.Lessons.Astra.AnaStepsComputation1.Rounded
