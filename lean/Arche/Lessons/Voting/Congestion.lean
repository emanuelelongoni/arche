import Mathlib

namespace Arche.Lessons.Voting.Congestion

open Finset
noncomputable section

variable {P R : Type} [Fintype P] [Fintype R] [DecidableEq R]
variable {routes : P → Finset (Finset R)}
abbrev Profile (a : P → Finset (Finset R)) := ∀ i, ↥(a i)

def users (x : Profile routes) (s : R) : ℕ :=
  ∑ i, if s ∈ (x i).val then 1 else 0

-- Index zero represents the first entrant.
variable (c : R → ℕ → ℝ)
def pot (x : Profile routes) : ℝ :=
  ∑ s, ∑ k ∈ range (users x s), c s k

def cost (x : Profile routes) (i : P) : ℝ :=
  ∑ s, if s ∈ (x i).val then c s (users x s - 1) else 0

lemma change (x y : Profile routes) (i : P) (same : ∀ j, j ≠ i → x j = y j) :
    pot c y - pot c x = cost c y i - cost c x i := by
  classical
  unfold pot cost
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  let others := fun z : Profile routes =>
    ∑ j ∈ univ.erase i, if s ∈ (z j).val then 1 else (0 : ℕ)
  have fixed : others x = others y := by
    apply sum_congr rfl
    intro j hj
    rw [same j (mem_erase.mp hj).1]
  have splitCount (z : Profile routes) :
      users z s = others z + (if s ∈ (z i).val then 1 else 0) :=
    (sum_erase_add _ (fun j => if s ∈ (z j).val then 1 else (0 : ℕ)) (mem_univ i)).symm
  rw [splitCount x, splitCount y, fixed]
  by_cases hx : s ∈ (x i).val <;> by_cases hy : s ∈ (y i).val <;>
    simp [hx,hy,sum_range_succ]

-- The improving successor comes first in the well-founded relation.
def improves (y x : Profile routes) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ cost c y i < cost c x i

def stable (x : Profile routes) : Prop := ∀ y, ¬ improves c y x

/-- comb.choices.congestion.proof: exact potential descent, termination of every
improvement sequence, and a reachable stable profile from every start. -/
theorem convergence (a : P → Finset (Finset R)) (h : ∀ i, (a i).Nonempty) :
    WellFounded (improves (routes := a) c) ∧
    (∀ x : Profile a, ∃ z, Relation.ReflTransGen (fun u v => improves c v u) x z ∧ stable c z) ∧
    ∃ z : Profile a, stable c z := by
  classical
  let less := fun y x : Profile a => pot c y < pot c x
  have decrease : ∀ {y x : Profile a}, improves c y x → less y x := by
    rintro y x ⟨i,same,cheap⟩
    exact sub_neg.mp ((change c x y i same).trans_lt (sub_neg.mpr cheap))
  have : IsTrans _ less := ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
  have : Std.Irrefl less := ⟨fun _ => lt_irrefl _⟩
  have wf : WellFounded (improves (routes := a) c) :=
    Subrelation.wf decrease (Finite.wellFounded_of_trans_of_irrefl less)
  have reach : ∀ x : Profile a, ∃ z,
      Relation.ReflTransGen (fun u v => improves c v u) x z ∧ stable c z := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      by_cases endHere : stable c x
      · exact ⟨x,.refl,endHere⟩
      unfold stable at endHere
      push Not at endHere
      obtain ⟨y,hy⟩ := endHere
      obtain ⟨z,path,hz⟩ := ih y hy
      exact ⟨z,.head hy path,hz⟩
  obtain ⟨z,_,hz⟩ := reach (fun i => ⟨_,(h i).choose_spec⟩)
  exact ⟨wf,reach,z,hz⟩

end
end Arche.Lessons.Voting.Congestion
