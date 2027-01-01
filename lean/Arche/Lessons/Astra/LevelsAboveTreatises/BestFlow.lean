import Arche.Lessons.Matchings.Flow

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestFlow
open Finset Arche.Lessons.Matchings.Flow
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {C : V → V → ℤ}

/-- An undirected pipe is counted by its signed current in either direction.
Both orientations have the same capacity. -/
def Pipe {R : Type*} [CommRing R] [LinearOrder R] (s t : V) (c f : V → V → R) :=
  (∀ i j, f i j = -f j i) ∧ (∀ i j, f i j ≤ c i j) ∧
  ∀ i, i ≠ s → i ≠ t → ∑ j, f i j = 0

def cancel (f : V → V → ℤ) := fun i j => f i j - f j i

/-- The directed theorem starts at zero and augments in integral units,
including reversed steps, until the reachable set gives equality. -/
theorem directed (ne : s ≠ t) (hc : ∀ i j, 0 ≤ C i j) :
    ∃ F S, Feasible s t C F ∧ Cut s t S ∧ net F s = cap C S ∧
      Feasible s t (real C) (real F) ∧
      (∀ g, Feasible s t (real C) g → net g s ≤ ((net F s : ℤ) : ℝ)) ∧
      ∀ T, Cut s t T → cap C S ≤ cap C T :=
  maxFlow ne hc

theorem undirected (ne : s ≠ t) (hc : ∀ i j, 0 ≤ C i j)
    (sym : ∀ i j, C i j = C j i) :
    ∃ F S, Pipe s t C F ∧ Cut s t S ∧ (∑ j, F s j) = cap C S ∧
      Pipe s t (real C) (real F) ∧
      (∀ g, Pipe s t (real C) g → (∑ j, g s j) ≤ ((∑ j, F s j : ℤ) : ℝ)) ∧
      ∀ T, Cut s t T → cap C S ≤ cap C T := by
  obtain ⟨f,S,hf,hs,eq,_,bound,least⟩ := directed ne hc
  have hp : Pipe s t C (cancel f) := by
    refine ⟨fun i j => by simp [cancel], fun i j => ?_,hf.2⟩
    exact (sub_le_self _ (hf.1 j i).1).trans (hf.1 i j).2
  refine ⟨cancel f,S,hp,hs,eq,?_,?_,least⟩
  · refine ⟨?_,?_,?_⟩
    · intro i j
      simp [real,cancel]
    · intro i j
      unfold real
      exact_mod_cast hp.2.1 i j
    · intro i hi hj
      simpa [real] using congrArg (Int.cast : ℤ → ℝ) (hp.2.2 i hi hj)
  · intro g hg
    let d := fun i j => max (g i j) 0
    have split (i j : V) : d i j - d j i = g i j := by
      unfold d
      rw [hg.1 j i]
      rcases le_total (g i j) 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    have hn (i : V) : net d i = ∑ j, g i j := by simp only [net,split]
    rw [← hn]
    apply bound d
    refine ⟨fun i j => ⟨le_max_right _ _,max_le (hg.2.1 i j) ?_⟩,
      fun i hi hj => (hn i).trans (hg.2.2 i hi hj)⟩
    unfold real
    rw [sym i j]
    exact_mod_cast hc j i

end Arche.Lessons.Astra.LevelsAboveTreatises.BestFlow
