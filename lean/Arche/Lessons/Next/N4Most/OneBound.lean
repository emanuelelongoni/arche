import Arche.Lessons.Next.N4Most.Baire

/-!
If each point has a bound for a set of continuous functions, some ball has one
(`top.most.one-bound.proof`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.OneBound

open Set

variable {X : Type*} [MetricSpace X]

/-- The points at which `m` is a bound for all functions in `T`. -/
def bounded (T : Set (X → ℝ)) (m : ℕ) : Set X := {x | ∀ f ∈ T, |f x| ≤ m}

/-- Step 1: the set is an intersection of closed sets, one for each `f`. -/
lemma isClosed_bounded {T : Set (X → ℝ)} (hT : ∀ f ∈ T, Continuous f) (m : ℕ) :
    IsClosed (bounded T m) := by
  have single : ∀ f ∈ T, IsClosed {x | |f x| ≤ m} := fun f hf =>
    isClosed_le (hT f hf).abs continuous_const
  have : bounded T m = ⋂ f ∈ T, {x | |f x| ≤ m} := by
    ext x; simp [bounded]
  rw [this]
  exact isClosed_biInter single

/-- `top.most.one-bound.proof`. Let `T` be a set of continuous real functions on a complete metric
space, bounded at each point. Then each nonempty open set `V` contains a nonempty open set `U` on
which one number bounds all functions in `T`. -/
theorem one_bound [CompleteSpace X] (T : Set (X → ℝ)) (hT : ∀ f ∈ T, Continuous f)
    (hb : ∀ x, ∃ c : ℝ, ∀ f ∈ T, |f x| ≤ c) (V : Set X) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ ∃ c : ℝ, ∀ f ∈ T, ∀ x ∈ U, |f x| ≤ c := by
  -- Step 2: the sets for `m = 1, 2, …` cover `V`
  have cover : V ⊆ ⋃ m : ℕ, bounded T (m + 1) := by
    intro x _
    obtain ⟨c, hc⟩ := hb x
    obtain ⟨m, hm⟩ := exists_nat_ge c
    refine mem_iUnion.2 ⟨m, fun f hf => (hc f hf).trans (hm.trans ?_)⟩
    push_cast
    linarith
  obtain ⟨m, U, hU, hUne, hUV, hUm⟩ := (Baire.baire hV hne).2.1
    (fun m => bounded T (m + 1)) (fun m => isClosed_bounded hT _) cover
  exact ⟨U, hU, hUne, hUV, ((m + 1 : ℕ) : ℝ), fun f hf x hx => hUm hx f hf⟩

end Arche.Lessons.Next.N4Most.OneBound
