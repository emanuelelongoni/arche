import Mathlib

namespace Arche.Lessons.MarkovChains.FalseUnique

open Matrix
variable {S : Type} [Fintype S] [DecidableEq S]

def Dist (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- prob.chains.false-unique.witness -/
theorem identityWitness [Nontrivial S] :
    (∀ i j : S, 0 ≤ (1 : Matrix S S ℝ) i j) ∧
    (∀ i : S, ∑ j, (1 : Matrix S S ℝ) i j = 1) ∧
    (∀ p : S → ℝ, Dist p → p ᵥ* (1 : Matrix S S ℝ) = p) ∧
    {p : S → ℝ | Dist p ∧ p ᵥ* (1 : Matrix S S ℝ) = p}.Infinite := by
  refine ⟨fun i j => by simp [Matrix.one_apply]; split <;> norm_num,
    fun i => by simp [Matrix.one_apply], fun p _ => vecMul_one p, ?_⟩
  obtain ⟨a,b,h⟩ := exists_pair_ne S
  let mix := fun t : ℝ => fun i : S =>
    (if i = a then t else 0) + (if i = b then 1-t else 0)
  have read (t) : mix t a = t := by simp [mix,h]
  have inj : Function.Injective mix := fun x y e => by
    simpa only [read] using congrFun e a
  apply ((Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).image inj.injOn).mono
  rintro _ ⟨t,⟨ht,hu⟩,rfl⟩
  refine ⟨⟨fun i => ?_, ?_⟩, vecMul_one _⟩
  · unfold mix
    split_ifs <;> linarith
  · simp [mix, Finset.sum_add_distrib]

end Arche.Lessons.MarkovChains.FalseUnique
