import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic
import Arche.Lessons.Duality.SequenceSpaces
import Arche.Lessons.Duality.Reflexive

/-! Weak-star convergence in a dual space does not imply weak convergence. The space is `ℓ^1`,
its dual is `ℓ^∞`, and the functions are the tails of the constant sequence `1`. -/

namespace Arche.Lessons.Duality.FalseWeakStar

open Filter Topology Shared
open scoped ENNReal

/-- The refuted claim: pointwise convergence to `0` in the dual of a real Banach space implies
convergence to `0` under every element of the bidual. -/
def Claim : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : ℕ → StrongDual ℝ X), (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) →
      ∀ ψ : StrongDual ℝ (StrongDual ℝ X), Tendsto (fun n => ψ (f n)) atTop (𝓝 0)

/-- The sequence `(0,…,0,1,1,…)` with `n` zeros. -/
noncomputable def tail (n : ℕ) : ell ∞ :=
  ⟨fun k => if k < n then 0 else 1,
    memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

theorem tail_apply (n k : ℕ) : tail n k = if k < n then 0 else 1 := rfl

/-- The tails define functions on `ℓ^1` that converge to `0` at each point, but some element of
the bidual has the value `1` at all of them. -/
theorem example_tails : ∃ (f : ℕ → StrongDual ℝ (ell 1)) (ψ : StrongDual ℝ (StrongDual ℝ (ell 1))),
    (∀ n x, HasSum (fun k => x k * tail n k) (f n x)) ∧
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) ∧ ∀ n, ψ (f n) = 1 := by
  obtain ⟨Φ, hΦ, nΦ⟩ := SequenceSpaces.sequence_spaces.1 1 ∞ ENNReal.one_ne_top (by simp)
  -- the extension of the limit to all bounded sequences
  obtain ⟨L, hL⟩ := SequenceSpaces.exists_limit
  let Λ : ell ∞ ≃ₗᵢ[ℝ] StrongDual ℝ (ell 1) := ⟨Φ, nΦ⟩
  refine ⟨fun n => Φ (tail n), L.comp (Λ.symm : StrongDual ℝ (ell 1) →L[ℝ] ell ∞),
    fun n x => hΦ _ _, fun x => ?_, fun n => ?_⟩
  · -- `f_n x` is the sum of the `x k` with `k ≥ n`, which tends to `0`
    have summable : Summable fun k => x k := by
      have := lp.hasSum_norm (p := 1) (by simp) x
      simp only [ENNReal.toReal_one, Real.rpow_one] at this
      exact this.summable.of_norm
    refine (tendsto_sum_nat_add fun k => x k).congr fun n => ?_
    refine HasSum.unique ?_ (hΦ (tail n) x)
    rw [← hasSum_nat_add_iff' n]
    have zero : ∑ k ∈ Finset.range n, x k * tail n k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [tail_apply, ite_eq_left (Finset.mem_range.1 hk), mul_zero]
    rw [zero, sub_zero]
    refine ((summable_nat_add_iff n).2 summable).hasSum.congr_fun fun k => ?_
    rw [tail_apply, ite_eq_right (by omega), mul_one]
  · -- all tails converge to `1`
    have e : Λ.symm (Φ (tail n)) = tail n := Λ.symm_apply_apply (tail n)
    change L (Λ.symm (Φ (tail n))) = 1
    rw [e]
    refine hL _ _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [tail_apply, ite_eq_right (not_lt.2 hk)]

/-- What is true: if `X` is reflexive, every `ψ` is the evaluation at a point, so both kinds of
convergence agree. -/
theorem reflexive_case {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : Function.Surjective (Reflexive.J X)) (f : ℕ → StrongDual ℝ X)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) (ψ : StrongDual ℝ (StrongDual ℝ X)) :
    Tendsto (fun n => ψ (f n)) atTop (𝓝 0) := by
  obtain ⟨x, rfl⟩ := h ψ
  exact hf x

/-- `ana.duality.false-weak-star.witness`. The claim is false: in the dual of `ℓ^1` the tails of
the constant sequence `1` converge to `0` at each point of `ℓ^1`, and an extension of the limit
has the value `1` at all of them. -/
theorem counterexample : ¬ Claim := by
  intro claim
  obtain ⟨f, ψ, -, hf, hψ⟩ := example_tails
  have := claim (ell 1) f hf ψ
  simp only [hψ] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Arche.Lessons.Duality.FalseWeakStar
