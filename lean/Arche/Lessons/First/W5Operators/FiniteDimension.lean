import Arche.Lessons.First.W5Near.FiniteDimension
import Arche.Lessons.First.W5Operators.Continuous
import Arche.Lessons.Linear.Coordinates
import Mathlib.LinearAlgebra.Basis.Defs

set_option autoImplicit false

/-!
# Finite dimension is what makes all linear maps continuous

Certifies `ana.operators.finite-dimension.proof`. The bound of the coordinates by the length is taken
from `ana.near.finite-dimension`, and the basis of an arbitrary space from `lin.coords.between`.
Mathlib's theorems on finite-dimensional normed spaces are not used.
-/

namespace Arche.Lessons.First.W5Operators.FiniteDimension

open Module
open Arche.Lessons.First.W5Operators.Continuous

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Step 1. If `V` has a basis `b₁, …, bₙ`, every linear map from `V` to a normed space is
bounded. -/
theorem bounded_of_basis {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {n : ℕ}
    (b : Basis (Fin n) 𝕜 V) (T : V →ₗ[𝕜] W) : IsBounded T := by
  obtain ⟨⟨c, hc, coords⟩, -⟩ :=
    W5Near.FiniteDimension.byCompactness b (fun v => ‖v‖) (isNorm_norm 𝕜 V)
  -- A number `M ≥ 0` with `‖T(b_i)‖ ≤ M` for all `i`.
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ‖T (b i)‖ ≤ M := by
    obtain ⟨M, hM⟩ := Finite.exists_le fun i => ‖T (b i)‖
    exact ⟨max M 0, le_max_right _ _, fun i => (hM i).trans (le_max_left _ _)⟩
  refine ⟨M / c, by positivity, fun x => ?_⟩
  let t := fun i => b.repr x i
  have hx : ∑ i, t i • b i = x := b.sum_repr x
  have upper : ‖T x‖ ≤ M * ∑ i, ‖t i‖ := by
    calc ‖T x‖ = ‖∑ i, t i • T (b i)‖ := by rw [← hx, map_sum]; simp only [map_smul]
      _ ≤ ∑ i, ‖t i • T (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, M * ‖t i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)
      _ = M * ∑ i, ‖t i‖ := by rw [Finset.mul_sum]
  have lower : ∑ i, ‖t i‖ ≤ ‖x‖ / c := by
    rw [le_div_iff₀ hc, mul_comm]
    simpa only [hx] using coords t
  calc ‖T x‖ ≤ M * (‖x‖ / c) := upper.trans (mul_le_mul_of_nonneg_left lower hM0)
    _ = M / c * ‖x‖ := by ring

/-- Step 2. If `V` has no finite basis, there is an unbounded linear `f : V → 𝕜`. -/
theorem unbounded_of_no_basis (h : ¬ ∃ n : ℕ, Nonempty (Basis (Fin n) 𝕜 V)) :
    ∃ f : V →ₗ[𝕜] 𝕜, ¬ IsBounded f := by
  -- The space has a basis `B`, and it is infinite.
  obtain ⟨B, -, -, ind, span⟩ := Arche.Coordinates.between (K := 𝕜) (∅ : Set V) Set.univ
    (linearIndepOn_empty 𝕜 id) (Set.empty_subset _) Submodule.span_univ
  let b : Basis B 𝕜 V := Basis.mk ind (by simp [span])
  have hb : ∀ x, b x = (x : V) := fun x => by simp [b]
  have inf : Infinite B := by
    by_contra fin
    rw [not_infinite_iff_finite] at fin
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
    exact h ⟨n, ⟨b.reindex e⟩⟩
  -- Different members `e 0, e 1, …` of it, numbered from `0`.
  let e : ℕ ↪ B := Infinite.natEmbedding B
  -- `f` has the value `n ‖b_n‖` at the `n`-th of them, and `0` at the other members.
  let value : B → 𝕜 := Function.extend e (fun n => (((n + 1 : ℕ) * ‖(e n : V)‖ : ℝ) : 𝕜)) 0
  let f : V →ₗ[𝕜] 𝕜 := b.constr 𝕜 value
  have hf : ∀ n, ‖f (e n : V)‖ = (n + 1 : ℕ) * ‖(e n : V)‖ := fun n => by
    have : f (e n : V) = value (e n) := by rw [← hb]; exact b.constr_basis 𝕜 value (e n)
    rw [this, show value (e n) = _ from e.injective.extend_apply _ _ n]
    exact RCLike.norm_of_nonneg (by positivity)
  refine ⟨f, ?_⟩
  rintro ⟨C, -, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have pos : 0 < ‖(e n : V)‖ := norm_pos_iff.2 (by rw [← hb]; exact b.ne_zero _)
  have a : ((n + 1 : ℕ) : ℝ) * ‖(e n : V)‖ ≤ C * ‖(e n : V)‖ := (hf n).symm.le.trans (hC _)
  have := le_of_mul_le_mul_right a pos
  push_cast at this
  linarith

/-- Certifies `ana.operators.finite-dimension.proof`: parts (a) and (b). That `V` has finite
dimension means that it has a basis with `n` members for some `n ≥ 0`. -/
theorem finiteDimension (𝕜 : Type*) (V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] :
    ((∃ n : ℕ, Nonempty (Basis (Fin n) 𝕜 V)) →
      ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] (T : V →ₗ[𝕜] W), IsBounded T) ∧
    ((¬ ∃ n : ℕ, Nonempty (Basis (Fin n) 𝕜 V)) → ∃ f : V →ₗ[𝕜] 𝕜, ¬ IsBounded f) :=
  ⟨fun ⟨_, ⟨b⟩⟩ _ _ _ T => bounded_of_basis b T, unbounded_of_no_basis⟩

end Arche.Lessons.First.W5Operators.FiniteDimension
