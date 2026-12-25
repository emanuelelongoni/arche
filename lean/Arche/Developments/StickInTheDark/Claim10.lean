import Arche.Lessons.First.W5Operators.NotAttained

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.operators.dual-norm.stick-in-the-dark`, the problem
"What all measurements agree on".

The space `c0` of the null sequences is that of the certificate of `ana.operators.false-attained`.
The entries are numbered from `0`.
-/

open Arche.Lessons.First.W5Operators.NotAttained
open Filter Topology

/-- A sequence with zeros from the place `N` on. -/
def cut (N : ℕ) (u : ℕ → ℝ) : c0 :=
  ofSeq (fun n => if n < N then u n else 0) <| tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_right (by omega)]

/-- The sequence `e n` with a `1` at the place `n` and `0` everywhere else. -/
def e (n : ℕ) : c0 :=
  ofSeq (fun k => if k = n then 1 else 0) <| tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop n] with k hk
    rw [ite_eq_right (by omega)]

theorem e_apply (n k : ℕ) : e n k = if k = n then 1 else 0 := rfl

/-- The entry at the place `n` is an honest measurement. -/
noncomputable def entry (n : ℕ) : StrongDual ℝ c0 :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by rw [one_mul]; exact abs_le_norm x n

theorem entry_apply (n : ℕ) (x : c0) : entry n x = x n := rfl

theorem norm_entry_le (n : ℕ) : ‖entry n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  refine le_antisymm (norm_le zero_le_one fun k => ?_) ?_
  · rw [e_apply]
    split_ifs <;> simp
  · simpa [e_apply] using abs_le_norm (e n) n

theorem cut_eq_sum (N : ℕ) (u : ℕ → ℝ) : cut N u = ∑ n ∈ Finset.range N, u n • e n := by
  refine DFunLike.ext _ _ fun k => ?_
  change (if k < N then u k else 0) = entry k (∑ n ∈ Finset.range N, u n • e n)
  simp [map_sum, entry_apply, e_apply]

/-- Part 1 of the problem: the vector with the signs of the numbers `f (e n)`. -/
theorem sum_le (f : StrongDual ℝ c0) (N : ℕ) : ∑ n ∈ Finset.range N, |f (e n)| ≤ ‖f‖ := by
  have sign (n : ℕ) : ∃ u : ℝ, |u| ≤ 1 ∧ u * f (e n) = |f (e n)| := by
    rcases abs_choice (f (e n)) with h | h
    · exact ⟨1, by simp, by rw [h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h, neg_one_mul]⟩
  choose u hu hf using sign
  have small : ‖cut N u‖ ≤ 1 := norm_le zero_le_one fun k => by
    change |if k < N then u k else 0| ≤ 1
    split_ifs
    · exact hu k
    · simp
  calc ∑ n ∈ Finset.range N, |f (e n)| = f (cut N u) := by simp [cut_eq_sum, map_sum, hf]
    _ ≤ ‖f‖ * ‖cut N u‖ := (le_abs_self _).trans (f.le_opNorm _)
    _ ≤ ‖f‖ := mul_le_of_le_one_right (norm_nonneg f) small

/-- With a finite basis the coordinates are measurements, and if they all go to `0`, so does the
length. -/
theorem norm_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {x : ℕ → V} (h : ∀ f : StrongDual ℝ V, Tendsto (fun n => f (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ V
  have coord (i) : Tendsto (fun n => b.repr (x n) i) atTop (𝓝 0) :=
    h (LinearMap.toContinuousLinearMap (b.coord i))
  have bound : Tendsto (fun n => ∑ i, |b.repr (x n) i| * ‖b i‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => ((coord i).abs.mul_const ‖b i‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) bound
  calc ‖x n‖ = ‖∑ i, b.repr (x n) i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr (x n) i • b i‖ := norm_sum_le _ _
    _ = ∑ i, |b.repr (x n) i| * ‖b i‖ := by simp only [norm_smul, Real.norm_eq_abs]

/-- The claim `m10`. -/
theorem certificate :
    -- the first `N` numbers `|f (e n)|` have together at most the norm of `f`
    (∀ (f : StrongDual ℝ c0) (N : ℕ), ∑ n ∈ Finset.range N, |f (e n)| ≤ ‖f‖) ∧
    -- so every measurement says that the `e n` go to `0`
    (∀ f : StrongDual ℝ c0, Tendsto (fun n => f (e n)) atTop (𝓝 0)) ∧
    -- they do not
    ((∀ n, ‖e n‖ = 1) ∧ ¬ Tendsto e atTop (𝓝 0)) ∧
    -- for each `n` some honest measurement still shows `1`
    (∀ n, ∃ f : StrongDual ℝ c0, ‖f‖ ≤ 1 ∧ f (e n) = 1) ∧
    -- in the plane, with any norm, this cannot happen
    ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V], Module.finrank ℝ V = 2 →
      ∀ x : ℕ → V, (∀ f : StrongDual ℝ V, Tendsto (fun n => f (x n)) atTop (𝓝 0)) →
        Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  refine ⟨sum_le, fun f => ?_, ⟨norm_e, fun h => ?_⟩, fun n => ⟨entry n, norm_entry_le n, ?_⟩,
    fun V _ _ h2 x h => ?_⟩
  · have s : Summable fun n => |f (e n)| :=
      summable_of_sum_range_le (fun _ => abs_nonneg _) (sum_le f)
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 s.tendsto_atTop_zero
  · have := h.norm
    simp only [norm_e, norm_zero] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  · simp [entry_apply, e_apply]
  · have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ h2
    exact norm_tendsto h

end Arche.Developments.StickInTheDark.Claim10
