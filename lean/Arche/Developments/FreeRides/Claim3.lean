import Arche.Lessons.First.W5Operators.NullSequences

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.operators.quotient.free-rides`, stated in the section "What
the beginning does not matter for". The sequences are numbered from `0`, so the first `n` places are
those with `k < n`. The space `Bdd ℝ` of the bounded sequences, the subspace `c00 ℝ` of the finite
lists, `cut x n`, which agrees with `x` in the first `n` places and is `0` afterwards, and
`harmonic ℝ`, the sequence `1, 1/2, 1/3, …`, are those of `W5Operators.NullSequences`.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Operators.NullSequences

/-- A null sequence has finite lists as near as one likes, and nothing else has. -/
theorem distance_zero_iff (x : Bdd ℝ) :
    IsGLB ((fun u => ‖x - u‖) '' (c00 ℝ : Set (Bdd ℝ))) 0 ↔ Tendsto (fun n => x n) atTop (𝓝 0) := by
  constructor
  · intro h
    refine isClosed_c0.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨_, ⟨u, hu, rfl⟩, -, hlt⟩ := h.exists_between hε
    exact ⟨u, c00_le_c0 hu, by rwa [dist_eq_norm]⟩
  · intro h
    refine ⟨by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _, fun b hb => ?_⟩
    refine ge_of_tendsto' (tailSup_tendsto (x := x) h) fun N => ?_
    rw [← norm_sub_cut]
    exact hb ⟨_, cut_mem x N, rfl⟩

/-- The rest `1/(n+1), 1/(n+2), …` has the length `1/(n+1)`. -/
theorem harmonic_rest (n : ℕ) : ‖harmonic ℝ - cut (harmonic ℝ) n‖ = 1 / ((n : ℝ) + 1) := by
  have e : ∀ k, ‖harmonic ℝ k‖ = 1 / ((k : ℝ) + 1) := fun k => by
    rw [harmonic_apply, Real.norm_of_nonneg (by positivity)]
  rw [norm_sub_cut]
  refine le_antisymm (ciSup_le fun k => ?_) (e n ▸ le_tailSup _ le_rfl)
  rw [e]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith [k.cast_nonneg (α := ℝ)])

/-- The claim `m3`. -/
theorem certificate :
    -- the length is the least upper bound of the `|xₙ|`
    (∀ x : Bdd ℝ, IsLUB (range fun n => |x n|) ‖x‖) ∧
    -- every bounded sequence of real numbers is meant
    (∀ f : ℕ → ℝ, BddAbove (range fun n => |f n|) → ∃ x : Bdd ℝ, ∀ n, x n = f n) ∧
    -- the subspace consists of the sequences with finitely many entries that are not 0
    (∀ x : Bdd ℝ, x ∈ c00 ℝ ↔ {n | x n ≠ 0}.Finite) ∧
    -- the distance from it is 0 exactly for the null sequences
    (∀ x : Bdd ℝ, IsGLB ((fun u => ‖x - u‖) '' (c00 ℝ : Set (Bdd ℝ))) 0 ↔
      Tendsto (fun n => x n) atTop (𝓝 0)) ∧
    -- the sequence `1, 1/2, 1/3, …`, its first `n` entries, and the length of what remains
    ((∀ k, harmonic ℝ k = 1 / ((k : ℝ) + 1)) ∧
      (∀ n k, cut (harmonic ℝ) n k = if k < n then 1 / ((k : ℝ) + 1) else 0) ∧
      ∀ n : ℕ, cut (harmonic ℝ) n ∈ c00 ℝ ∧
        ‖harmonic ℝ - cut (harmonic ℝ) n‖ = 1 / ((n : ℝ) + 1)) ∧
    -- so it has the distance 0 from the finite lists, but it is not one of them
    (IsGLB ((fun u => ‖harmonic ℝ - u‖) '' (c00 ℝ : Set (Bdd ℝ))) 0 ∧ harmonic ℝ ∉ c00 ℝ) := by
  refine ⟨fun x => lp.isLUB_norm x, fun f hf => ⟨⟨f, memℓp_infty hf⟩, fun n => rfl⟩, fun x => ?_,
    distance_zero_iff, ⟨fun k => harmonic_apply k, fun n k => cut_apply _ _ _,
      fun n => ⟨cut_mem _ _, harmonic_rest n⟩⟩,
    (distance_zero_iff _).2 harmonic_mem, harmonic_notMem⟩
  constructor
  · rintro ⟨N, hN⟩
    exact (finite_lt_nat N).subset fun n hn => not_le.1 fun h => hn (hN n h)
  · intro h
    obtain ⟨N, hN⟩ := h.bddAbove
    exact ⟨N + 1, fun n hn => by_contra fun h' => by have := hN h'; omega⟩

end Arche.Developments.FreeRides.Claim3
