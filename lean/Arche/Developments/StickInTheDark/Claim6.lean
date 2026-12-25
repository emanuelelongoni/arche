import Arche.Lessons.First.W5Operators.DualNorm

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the
section "Measuring the measurements".

`Bidual ℝ V` is `V**`, the bounded linear maps from `V*` to the numbers with their norm, and
`J ℝ V` is the linear map `J`, from the certificate of `ana.operators.dual-norm`.
-/

open Arche.Lessons.First.W5Operators.DualNorm
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- The claim `m6`. -/
theorem certificate :
    -- `J x` shows for each `f` the number `f x`, and `J` is linear
    (∀ (x : V) (f : StrongDual ℝ V), J ℝ V x f = f x) ∧
    (∀ x y : V, J ℝ V (x + y) = J ℝ V x + J ℝ V y) ∧
    (∀ (t : ℝ) (x : V), J ℝ V (t • x) = t • J ℝ V x) ∧
    -- the norm of `J x`, the least upper bound of `|f x|` for `‖f‖ ≤ 1`, is the length of `x`
    (∀ x : V, IsLUB {c : ℝ | ∃ f : StrongDual ℝ V, ‖f‖ ≤ 1 ∧ |f x| = c} ‖J ℝ V x‖ ∧
      ‖J ℝ V x‖ = ‖x‖) ∧
    -- `V**` is complete, so every sequence in the copy whose members settle has a limit in `V**`
    CompleteSpace (Bidual ℝ V) ∧
    (∀ x : ℕ → V, CauchySeq (fun n => J ℝ V (x n)) →
      ∃ F : Bidual ℝ V, Tendsto (fun n => J ℝ V (x n)) atTop (𝓝 F)) ∧
    -- the copy together with these limits is the closure of `J(V)`, and it is complete
    (∀ F : Bidual ℝ V, F ∈ closure (Set.range (J ℝ V)) ↔
      ∃ x : ℕ → V, Tendsto (fun n => J ℝ V (x n)) atTop (𝓝 F)) ∧
    IsComplete (closure (Set.range (J ℝ V))) ∧
    -- the copy is dense in it
    ∀ F ∈ closure (Set.range (J ℝ V)), ∀ ε > 0, ∃ x : V, ‖F - J ℝ V x‖ < ε := by
  refine ⟨J_apply, map_add _, map_smul _, fun x => ⟨?_, norm_J x⟩, inferInstance,
    fun x hx => cauchySeq_tendsto_of_complete hx, fun F => ?_, isClosed_closure.isComplete,
    fun F hF ε hε => ?_⟩
  · rw [norm_J]
    exact (norm_isGreatest (𝕜 := ℝ) x).isLUB
  · rw [mem_closure_iff_seq_limit]
    constructor
    · rintro ⟨y, hy, lim⟩
      choose x hx using hy
      exact ⟨x, by simpa only [hx] using lim⟩
    · rintro ⟨x, lim⟩
      exact ⟨_, fun n => ⟨x n, rfl⟩, lim⟩
  · obtain ⟨_, ⟨x, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hF ε hε
    exact ⟨x, by rwa [← dist_eq_norm]⟩

end Arche.Developments.StickInTheDark.Claim6
