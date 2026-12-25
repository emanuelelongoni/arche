import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.spaces.quotient.make-it-zero`:
when classes can be scaled.

In the general part `V ⧸ W` is the group of the cosets of the additive subgroup `W`.
-/

/-- Two real numbers are equivalent if their difference is an integer. -/
def Same (x y : ℝ) : Prop := ∃ n : ℤ, x - y = n

/-- The rule `r (v + W) = r v + W` is well defined for all `r` and `v`: if two vectors have the same
coset, then so have their multiples. -/
def ScalingWellDefined (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : AddSubgroup V) : Prop :=
  ∀ (r : K) (v v' : V), (v : V ⧸ W) = v' → ((r • v : V) : V ⧸ W) = (r • v' : V)

/-- Halving does not respect the equivalence of 0 and 1. -/
theorem not_same_halves : ¬ Same (0 / 2) (1 / 2) := by
  rintro ⟨n, hn⟩
  have h : (2 * n : ℤ) = -1 := by
    have : (2 * n : ℝ) = -1 := by linarith
    exact_mod_cast this
  omega

/-- Cosets can be scaled exactly when the subgroup is closed under multiples. -/
theorem scaling_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : AddSubgroup V) :
    ScalingWellDefined K W ↔ ∀ (r : K), ∀ w ∈ W, r • w ∈ W := by
  constructor
  · intro h r w hw
    have h1 := h r 0 w (QuotientAddGroup.eq.2 (by simpa using hw))
    simpa using QuotientAddGroup.eq.1 h1
  · intro h r v v' hv
    refine QuotientAddGroup.eq.2 ?_
    have := h r _ (QuotientAddGroup.eq.1 hv)
    rwa [smul_add, smul_neg] at this

/-- The claim `m2`. -/
theorem certificate :
    -- being equivalent is an equivalence relation, and sums respect it
    Equivalence Same ∧
    (∀ x x' y y', Same x x' → Same y y' → Same (x + y) (x' + y')) ∧
    -- halving does not: 0 and 1 are equivalent, their halves are not
    (Same 0 1 ∧ ¬ Same (0 / 2) (1 / 2)) ∧
    -- in general: the rule is well defined exactly when `W` is closed under multiples
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (W : AddSubgroup V),
      (ScalingWellDefined K W ↔ ∀ (r : K), ∀ w ∈ W, r • w ∈ W) ∧
      -- this means that there is an operation on the cosets with this rule
      (ScalingWellDefined K W ↔
        ∃ s : K → V ⧸ W → V ⧸ W, ∀ (r : K) (v : V), s r (v : V ⧸ W) = (r • v : V)) ∧
      -- and that `W` is a subspace
      (ScalingWellDefined K W ↔ ∃ S : Submodule K V, S.toAddSubgroup = W)) := by
  refine ⟨⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩, ?_, ⟨⟨-1, by norm_num⟩, not_same_halves⟩, ?_⟩
  · rintro x y ⟨n, hn⟩
    exact ⟨-n, by push_cast; linarith⟩
  · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by push_cast; linarith⟩
  · rintro x x' y y' ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by push_cast; linarith⟩
  · intro K V _ _ _ W
    refine ⟨scaling_iff W, ⟨fun h => ?_, ?_⟩, (scaling_iff W).trans ⟨fun h => ?_, ?_⟩⟩
    · exact ⟨fun r => Quotient.lift (fun v => ((r • v : V) : V ⧸ W))
        fun v v' hv => h r v v' (Quotient.sound hv), fun r v => rfl⟩
    · rintro ⟨s, hs⟩ r v v' hv
      rw [← hs, ← hs, hv]
    · exact ⟨{ W with smul_mem' := fun r w hw => h r w hw }, rfl⟩
    · rintro ⟨S, rfl⟩ r w hw
      exact S.smul_mem r hw

end Arche.Developments.MakeItZero.Claim2
