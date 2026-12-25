import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.free.basis.exactly-one-way`, stated in the section "The step that divides".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule

/-- The proof of the section, over a ring in which every `a ≠ 0` has a left inverse. -/
theorem divide : ∀ (R V ι : Type*) [Ring R] [AddCommGroup V] [Module R V],
    (∀ a : R, a ≠ 0 → ∃ c : R, c * a = 1) → ∀ b : ι → V, span R (Set.range b) = ⊤ →
    (∀ i : ι, span R (Set.range fun j : {j // j ≠ i} => b j) ≠ ⊤) → LinearIndependent R b := by
  intro R V ι _ _ _ inv b gen spare
  classical
  refine linearIndependent_iff.2 fun l hl => Finsupp.ext fun i => ?_
  by_contra hi
  obtain ⟨c, hc⟩ := inv (l i) hi
  -- the rest of the combination uses only the members `b j` with `j ≠ i`
  have rest : Finsupp.linearCombination R b (l.erase i) ∈
      span R (Set.range fun j : {j // j ≠ i} => b j) := by
    rw [Finsupp.linearCombination_apply]
    refine sum_mem fun j hj => smul_mem _ _ (subset_span ⟨⟨j, ?_⟩, rfl⟩)
    rw [Finsupp.support_erase] at hj
    exact Finset.ne_of_mem_erase hj
  rw [← Finsupp.single_add_erase i l, map_add, Finsupp.linearCombination_single] at hl
  -- divide by the coefficient of `b i`
  have hb : b i ∈ span R (Set.range fun j : {j // j ≠ i} => b j) := by
    have e : b i = c • l i • b i := by rw [smul_smul, hc, one_smul]
    rw [e, eq_neg_of_add_eq_zero_left hl]
    exact smul_mem _ _ (neg_mem rest)
  -- so `b i` can be left out
  refine spare i (top_le_iff.1 (gen ▸ span_le.2 ?_))
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · exact h ▸ hb
  · exact subset_span ⟨⟨j, h⟩, rfl⟩

/-- The claim `m3`. Only a left inverse of each `a ≠ 0` is needed, and `R` need not be commutative.
The family without the member `i` is its restriction to the indices `j ≠ i`. -/
theorem certificate :
    (∀ (R V ι : Type*) [Ring R] [AddCommGroup V] [Module R V],
      (∀ a : R, a ≠ 0 → ∃ c : R, c * a = 1) → ∀ b : ι → V, span R (Set.range b) = ⊤ →
      (∀ i : ι, span R (Set.range fun j : {j // j ≠ i} => b j) ≠ ⊤) → LinearIndependent R b) ∧
    -- in particular over a field
    ∀ (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] (b : ι → V),
      span K (Set.range b) = ⊤ →
      (∀ i : ι, span K (Set.range fun j : {j // j ≠ i} => b j) ≠ ⊤) → LinearIndependent K b := by
  exact ⟨divide, fun K V ι _ _ _ => divide K V ι fun a ha => ⟨a⁻¹, inv_mul_cancel₀ ha⟩⟩

end Arche.Developments.ExactlyOneWay.Claim3
