import Arche.Developments.LinearSystems.Shared

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check08
open Matrix

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-08`.

For every field, every `n` and every `n` by `n` matrix `A`, each of the options 1, 2, 3 implies that
`Av = b` has exactly one solution for every `b`. As in the explanation, options 1 and 2 each force the
rank to be `n`, and option 3 gives option 1. Option 4 does not suffice, over any field: the equations
`x + y = 1`, `x + y = 1` have the two solutions `(1, 0)` and `(0, 1)`.
-/

variable {K : Type*} [Field K]

theorem full_rank {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : A.rank = n) (b : Fin n → K) :
    ∃! v, A *ᵥ v = b := by
  obtain ⟨v, hv⟩ := Shared.reached A h b
  exact ⟨v, hv, fun u hu => Shared.unique A h u v (Eq.trans hu hv.symm)⟩

theorem first {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∀ b, ∃! v, A *ᵥ v = b := by
  refine full_rank A ?_
  by_contra ne
  obtain ⟨v, v0, hv⟩ := Shared.another A ne 0
  exact v0 (h v (by rw [hv, mulVec_zero]))

theorem second {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : ∀ b, ∃ v, A *ᵥ v = b) :
    ∀ b, ∃! v, A *ᵥ v = b := by
  refine full_rank A ?_
  by_contra ne
  obtain ⟨b, hb⟩ := Shared.missed A ne
  exact hb (h b)

/-- The equations `x + y = c₀`, `x + y = c₁`. -/
theorem two_equations (c₀ c₁ : K) (v : Fin 2 → K) :
    !![1, 1; 1, 1] *ᵥ v = ![c₀, c₁] ↔ (v 0 + v 1 = c₀ ∧ v 0 + v 1 = c₁) := by
  simp [funext_iff, Fin.forall_fin_two, dotProduct]

/-- The whole check. -/
theorem certificate {K : Type*} [Field K] :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      -- option 1 suffices
      ((∀ v, A *ᵥ v = 0 → v = 0) → ∀ b, ∃! v, A *ᵥ v = b) ∧
      -- option 2 suffices
      ((∀ b, ∃ v, A *ᵥ v = b) → ∀ b, ∃! v, A *ᵥ v = b) ∧
      -- option 3 suffices
      ((∃ b, ∃! v, A *ᵥ v = b) → ∀ b, ∃! v, A *ᵥ v = b)) ∧
    -- option 4 does not: the equations `x + y = 1`, `x + y = 1`
    ((∀ v : Fin 2 → K, !![1, 1; 1, 1] *ᵥ v = ![1, 1] ↔ (v 0 + v 1 = 1 ∧ v 0 + v 1 = 1)) ∧
      (![1, 1] : Fin 2 → K) ≠ 0 ∧
      !![1, 1; 1, 1] *ᵥ ![1, 0] = (![1, 1] : Fin 2 → K) ∧
      !![1, 1; 1, 1] *ᵥ ![0, 1] = (![1, 1] : Fin 2 → K) ∧
      (![1, 0] : Fin 2 → K) ≠ ![0, 1] ∧
      ¬ ∀ b : Fin 2 → K, ∃! v : Fin 2 → K, !![1, 1; 1, 1] *ᵥ v = b) := by
  have s1 : !![1, 1; 1, 1] *ᵥ ![1, 0] = (![1, 1] : Fin 2 → K) :=
    (two_equations 1 1 _).mpr (by simp)
  have s2 : !![1, 1; 1, 1] *ᵥ ![0, 1] = (![1, 1] : Fin 2 → K) :=
    (two_equations 1 1 _).mpr (by simp)
  have ne : (![1, 0] : Fin 2 → K) ≠ ![0, 1] := fun e => one_ne_zero (congrFun e 0)
  refine ⟨fun n A => ⟨first A, second A, fun ⟨b, hb⟩ => first A (Shared.homogeneous_trivial A b hb)⟩,
    two_equations 1 1, fun e => one_ne_zero (congrFun e 0), s1, s2, ne, fun all => ?_⟩
  exact ne ((all _).unique s1 s2)

end Arche.Developments.LinearSystems.Check08
