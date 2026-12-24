import Arche.Developments.LinearSystems.Shared

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check02
open Matrix

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-02`.

If `Av = b` has exactly one solution, then `Av = 0` has only the solution `0` (option 1), and every
system `Av = c` has at most one solution (option 3). This is proved for every field, every size and
every matrix. Options 2 and 4 fail, over every field, for the two equations `x = 0`, `x = 0` for one
unknown.
-/

/-- The two equations `x = c₀`, `x = c₁` for one unknown. -/
theorem two_equations {K : Type*} [Field K] (c₀ c₁ : K) (v : Fin 1 → K) :
    (!![1; 1] : Matrix (Fin 2) (Fin 1) K) *ᵥ v = ![c₀, c₁] ↔ (v 0 = c₀ ∧ v 0 = c₁) := by
  simp [funext_iff, Fin.forall_fin_two, dotProduct]

/-- The whole check. -/
theorem certificate {K : Type*} [Field K] :
    -- options 1 and 3 follow, for all sizes and all matrices
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K), (∃! v, A *ᵥ v = b) →
      (∀ v, A *ᵥ v = 0 ↔ v = 0) ∧
      (∀ (c : Fin m → K) (u v : Fin n → K), A *ᵥ u = c → A *ᵥ v = c → u = v)) ∧
    -- options 2 and 4 do not: `x = 0`, `x = 0` has exactly one solution
    (∃! v : Fin 1 → K, !![1; 1] *ᵥ v = ![(0 : K), 0]) ∧
    -- option 2 fails for it, since `x = 0`, `x = 1` has no solution
    (¬ ∃ v : Fin 1 → K, !![1; 1] *ᵥ v = ![(0 : K), 1]) ∧
    (¬ ∀ c : Fin 2 → K, ∃! v : Fin 1 → K, !![1; 1] *ᵥ v = c) ∧
    -- option 4 fails for it, since there are two equations and one unknown
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 1) ∧
    -- the matrix is that of the equations `x = c₀`, `x = c₁`
    (∀ (c₀ c₁ : K) (v : Fin 1 → K),
      (!![1; 1] : Matrix (Fin 2) (Fin 1) K) *ᵥ v = ![c₀, c₁] ↔ (v 0 = c₀ ∧ v 0 = c₁)) := by
  have none : ¬ ∃ v : Fin 1 → K, !![1; 1] *ᵥ v = ![(0 : K), 1] := by
    rintro ⟨v, hv⟩
    obtain ⟨h0, h1⟩ := (two_equations 0 1 v).mp hv
    exact zero_ne_one (h0.symm.trans h1)
  refine ⟨fun m n A b h => ?_, ⟨0, (two_equations 0 0 0).mpr ⟨rfl, rfl⟩, fun v hv => ?_⟩, none,
    fun all => none (all _).exists, by decide, two_equations⟩
  · have triv := Shared.homogeneous_trivial A b h
    exact ⟨fun v => ⟨triv v, fun e => by rw [e, mulVec_zero]⟩, Shared.at_most_one A triv⟩
  · ext i
    rw [Subsingleton.elim i 0]
    exact ((two_equations 0 0 v).mp hv).1

end Arche.Developments.LinearSystems.Check02
