import Mathlib.GroupTheory.Commutator.Basic

namespace Arche.Lessons.Astra.SolvableCommutators1.Normal

open scoped commutatorElement

/-- The commutator lies in N. If only the identity occurs as such a
commutator in N, every member of N is central. -/
theorem certificate {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] :
    (∀ n ∈ N, ∀ g : G, ⁅n, g⁆ ∈ N) ∧
    ((∀ a b : G, ⁅a, b⁆ ∈ N → ⁅a, b⁆ = 1) → N ≤ Subgroup.center G) := by
  have inside (n : G) (hn : n ∈ N) (g : G) : ⁅n, g⁆ ∈ N := by
    have hc : g * n⁻¹ * g⁻¹ ∈ N := hN.conj_mem n⁻¹ (N.inv_mem hn) g
    rw [commutatorElement_def, mul_assoc n g, mul_assoc n]
    exact N.mul_mem hn hc
  refine ⟨inside, ?_⟩
  intro only n hn
  apply Subgroup.mem_center_iff.mpr
  intro g
  have trivial : ⁅n, g⁆ = 1 := only n g (inside n hn g)
  exact (commutatorElement_eq_one_iff_mul_comm.mp trivial).symm

end Arche.Lessons.Astra.SolvableCommutators1.Normal
