import Mathlib

/-! Certificate of `x.tech.recognise-a-product-from-inside.08.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open scoped commutatorElement

namespace Arche.Lessons.EasyPieces.MeetsCommutatorTrivially

theorem main {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : N ⊓ commutator G = ⊥) :
    (commutator G).Normal ∧
    (∀ n ∈ N, ∀ g : G, g * n⁻¹ * g⁻¹ ∈ N) ∧
    (∀ n ∈ N, ∀ g : G, n * (g * n⁻¹ * g⁻¹) ∈ N) ∧
    (∀ n ∈ N, ∀ g : G, ⁅n, g⁆ ∈ commutator G) ∧
    (∀ n ∈ N, ∀ g : G, ⁅n, g⁆ ∈ N ⊓ commutator G) ∧
    (∀ n ∈ N, ∀ g : G, ⁅n, g⁆ = 1) ∧
    (∀ n ∈ N, ∀ g : G, n * g = g * n) ∧
    N ≤ Subgroup.center G := by
  have hNorm : (commutator G).Normal := inferInstance
  have hConj : ∀ n ∈ N, ∀ g : G, g * n⁻¹ * g⁻¹ ∈ N := by
    intro n hn g
    simpa using (inferInstance : N.Normal).conj_mem (n⁻¹) (N.inv_mem hn) g
  have hN : ∀ n ∈ N, ∀ g : G, n * (g * n⁻¹ * g⁻¹) ∈ N := by
    intro n hn g
    exact N.mul_mem hn (hConj n hn g)
  have hElemN : ∀ n ∈ N, ∀ g : G, ⁅n, g⁆ ∈ N := by
    intro n hn g
    simpa [commutatorElement_def, mul_assoc] using hN n hn g
  have hG : ∀ n ∈ N, ∀ g : G, ⁅n, g⁆ ∈ commutator G := by
    intro n _ g
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top n) (Subgroup.mem_top g)
  have hInter : ∀ n ∈ N, ∀ g : G, ⁅n, g⁆ ∈ N ⊓ commutator G := by
    intro n hn g
    exact ⟨hElemN n hn g, hG n hn g⟩
  have hOne : ∀ n ∈ N, ∀ g : G, ⁅n, g⁆ = 1 := by
    intro n hn g
    have hmemBot : ⁅n, g⁆ ∈ (⊥ : Subgroup G) := by
      rw [← h]
      exact hInter n hn g
    simpa using hmemBot
  have hComm : ∀ n ∈ N, ∀ g : G, n * g = g * n := by
    intro n hn g
    exact commutatorElement_eq_one_iff_mul_comm.mp (hOne n hn g)
  have hCenter : N ≤ Subgroup.center G := by
    intro n hn
    rw [Subgroup.mem_center_iff]
    intro g
    exact (hComm n hn g).symm
  exact ⟨hNorm, hConj, hN, hG, hInter, hOne, hComm, hCenter⟩

end Arche.Lessons.EasyPieces.MeetsCommutatorTrivially