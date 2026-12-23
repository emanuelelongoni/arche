import Mathlib

open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.FalseTorsion
/-- comb.incidence.false-torsion.witness. -/
theorem progression (n : ℕ) (hn : 0 < n) :
    let A := Icc (1 : ℤ) n
    A.Nonempty ∧ A + A = Icc 2 (2 * (n : ℤ)) ∧
    (A+A).card = 2*n-1 ∧ (A+A).card < 2*A.card ∧
    ∀ H : AddSubgroup ℤ, (↑A : Set ℤ) ⊆ H → H = ⊤ ∧ Infinite H := by
  intro A
  have one : (1 : ℤ) ∈ A := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have sums : A + A = Icc 2 (2 * (n : ℤ)) := by
    ext z
    simp only [A, mem_add, mem_Icc]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      omega
    · intro hz
      exact ⟨max 1 (z-n), by omega, z-max 1 (z-n), by omega, by omega⟩
  refine ⟨⟨1,one⟩, sums, ?_, ?_, ?_⟩
  · rw [sums, Int.card_Icc]
    omega
  · rw [sums, Int.card_Icc, show A = Icc (1 : ℤ) n from rfl, Int.card_Icc]
    omega
  intro H h
  have top : H = ⊤ := by
    apply top_unique
    intro z _
    simpa using H.zsmul_mem (h one) z
  exact ⟨top, by rw [top]; infer_instance⟩
end Arche.Lessons.Incidence.FalseTorsion
