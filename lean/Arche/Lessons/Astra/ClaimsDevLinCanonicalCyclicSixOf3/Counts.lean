import Arche.Lessons.Next.LinCanonical.FieldOfTwo

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf3.Counts
open Matrix Polynomial
open Arche.Lessons.Next.LinCanonical.FieldOfTwo

/-- Invariant-factor lists distinguish the six classes and give their sizes in order. -/
theorem certificate :
    {A : M | IsUnit A}.ncard = 168 ∧
    (∀ A : M, ∃! l, A ∈ cls l) ∧
    (∀ (A : M) l, A ∈ cls l → ∀ B : M,
      (∃ P : GL (Fin 3) F, B = P⁻¹.val * A * P.val) ↔ B ∈ cls l) ∧
    {l | ∃ A : M, IsUnit A ∧ A ∈ cls l} =
      {[f₁], [f₂], [f₃], [s ^ 3], [s, s ^ 2], [s, s, s]} ∧
    {l | ∃ A : M, IsUnit A ∧ A ∈ cls l}.ncard = 6 ∧
    (cls [f₁]).ncard = 24 ∧ (cls [f₂]).ncard = 24 ∧ (cls [f₃]).ncard = 56 ∧
    (cls [s ^ 3]).ncard = 42 ∧ (cls [s, s ^ 2]).ncard = 21 ∧
    (cls [s, s, s]).ncard = 1 := by
  obtain ⟨⟨_, _, total⟩, ⟨uniq, conj, _⟩, ⟨_, cube, adm, lists, num⟩, _, _, _, _,
    a, b, c, d, e, f, _⟩ := fieldOfTwo
  have eq : {l | ∃ A : M, IsUnit A ∧ A ∈ cls l} = {l | Admissible l} := Set.ext adm
  change f₄ = s ^ 3 at cube
  rw [eq, ← cube]
  exact ⟨total, uniq, conj, lists, num, a, b, c, d, e, f⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf3.Counts
