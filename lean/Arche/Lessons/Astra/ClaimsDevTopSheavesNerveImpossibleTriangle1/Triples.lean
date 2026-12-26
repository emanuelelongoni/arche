import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle1.Triples

abbrev D := ℤ × ℤ × ℤ

/-- Heights at vertices 1, 2, 3 give corrections along 12, 23, 31. -/
def differences : D →+ D where
  toFun h := (h.2.1 - h.1, h.2.2 - h.2.1, h.1 - h.2.2)
  map_zero' := by simp
  map_add' := by intro h k; ext <;> simp <;> ring

def total : D →+ ℤ where
  toFun d := d.1 + d.2.1 + d.2.2
  map_zero' := by simp
  map_add' := by intro h k; simp; ring

/-- For an unfilled triangle the sum classifies triples up to a change of heights. -/
theorem certificate :
    (∀ a b c : ℤ, (a, b, c) ∈ differences.range ↔ a + b + c = 0) ∧
    Nonempty ((D ⧸ differences.range) ≃+ ℤ) := by
  have zeroSum (a b c : ℤ) : (a, b, c) ∈ differences.range ↔ a + b + c = 0 := by
    constructor
    · rintro ⟨⟨x, y, z⟩, h⟩
      change (y - x, z - y, x - z) = (a, b, c) at h
      simp only [Prod.mk.injEq] at h
      omega
    · intro h
      refine ⟨(0, a, -c), ?_⟩
      change (a - 0, -c - a, 0 - -c) = (a, b, c)
      simp only [Prod.mk.injEq]
      omega
  refine ⟨zeroSum, ?_⟩
  have eq : differences.range = total.ker := by
    ext ⟨a, b, c⟩
    exact zeroSum a b c
  rw [eq]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective total fun a =>
    ⟨(a, 0, 0), by simp [total]⟩⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle1.Triples
