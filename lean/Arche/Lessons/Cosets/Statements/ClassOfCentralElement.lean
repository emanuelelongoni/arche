import Mathlib

namespace Arche.Lessons.Cosets.Statements.ClassOfCentralElement

variable {G : Type*} [Group G]

def conjugacyClass (x : G) : Set G := Set.range fun g => g * x * g⁻¹

/-- Source: grp.cosets.class-of-central-element. -/
theorem singletonClasses :
    (∀ x : G, conjugacyClass x = {x} ↔ ∀ g : G, g * x = x * g) ∧
    conjugacyClass (1 : G) = {1} ∧
    ((∀ x g : G, g * x = x * g) ↔ ∀ x : G, conjugacyClass x = {x}) := by
  have singleton (x : G) : conjugacyClass x = {x} ↔ ∀ g : G, g * x = x * g := by
    constructor
    · intro h g
      apply mul_inv_eq_iff_eq_mul.mp
      have mem : g * x * g⁻¹ ∈ conjugacyClass x := ⟨g, rfl⟩
      exact Set.mem_singleton_iff.mp (h ▸ mem)
    · intro commutes
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        exact Set.mem_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr (commutes g))
      · intro mem
        obtain rfl := Set.mem_singleton_iff.mp mem
        exact ⟨1, by simp⟩
  exact ⟨singleton, (singleton 1).2 (by simp),
    ⟨fun h x => (singleton x).2 (h x), fun h x => (singleton x).1 (h x)⟩⟩

end Arche.Lessons.Cosets.Statements.ClassOfCentralElement
