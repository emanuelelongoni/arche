import Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Bottom
open Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
variable {G : Type*} [Group G] {n : ℕ} (C : Chain G n)

def preserves (a : MulAut G) := ∀ i, (C.term i).map a.toMonoidHom = C.term i

/-- On the quotient of the term itself, the identity sends [x] to [a x]. -/
def factorId (a : MulAut G) (ha : preserves C a) (i : ℕ) : Prop :=
  ∀ x : C.term i,
    (x : (C.term i) ⧸ ((C.term (i+1)).subgroupOf (C.term i))) =
      (⟨a x, by
        have e : a x ∈ (C.term i).map a.toMonoidHom := ⟨x,x.property,rfl⟩
        rwa [ha i] at e⟩ : C.term i)

theorem certificate :
    (∀ a : MulAut G, a ∈ C.stab ↔ ∀ i < n, ∀ x ∈ C.term i, x⁻¹ * a x ∈ C.term (i+1)) ∧
    (∀ a ∈ C.stab, preserves C a) ∧
    ((∀ i, (C.term i).Normal) → ∀ a : MulAut G,
      (a ∈ C.stab ↔ ∃ ha : preserves C a, ∀ i < n, factorId C a ha i) ∧
      ∀ i, ∀ x : G, x⁻¹ * a x ∈ C.term (i+1) ↔ a x * x⁻¹ ∈ C.term (i+1)) := by
  have stab (a : MulAut G) : a ∈ C.stab ↔ ∀ i < n, ∀ x ∈ C.term i, x⁻¹ * a x ∈ C.term (i+1) := by
    refine ⟨fun h i _ => h i, ?_⟩
    intro h i x hx
    by_cases hi : i < n
    · exact h i hi x hx
    rw [C.stop i (le_of_not_gt hi),Subgroup.mem_bot] at hx
    simp [hx]
  have pres (a : MulAut G) (ha : a ∈ C.stab) : preserves C a := by
    intro i
    exact le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact C.preserve ha i hx) (C.onto ha i)
  refine ⟨stab,pres,fun normal a => ⟨?_,fun i x => (normal (i+1)).mem_comm_iff⟩⟩
  constructor
  · intro ha
    exact ⟨pres a ha,fun i _ x => QuotientGroup.eq.mpr (ha i x x.property)⟩
  · rintro ⟨h,e⟩
    exact (stab a).mpr fun i hi x hx => by
      have hh := QuotientGroup.eq.mp (e i hi ⟨x,hx⟩)
      exact hh

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Bottom
