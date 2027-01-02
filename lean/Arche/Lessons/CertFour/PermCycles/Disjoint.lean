import Mathlib
import Arche.Lessons.CertFour.PermCycles.Shared

namespace Arche.Lessons.CertFour.PermCycles.Disjoint

open Equiv Equiv.Perm Shared

/-- Source: grp.permutations.disjoint-permutations-commute.proof-check-pointwise. -/
theorem checkPointwise {X : Type*} (σ τ : Perm X) (h : _root_.Disjoint (supp σ) (supp τ)) :
    σ * τ = τ * σ ∧ supp (σ * τ) = supp σ ∪ supp τ := by
  have fixed {x : X} (hx : x ∈ supp σ) : τ x = x :=
    not_not.mp fun k => Set.disjoint_left.mp h hx k
  have fixed' {x : X} (hx : x ∈ supp τ) : σ x = x :=
    not_not.mp fun k => Set.disjoint_left.mp h k hx
  have caseσ {x : X} (hx : x ∈ supp σ) : (σ * τ) x = σ x ∧ (τ * σ) x = σ x :=
    ⟨congrArg σ (fixed hx), fixed (apply_mem_supp hx)⟩
  have caseτ {x : X} (hx : x ∈ supp τ) : (σ * τ) x = τ x ∧ (τ * σ) x = τ x :=
    ⟨fixed' (apply_mem_supp hx), congrArg τ (fixed' hx)⟩
  have neither {x : X} (hσ : σ x = x) (hτ : τ x = x) : (σ * τ) x = x ∧ (τ * σ) x = x :=
    ⟨(congrArg σ hτ).trans hσ, (congrArg τ hσ).trans hτ⟩
  constructor
  · ext x
    by_cases hσ : σ x = x
    · by_cases hτ : τ x = x
      · exact (neither hσ hτ).1.trans (neither hσ hτ).2.symm
      · exact (caseτ hτ).1.trans (caseτ hτ).2.symm
    · exact (caseσ hσ).1.trans (caseσ hσ).2.symm
  · ext x
    change (σ * τ) x ≠ x ↔ (σ x ≠ x ∨ τ x ≠ x)
    by_cases hσ : σ x = x
    · by_cases hτ : τ x = x
      · simp [(neither hσ hτ).1, hσ, hτ, -Perm.coe_mul]
      · rw [(caseτ hτ).1]
        exact ⟨Or.inr, fun _ => hτ⟩
    · rw [(caseσ hσ).1]
      exact ⟨Or.inl, fun _ => hσ⟩

/-- Source: grp.permutations.disjoint-permutations-commute.proof-conjugation-fixes-the-labels. -/
theorem conjugationFixesTheLabels {X : Type*} (σ τ : Perm X) (h : _root_.Disjoint (supp σ) (supp τ)) :
    σ * τ = τ * σ := by
  -- conjugation by `τ` renames the points
  have rename (x : X) : (τ * σ * τ⁻¹) (τ x) = τ (σ x) := by simp
  have same (x : X) : τ (σ x) = σ (τ x) := by
    by_cases hx : x ∈ supp σ
    · have f1 : τ x = x := not_not.mp fun k => Set.disjoint_left.mp h hx k
      have f2 : τ (σ x) = σ x :=
        not_not.mp fun k => Set.disjoint_left.mp h (apply_mem_supp hx) k
      rw [f2, f1]
    · have hτx : τ x ∉ supp σ := fun k => by
        have f : τ (τ x) = τ x := not_not.mp fun k' => Set.disjoint_left.mp h k k'
        exact hx (τ.injective f ▸ k)
      rw [not_not.mp hx, not_not.mp hτx]
  have conj : τ * σ * τ⁻¹ = σ := by
    ext y
    obtain ⟨x, rfl⟩ := τ.surjective y
    rw [rename, same]
  calc σ * τ = τ * σ * τ⁻¹ * τ := by rw [conj]
    _ = τ * σ := inv_mul_cancel_right _ _

end Arche.Lessons.CertFour.PermCycles.Disjoint
