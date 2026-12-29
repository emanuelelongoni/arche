import Arche.Lessons.Astra.GrpCrystalPatterns1.Chart
import Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns3.Models

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Lattices Rows Chart
open scoped ComplexConjugate

abbrev Along : Group2 := Row.p31m.group
abbrev Across : Group2 := Row.p3m1.group

theorem point_generators (σ : Orth) (e : Admissible .hex 3 σ 0) :
    pointGroup (Full .hex 3 σ 0) = Subgroup.closure ({R 3, σ} : Set Orth) := by
  have hh := (Negative.full_point e).1
  have hc : C 3 ≤ Subgroup.closure ({R 3, σ} : Set Orth) :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  apply le_antisymm
  · intro A hA
    rcases Point.two_halves (rev_point .hex 3 σ 0) e.neg hh hA with hA | ⟨B, hB, rfl⟩
    · exact hc hA
    · exact mul_mem (hc hB) (Subgroup.subset_closure (by simp))
  · rw [Subgroup.closure_le]
    intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with he | he
    · rw [he]; exact rot_point .hex 3 σ 0
    · rw [he]; exact rev_point .hex 3 σ 0

theorem lifts (σ : Orth) (e : Admissible .hex 3 σ 0) (g : Motion) :
    g ∈ Full .hex 3 σ 0 ↔ lin g ∈ pointGroup (Full .hex 3 σ 0) ∧ g 0 ∈ L .hex := by
  have hh := (Negative.full_point e).1
  constructor
  · intro hm
    refine ⟨⟨g, hm, rfl⟩, ?_⟩
    rcases (Negative.full_iff e).mp hm with h | h
    · exact h.2
    · simpa [Cong] using h.2
  · rintro ⟨hm, hz⟩
    apply (Negative.full_iff e).mpr
    rcases Point.two_halves (rev_point .hex 3 σ 0) e.neg hh hm with hp | ⟨B, hB, hb⟩
    · exact Or.inl ⟨hp, hz⟩
    · refine Or.inr ⟨?_, by simpa [Cong] using hz⟩
      rw [hb, mul_assoc, refl_sq e.neg, mul_one]
      exact hB

theorem fixes_origin (σ : Orth) (e : Admissible .hex 3 σ 0)
    (A : Orth) (hA : A ∈ pointGroup (Full .hex 3 σ 0)) :
    ∃ g ∈ Full .hex 3 σ 0, lin g = A ∧ g 0 = 0 := by
  refine ⟨mirrorLift A 0, (lifts σ e _).mpr ⟨by simpa using hA, by simp⟩, by simp, by simp⟩

theorem point_iso (σ : Orth) (e : Admissible .hex 3 σ 0) :
    Nonempty (pointGroup (Full .hex 3 σ 0) ≃* Equiv.Perm (Fin 3)) := by
  let a : pointGroup (Full .hex 3 σ 0) := ⟨R 3, rot_point .hex 3 σ 0⟩
  let b : pointGroup (Full .hex 3 σ 0) := ⟨σ, rev_point .hex 3 σ 0⟩
  have ha : orderOf a = 3 := by
    rw [← Subgroup.orderOf_coe]
    exact ζ_order (by decide)
  have hb : orderOf b = 2 := by
    rw [← Subgroup.orderOf_coe]
    change orderOf σ = 2
    apply orderOf_eq_prime
    · simpa [pow_two] using refl_sq e.neg
    · intro he
      have hh := e.neg
      rw [he] at hh
      change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = -1 at hh
      norm_num at hh
  have hr : b * a * b⁻¹ = a⁻¹ := by
    apply Subtype.ext
    exact Negative.conjugate e.neg (R_sign 3)
  have hc : Nat.card (pointGroup (Full .hex 3 σ 0)) = 6 := (Negative.full_point e).2.2
  exact (Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared.normal_model hc a b ha hb hr).map
    (fun f => f.trans Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared.s3Dihedral.symm)

def Intertwines (F : ℂ ≃ₗ[ℝ] ℂ) (P Q : Subgroup Orth) : Prop :=
  ∀ A ∈ P, ∃ B ∈ Q, ∀ z, B (F z) = F (A z)

theorem iso_of_basis (F : ℂ ≃ₗ[ℝ] ℂ)
    (hl : ∀ z, F z ∈ L .hex ↔ z ∈ L .hex)
    (hp : Intertwines F (pointGroup Along) (pointGroup Across))
    (hq : Intertwines F.symm (pointGroup Across) (pointGroup Along)) : Iso Along Across := by
  have matchSubgroups {σ σ' : Orth} (e : Admissible .hex 3 σ 0) (e' : Admissible .hex 3 σ' 0)
      (T : ℂ ≃ₗ[ℝ] ℂ) (lattice_map : ∀ z, T z ∈ L .hex ↔ z ∈ L .hex)
      (inter : Intertwines T (pointGroup (Full .hex 3 σ 0)) (pointGroup (Full .hex 3 σ' 0))) :
      Full .hex 3 σ 0 ≤ matching T.toEquiv (Full .hex 3 σ' 0) := by
    intro g hg
    obtain ⟨hlin, hg0⟩ := (lifts σ e g).mp hg
    obtain ⟨B, hB, hT⟩ := inter (lin g) hlin
    refine ⟨mirrorLift B (T (g 0)), (lifts σ' e' _).mpr ⟨by simpa using hB, ?_⟩, ?_⟩
    · simpa using (lattice_map (g 0)).mpr hg0
    · intro z
      change mirrorLift B (T (g 0)) (T z) = T (g z)
      rw [mirror_apply, hT, Bieberbach.apply_eq g z, map_add]
      exact add_comm (T (g 0)) (T (lin g z))
  apply match_iso F.toEquiv
  · exact matchSubgroups (data .p31m) (data .p3m1) F hl hp
  · exact matchSubgroups (data .p3m1) (data .p31m) F.symm
      (fun z => by simpa using (hl (F.symm z)).symm) hq

end Arche.Lessons.Astra.GrpCrystalPatterns3.Models
