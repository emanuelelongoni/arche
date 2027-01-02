import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Nilpotent.CentralModuloN

open Subgroup

variable {G : Type*} [Group G]

/-- The subgroup `[H, G]` is the least one containing all `[h, g] = h⁻¹g⁻¹hg`, the commutators in the
convention of the atom. -/
theorem commutator_top_le_iff (H N : Subgroup G) :
    ⁅H, (⊤ : Subgroup G)⁆ ≤ N ↔ ∀ h ∈ H, ∀ g : G, h⁻¹ * g⁻¹ * h * g ∈ N := by
  rw [commutator_le]
  constructor
  · intro h x hx g
    simpa [commutatorElement_def] using h x⁻¹ (H.inv_mem hx) g⁻¹ (mem_top _)
  · intro h x hx g _
    simpa [commutatorElement_def] using h x⁻¹ (H.inv_mem hx) g⁻¹

variable (N : Subgroup G) [N.Normal]

/-- `xN` commutes with `gN` exactly when `[x, g] = (gx)⁻¹(xg)` lies in `N`. -/
theorem commute_iff (x g : G) :
    (x : G ⧸ N) * (g : G ⧸ N) = (g : G ⧸ N) * (x : G ⧸ N) ↔ x⁻¹ * g⁻¹ * x * g ∈ N := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq]
  rw [show (g * x)⁻¹ * (x * g) = x⁻¹ * g⁻¹ * x * g by group]

theorem coset_central_iff (x : G) :
    (x : G ⧸ N) ∈ center (G ⧸ N) ↔ ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ N := by
  rw [mem_center_iff]
  constructor
  · exact fun h g => (commute_iff N x g).1 (h g).symm
  · intro h y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ((commute_iff N x g).2 (h g)).symm

/-- Certificate for `grp.nilpotent.central-modulo-n.proof-compare-cosets`. -/
theorem centralModuloN :
    (∀ x : G, (x : G ⧸ N) ∈ center (G ⧸ N) ↔ ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ N) ∧
    ∀ H : Subgroup G,
      ((∀ h ∈ H, (h : G ⧸ N) ∈ center (G ⧸ N)) ↔ ⁅H, (⊤ : Subgroup G)⁆ ≤ N) ∧
      (N ≤ H → (H.map (QuotientGroup.mk' N) ≤ center (G ⧸ N) ↔ ⁅H, (⊤ : Subgroup G)⁆ ≤ N)) := by
  have two (H : Subgroup G) :
      (∀ h ∈ H, (h : G ⧸ N) ∈ center (G ⧸ N)) ↔ ⁅H, (⊤ : Subgroup G)⁆ ≤ N := by
    rw [commutator_top_le_iff]
    exact forall₂_congr fun h _ => coset_central_iff N h
  refine ⟨coset_central_iff N, fun H => ⟨two H, fun _ => ?_⟩⟩
  rw [← two H, map_le_iff_le_comap]
  rfl

end Arche.Lessons.Nilpotent.CentralModuloN
