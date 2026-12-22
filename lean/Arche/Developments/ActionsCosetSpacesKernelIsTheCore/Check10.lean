import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check10
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {G : Type*} [Group G]
open MulAction
abbrev K (H : Subgroup G) := (toPermHom G (G ⧸ H)).ker

lemma fixes (H : Subgroup G) (g a : G) :
    g • (a : G ⧸ H) = (a : G ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  change ((↑(g*a) : G ⧸ H) = ↑a) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

lemma allFix (H : Subgroup G) (g : G) :
    g ∈ K H ↔ ∀ a : G, g • (a : G ⧸ H) = (a : G ⧸ H) := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff, QuotientGroup.forall_mk]
  rfl

theorem certificate (H : Subgroup G) :
    (K H).Normal ∧ K H ≤ H ∧
    (∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ K H) ∧ K H = H.normalCore := by

  have s1 : (K H).Normal := inferInstance
  have s2 : K H ≤ H := by
    intro g hg
    simpa using (fixes H g 1).mp ((allFix H g).mp hg 1)
  have s3 : ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ K H := by
    intro N hn sub g hg
    apply (allFix H g).mpr
    intro a
    apply (fixes H g a).mpr
    exact sub (by simpa using hn.conj_mem g hg a⁻¹)
  have s4 : K H = H.normalCore :=
    le_antisymm (Subgroup.normal_le_normalCore.mpr s2)
      (s3 _ H.normalCore_normal H.normalCore_le)
  exact ⟨s1,s2,s3,s4⟩
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check10
