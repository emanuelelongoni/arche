import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Actions.CosetKernel
open MulAction
variable {G : Type*} [Group G]

abbrev K (H : Subgroup G) := (toPermHom G (G ⧸ H)).ker

lemma fixes (H : Subgroup G) (g a : G) :
    g • (a : G ⧸ H) = (a : G ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  change ((↑(g*a) : G ⧸ H) = ↑a) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

lemma allFix (H : Subgroup G) (g : G) :
    g ∈ K H ↔ ∀ a : G, g • (a : G ⧸ H) = (a : G ⧸ H) := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff, QuotientGroup.forall_mk]
  rfl

theorem largest (H : Subgroup G) :
    (K H).Normal ∧ K H ≤ H ∧
    (∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ K H) ∧ K H = H.normalCore ∧
    (K H = ⊥ ↔ ∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥) ∧
    (H.Normal → K H = H) := by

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
  -- s5
  exact ⟨s1,s2,s3,s4, ⟨fun h N hn sub => bot_unique (h ▸ s3 N hn sub),
    fun h => h _ s1 s2⟩, fun h => le_antisymm s2 (s3 H h le_rfl)⟩

theorem cycle (H : Subgroup G) :
    let same := ∀ x y : G ⧸ H, stabilizer G x = stabilizer G y
    let B := ∀ h ∈ H, ∀ a : G, h • (a : G ⧸ H) = (a : G ⧸ H)
    (H.Normal → same) ∧ (same → K H = H) ∧ (K H = H → B) ∧ (B → H.Normal) ∧
    (∀ [H.Normal], ∀ g a : G, g • (a : G ⧸ H) = (g : G ⧸ H) * ↑a) := by
  intro same B
  -- s1
  have base : stabilizer G ((1 : G) : G ⧸ H) = H := by
    ext g
    rw [mem_stabilizer_iff, fixes]
    simp
  refine ⟨?_,?_,?_,?_,fun _ _ => rfl⟩ -- s6 is quotient multiplication
  · intro hn
    have s2 : ∀ x : G ⧸ H, stabilizer G x = H := by
      rw [QuotientGroup.forall_mk]
      intro a
      ext g
      rw [mem_stabilizer_iff, fixes]
      exact ⟨fun h => by simpa [mul_assoc] using hn.conj_mem _ h a,
        fun h => by simpa using hn.conj_mem _ h a⁻¹⟩
    exact fun x y => (s2 x).trans (s2 y).symm
  · intro hd -- s3
    ext g
    rw [allFix]
    change (∀ a : G, g ∈ stabilizer G (a : G ⧸ H)) ↔ _
    simp only [fun (a : G) => (hd (a : G ⧸ H) _).trans base, forall_const]
  · intro hc h hh -- s4
    exact (allFix H h).mp (hc.symm ▸ hh)
  · intro hb -- s5
    exact ⟨fun h hh a => by simpa using (fixes H h a⁻¹).mp (hb h hh a⁻¹)⟩

end Arche.Lessons.Actions.CosetKernel
