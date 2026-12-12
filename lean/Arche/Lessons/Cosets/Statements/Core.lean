import Mathlib

namespace Arche.Lessons.Cosets.Statements.Core

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.core. -/
theorem core (H : Subgroup G) :
    H.normalCore = ⨅ g : G, H.map (MulAut.conj g).toMonoidHom ∧
      IsGreatest {N : Subgroup G | N.Normal ∧ N ≤ H} H.normalCore := by
  refine ⟨H.normalCore_eq_iInf_map_conj, ⟨inferInstance, H.normalCore_le⟩, ?_⟩
  intro N hN
  let _ : N.Normal := hN.1
  exact normal_le_normalCore.mpr hN.2

end Arche.Lessons.Cosets.Statements.Core
