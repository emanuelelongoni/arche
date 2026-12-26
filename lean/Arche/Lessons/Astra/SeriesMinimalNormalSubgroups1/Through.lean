import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Characteristic

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Through
open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

variable {G : Type*} [Group G]

theorem through (N : Subgroup G) [Finite N] (hn : MinimalNormal N) :
    ∃ S : Subgroup N, IsSimpleGroup S ∧ ∃ k : ℕ, Nonempty (N ≃* (Fin (k+1) → S)) := by
  let : N.Normal := hn.1
  have h : Characteristic.CharSimple N := by
    refine ⟨N.nontrivial_iff_ne_bot.mpr hn.2.1, fun C hc ne => ?_⟩
    exact (Orbit.lift hn (K := C) (by infer_instance)).resolve_left ne
  obtain ⟨k,T,ht,hs,eq⟩ := Characteristic.forward h
  exact ⟨T 0,hs 0,k,⟨(multiply ht).symm.trans (MulEquiv.piCongrRight fun i => (eq i 0).some)⟩⟩

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Through
