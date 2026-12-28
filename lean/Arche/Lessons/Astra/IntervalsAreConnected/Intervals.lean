import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.IntervalsAreConnected.Intervals
noncomputable section

open Set

/-- The trace allows the empty space. The subtype carries the relative topology. -/
theorem certificate :
    (∀ s : Set ℝ, s.OrdConnected ↔ PreconnectedSpace s) ∧
    (∀ s : Set ℝ, s.OrdConnected → s.Nonempty → IsConnected s) ∧
    (∀ a b : ℝ, IsPreconnected (Ico a b) ∧ IsPreconnected (Ioc a b) ∧
      IsPreconnected (Icc a b) ∧ IsPreconnected (Ioo a b)) ∧
    (∀ a : ℝ, IsPreconnected (Ici a) ∧ IsPreconnected (Iic a) ∧
      IsPreconnected (Ioi a) ∧ IsPreconnected (Iio a) ∧ IsConnected ({a} : Set ℝ)) ∧
    IsPreconnected (∅ : Set ℝ) ∧ IsConnected (univ : Set ℝ) ∧
    IsConnected (Icc (0 : ℝ) 1) ∧ ConnectedSpace unitInterval := by
  refine ⟨fun s => isPreconnected_iff_ordConnected.symm.trans isPreconnected_iff_preconnectedSpace,
    fun _ h hne => ⟨hne,h.isPreconnected⟩, fun _ _ =>
      ⟨isPreconnected_Ico,isPreconnected_Ioc,isPreconnected_Icc,isPreconnected_Ioo⟩,
    fun _ => ⟨isPreconnected_Ici,isPreconnected_Iic,isPreconnected_Ioi,isPreconnected_Iio,
      isConnected_singleton⟩, isPreconnected_empty,isConnected_univ,isConnected_Icc zero_le_one,
    inferInstance⟩

end
end Arche.Lessons.Astra.IntervalsAreConnected.Intervals
