import Arche.Lessons.ModulesPid.Smith

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Aligned
open Module

theorem subgroup {F : Type*} [AddCommGroup F] {n : ℕ} (b : Basis (Fin n) ℤ F)
    (H : AddSubgroup F) :
    ∃ k ≤ n, Nonempty (Basis (Fin k) ℤ H) ∧ finrank ℤ H = k := by
  let N := H.toIntSubmodule
  obtain ⟨k,h,_,c,_,_⟩ := Arche.Lessons.ModulesPid.Smith.adapted b N.subtype N.subtype_injective
  exact ⟨k,h,⟨c⟩,(finrank_eq_card_basis c).trans (Fintype.card_fin k)⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Aligned
