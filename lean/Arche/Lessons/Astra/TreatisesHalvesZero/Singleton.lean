import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Singleton
open Finset

theorem zero_singleton {A : Type*} [Fintype A] [DecidableEq A] (hq : 2 ≤ Fintype.card A)
    (C : Finset (Fin 26 → A)) (hc : C.card = Fintype.card A ^ 9) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y ≤ 18 := by
  let proj (x : C) (i : Fin 8) := x.val (Fin.castLE (by decide : 8 ≤ 26) i)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt proj (by
    rw [Fintype.card_fun, Fintype.card_fin,Fintype.card_coe,hc]
    exact pow_lt_pow_right₀ (by omega) (by decide))
  refine ⟨x.val,x.property,y.val,y.property, fun h => hne (Subtype.ext h), ?_⟩
  unfold hammingDist
  refine (Finset.card_le_card (t := (univ : Finset (Fin 26)).filter (fun i => 8 ≤ i.val)) ?_).trans (by decide)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! h
  exact (mem_filter.mp hi).2 (congrFun he ⟨i.val,h⟩)

end Arche.Lessons.Astra.TreatisesHalvesZero.Singleton
