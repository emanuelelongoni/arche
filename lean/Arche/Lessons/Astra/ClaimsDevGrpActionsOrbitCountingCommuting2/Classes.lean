import Arche.Drills.Items.Commuting
import Mathlib.GroupTheory.PGroup

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingCommuting2.Classes

open Subgroup Arche.Drills.Items.Commuting

/-- Each element belongs to exactly one of the four represented classes.
Count the elements commuting with each representative. -/
def orders (G : Type*) [Group G] (n : Fin 4 → ℕ) : Prop :=
  ∃ x : Fin 4 → G, (∀ g : G, ∃! i, IsConj (x i) g) ∧
    ∀ i, Nat.card {y : G // x i * y = y * x i} = n i

theorem certificate :
    (∀ (G : Type*) [Group G], Nat.card G = 4 → orders G ![4,4,4,4]) ∧
    orders (DihedralGroup 5) ![10,5,5,2] ∧
    orders (alternatingGroup (Fin 4)) ![12,4,3,3] ∧
    ∀ (G : Type*) [Group G] [Finite G] (x : G), x ∉ center G →
      Nat.card (center G) < Nat.card (centralizer ({x} : Set G)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite G
    let _ : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) h
    let e : G ≃ Fin 4 := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
    refine ⟨e.symm, fun g => ⟨e g, isConj_iff_eq.mpr (e.symm_apply_apply g), ?_⟩, ?_⟩
    · intro j hj
      exact e.symm.injective ((isConj_iff_eq.mp hj).trans (e.symm_apply_apply g).symm)
    · intro i
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun y : G => mul_comm (e.symm i) y)), h]
      fin_cases i <;> rfl
  · refine ⟨![1, .r 1, .r 2, .sr 0], ?_, ?_⟩
    · simp only [isConj_iff, ExistsUnique]
      decide +kernel
    · intro i
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      revert i
      decide +kernel
  · obtain ⟨hc, hn⟩ := read_the_denominators.{0}.2
    let e : Equiv.Perm (Fin 4) := Fin.revPerm
    refine ⟨fun i => fromA4 (e i), ?_, ?_⟩
    · intro g
      obtain ⟨i, hi, hu⟩ := hc g
      refine ⟨e.symm i, by simpa using hi, fun j hj => e.injective ?_⟩
      rw [e.apply_symm_apply]
      exact hu _ hj
    · intro i
      rw [hn]
      fin_cases i <;> rfl
  · intro G _ _ x hx
    apply Set.Finite.card_lt_card (Set.toFinite _)
    refine ⟨center_le_centralizer _, fun h => hx (h ?_)⟩
    exact mem_centralizer_singleton_iff.mpr rfl

end Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingCommuting2.Classes
