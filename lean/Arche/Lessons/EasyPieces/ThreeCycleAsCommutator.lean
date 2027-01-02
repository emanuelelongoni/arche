import Mathlib

/-! Certificate of `m2`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open Equiv
open scoped commutatorElement

namespace Arche.Lessons.EasyPieces.ThreeCycleAsCommutator

private theorem base_identity :
    (c[0, 1, 2] : Perm (Fin 5)) =
      c[0, 1, 3] * c[0, 2, 4] * (c[0, 1, 3])⁻¹ * (c[0, 2, 4])⁻¹ := by
  decide

private theorem base_isThreeCycle :
    (c[0, 1, 2] : Perm (Fin 5)).IsThreeCycle := by
  rw [← card_supportFinset_eq_three_iff]
  decide

private theorem sigma_isThreeCycle :
    (c[0, 1, 3] : Perm (Fin 5)).IsThreeCycle := by
  rw [← card_supportFinset_eq_three_iff]
  decide

private theorem tau_isThreeCycle :
    (c[0, 2, 4] : Perm (Fin 5)).IsThreeCycle := by
  rw [← card_supportFinset_eq_three_iff]
  decide

private theorem conj_isThreeCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} (hσ : σ.IsThreeCycle) (k : Perm α) :
    (k * σ * k⁻¹).IsThreeCycle := by
  change (k * σ * k⁻¹).cycleType = {3}
  rw [Equiv.Perm.cycleType_conj]
  exact hσ.cycleType

private theorem exists_threeCycle_commutator (g : Perm (Fin 5))
    (hg : g.IsThreeCycle) :
    ∃ s t : Perm (Fin 5),
      s.IsThreeCycle ∧ t.IsThreeCycle ∧
        g = s * t * s⁻¹ * t⁻¹ := by
  have htype :
      (c[0, 1, 2] : Perm (Fin 5)).cycleType = g.cycleType := by
    rw [base_isThreeCycle.cycleType, hg.cycleType]
  obtain ⟨k, hk⟩ :=
    (isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq htype))
  let s : Perm (Fin 5) := k * c[0, 1, 3] * k⁻¹
  let t : Perm (Fin 5) := k * c[0, 2, 4] * k⁻¹
  refine ⟨s, t, ?_, ?_, ?_⟩
  · exact conj_isThreeCycle sigma_isThreeCycle k
  · exact conj_isThreeCycle tau_isThreeCycle k
  · calc
      g = k * (c[0, 1, 2] : Perm (Fin 5)) * k⁻¹ := hk.symm
      _ = k * (c[0, 1, 3] * c[0, 2, 4] *
            (c[0, 1, 3])⁻¹ * (c[0, 2, 4])⁻¹) * k⁻¹ := by
            rw [base_identity]
      _ = s * t * s⁻¹ * t⁻¹ := by
            dsimp [s, t]
            group

private theorem normal_contains_three_cycles
    (G : Subgroup (Perm (Fin 5))) (N : Subgroup G) [N.Normal]
    (hG : ∀ g : Perm (Fin 5), g.IsThreeCycle → g ∈ G)
    (hquot : IsMulCommutative (G ⧸ N))
    (g : Perm (Fin 5)) (hg : g.IsThreeCycle) :
    (⟨g, hG g hg⟩ : G) ∈ N := by
  have hcomm_le : _root_.commutator G ≤ N :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le).mp hquot
  obtain ⟨s0, t0, hs0, ht0, hg_eq⟩ := exists_threeCycle_commutator g hg
  let s : G := ⟨s0, hG s0 hs0⟩
  let t : G := ⟨t0, hG t0 ht0⟩
  have hcomm_mem : ⁅s, t⁆ ∈ _root_.commutator G := by
    apply Subgroup.commutator_mem_commutator
    · exact Subgroup.mem_top s
    · exact Subgroup.mem_top t
  have hN : ⁅s, t⁆ ∈ N := hcomm_le hcomm_mem
  have heq : (⟨g, hG g hg⟩ : G) = ⁅s, t⁆ := by
    apply Subtype.ext
    change g = s0 * t0 * s0⁻¹ * t0⁻¹
    exact hg_eq
  rw [heq]
  exact hN

theorem main :
    (c[0, 1, 2] : Perm (Fin 5)) =
        c[0, 1, 3] * c[0, 2, 4] * (c[0, 1, 3])⁻¹ * (c[0, 2, 4])⁻¹ ∧
      (∀ (G : Subgroup (Perm (Fin 5))) (N : Subgroup G) [N.Normal]
          (hG : ∀ g : Perm (Fin 5), g.IsThreeCycle → g ∈ G)
          (hquot : IsMulCommutative (G ⧸ N))
          (g : Perm (Fin 5)) (hg : g.IsThreeCycle),
        (⟨g, hG g hg⟩ : G) ∈ N) := by
  refine ⟨base_identity, ?_⟩
  intro G N hN hG hquot g hg
  exact normal_contains_three_cycles G N hG hquot g hg

end Arche.Lessons.EasyPieces.ThreeCycleAsCommutator
