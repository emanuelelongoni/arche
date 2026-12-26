import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsValues
import Arche.Drills.Items.BackInside

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsBack
open Equiv MulAction Arche.Lessons.InverseGalois.Resolvent
open Arche.Lessons.Astra.LevelsAboveTreatises.GroupsValues
open scoped Pointwise
noncomputable section

def point (i : Fin 4) : Subgroup G := stabilizer G i ⊓ alternatingGroup (Fin 4)
def block (i : Fin 3) : Subgroup G := (stabilizer (Perm (Fin 3)) i).comap toThree

theorem pointMoves (g : G) (i : Fin 4) : MulAut.conj g • point i = point (g i) := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]
  simp only [point, Subgroup.mem_inf, mem_stabilizer_iff, Perm.smul_def, Perm.mul_apply,
    Perm.inv_eq_iff_eq, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv]
  rw [mul_comm (Perm.sign g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  simp [eq_comm]

theorem blockMoves (g : G) (i : Fin 3) :
    MulAut.conj g • block i = block (toThree g i) := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]
  simp only [block, Subgroup.mem_comap, mem_stabilizer_iff, Perm.smul_def, map_mul, map_inv,
    Perm.mul_apply, Perm.inv_eq_iff_eq]

theorem valueStabilizer (i : Fin 3) (g : G) :
    g ∈ block i ↔ (fun x => value i (x ∘ g)) = value i := by
  rw [moves, distinct.eq_iff]
  rfl

set_option maxRecDepth 100000 in
theorem pointSize (i : Fin 4) : Nat.card (point i) = 3 := by
  change Nat.card {g : G // g i = i ∧ g.sign = 1} = 3
  rw [Nat.card_eq_fintype_card]
  revert i
  decide +kernel

theorem blockSize (i : Fin 3) : Nat.card (block i) = 8 := by
  have h := eight i i
  simp_rw [moves, distinct.eq_iff] at h
  exact h

set_option maxRecDepth 100000 in
theorem pointUnique : Function.Injective point := by
  have e : ∀ i j : Fin 4, i ≠ j → ∃ g : G, g i = i ∧ g.sign = 1 ∧ g j ≠ j := by
    decide +kernel
  intro i j h
  by_contra hn
  obtain ⟨g, hi, hs, hj⟩ := e i j hn
  have hg : g ∈ point i := ⟨hi, hs⟩
  rw [h] at hg
  exact hj hg.1

theorem blockUnique : Function.Injective block := by
  intro i j h
  by_contra hn
  obtain ⟨k, hi, hj⟩ := (show ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
  obtain ⟨g, hg⟩ := toThree_onto (swap j k)
  have he : toThree g i = i := by rw [hg, swap_apply_of_ne_of_ne hn hi.symm]
  have hb : g ∈ block i := he
  rw [h] at hb
  change toThree g j = j at hb
  rw [hg, swap_apply_left] at hb
  exact hj hb

def ofSize (n : ℕ) := {H : Subgroup G // Nat.card H = n}

/-- Sylow conjugacy, stated directly for subgroups of the specified order. -/
theorem conjugate (p n : ℕ) [Fact p.Prime] (ht : n = p ^ (Nat.card G).factorization p)
    (H K : Subgroup G) (hH : Nat.card H = n) (hK : Nat.card K = n) :
    ∃ g : G, MulAut.conj g • H = K := by
  obtain ⟨g, hg⟩ := exists_smul_eq G (Sylow.ofCard H (hH.trans ht)) (Sylow.ofCard K (hK.trans ht))
  exact ⟨g, congrArg Sylow.toSubgroup hg⟩

theorem power3 : 3 = 3 ^ (Nat.card G).factorization 3 := by
  rw [card_four, Arche.Drills.Items.BackInside.powers.1, pow_one]

theorem power8 : 8 = 2 ^ (Nat.card G).factorization 2 := by
  rw [card_four, Arche.Drills.Items.BackInside.powers.2.2.2.2.2.2.1]

theorem points : Function.Bijective (fun i => (⟨point i, pointSize i⟩ : ofSize 3)) := by
  refine ⟨fun _ _ h => pointUnique (congrArg Subtype.val h), ?_⟩
  rintro ⟨H, hH⟩
  obtain ⟨g, hg⟩ := conjugate 3 3 power3 _ H (pointSize 0) hH
  rw [pointMoves] at hg
  exact ⟨g 0, Subtype.ext hg⟩

theorem blocksAll : Function.Bijective (fun i => (⟨block i, blockSize i⟩ : ofSize 8)) := by
  refine ⟨fun _ _ h => blockUnique (congrArg Subtype.val h), ?_⟩
  rintro ⟨H, hH⟩
  obtain ⟨g, hg⟩ := conjugate 2 8 power8 _ H (blockSize 0) hH
  rw [blockMoves] at hg
  exact ⟨toThree g 0, Subtype.ext hg⟩

end
end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsBack
