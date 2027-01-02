import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Cycle.Type

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Swaps

open Equiv Equiv.Perm Subgroup

variable {G : Type*} [Group G]

def conjugates (H : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom

theorem sylow_odd [Finite G] (P : Sylow 2 G) :
    Odd (conjugates P.toSubgroup).ncard := by
  have eq : conjugates P.toSubgroup = (fun Q : Sylow 2 G => Q.toSubgroup) '' Set.univ := by
    ext H
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g • P, trivial, rfl⟩
    · rintro ⟨Q, -, rfl⟩
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
      exact ⟨g, rfl⟩
  rw [eq, Set.ncard_image_of_injective _ (fun A B => Sylow.ext), Set.ncard_univ, Nat.odd_iff]
  exact card_sylow_modEq_one 2 G

abbrev S4 := Perm (Fin 4)

lemma swaps_card : {s : S4 | s.IsSwap}.ncard = 6 := by
  let S := (Finset.univ.filter fun ij : Fin 4 × Fin 4 => ij.1 ≠ ij.2).image
    (fun ij => swap ij.1 ij.2)
  have he : {s : S4 | s.IsSwap} = (S : Set S4) := by
    ext s
    simp [S, IsSwap, eq_comm]
  rw [he, Set.ncard_coe_finset]
  unfold S
  decide

lemma swap_conjugates :
    conjugates (zpowers (swap 0 1 : S4)) = zpowers '' {s : S4 | s.IsSwap} := by
  have h : (0 : Fin 4) ≠ 1 := by decide
  ext H
  constructor
  · rintro ⟨g, rfl⟩
    simp only [MonoidHom.map_zpowers]
    exact ⟨_, ⟨g 0, g 1, g.injective.ne h, by
      change g * swap 0 1 * g⁻¹ = _
      rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]⟩, rfl⟩
  · rintro ⟨s, ⟨i, j, hij, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_swap h hij)
    refine ⟨g, ?_⟩
    simp only [MonoidHom.map_zpowers]
    exact congrArg zpowers hg

lemma swap_inj : Set.InjOn zpowers {s : S4 | s.IsSwap} := by
  intro s hs t ht he
  have h : s ∈ zpowers t := he ▸ mem_zpowers s
  rw [mem_zpowers_iff_mem_range_orderOf, IsSwap.orderOf ht] at h
  simp [Finset.range_add_one] at h
  have ne : s ≠ 1 := fun e => by simpa [e] using IsSwap.orderOf hs
  grind

theorem order_two_in_s4 :
    (∀ (K : Type*) [Group K] [Finite K] (P : Sylow 2 K), Odd (conjugates P.toSubgroup).ncard) ∧
    Nat.card (zpowers (swap 0 1 : S4)) = 2 ∧
    conjugates (zpowers (swap 0 1 : S4)) = zpowers '' {s : S4 | s.IsSwap} ∧
    (conjugates (zpowers (swap 0 1 : S4))).ncard = 6 ∧
    ¬ Odd (conjugates (zpowers (swap 0 1 : S4))).ncard := by
  refine ⟨fun _ _ _ => sylow_odd, (Nat.card_zpowers _).trans (IsSwap.orderOf ⟨0, 1, by decide, rfl⟩),
    swap_conjugates, ?_⟩
  rw [swap_conjugates, (Set.ncard_image_iff (by exact Set.toFinite _)).mpr swap_inj, swaps_card, Nat.odd_iff]
  decide

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Swaps
