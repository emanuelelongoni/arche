import Arche.Lessons.GroupProofs.FreeWords1.PeelConjugator
import Arche.Lessons.GroupProofs.FreeCentralisers1.Shared
import TauCeti.Data.List.Commutation

/-! Commuting elements of a free group are powers of one element: the proof by words. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.CommutingByWords

open FreeGroup FreeWords1.Shared FreeWords1.PeelConjugator

variable {X : Type*}

/-- If `v c v⁻¹ = c` for a non-empty cyclically reduced word `c`, then `c` and `v` are powers of one
element, which is given by a word. -/
theorem common_word {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c)
    {v : FreeGroup X} (h : v * FreeGroup.mk c * v⁻¹ = FreeGroup.mk c) :
    ∃ (t : List (X × Bool)) (i j : ℤ), FreeGroup.mk c = FreeGroup.mk t ^ i ∧
      v = FreeGroup.mk t ^ j := by
  -- the description of the conjugators, with `d = c`
  obtain ⟨p, q, k, hpq, hqp, hv⟩ := (conjugators hc cyc cyc v).mp h
  rcases eq_or_ne p [] with rfl | hp
  · exact ⟨c, 1, k, (zpow_one _).symm, by rw [hv, ← one_eq_mk, mul_one]⟩
  rcases eq_or_ne q [] with rfl | hq
  · rw [List.append_nil] at hpq
    exact ⟨c, 1, k + 1, (zpow_one _).symm, by rw [hv, ← hpq, zpow_add_one]⟩
  -- `p q = q p` as words
  obtain ⟨t, i, j, hi, hj⟩ :=
    List.exists_eq_flatten_replicate_of_append_comm (hpq.symm.trans hqp)
  have ep : FreeGroup.mk p = FreeGroup.mk t ^ (i : ℤ) := by rw [hi, zpow_natCast, pow_mk]
  have eq : FreeGroup.mk q = FreeGroup.mk t ^ (j : ℤ) := by rw [hj, zpow_natCast, pow_mk]
  have ec : FreeGroup.mk c = FreeGroup.mk t ^ ((i : ℤ) + j) := by
    rw [hpq, ← mul_mk, ep, eq, zpow_add]
  exact ⟨t, i + j, (i + j) * k + i, ec, by rw [hv, ec, ep, ← zpow_mul, ← zpow_add]⟩

/-- `grp.free.commuting-elements.proof-a-conjugator-of-c-to-itself`. Two elements of a free group
commute iff they are powers of one element. -/
theorem commuting_elements (u v : FreeGroup X) :
    u * v = v * u ↔ ∃ (t : FreeGroup X) (i j : ℤ), u = t ^ i ∧ v = t ^ j := by
  refine Shared.commuting_of_reduced (fun c hc cyc v h => ?_) u v
  obtain ⟨t, i, j, hi, hj⟩ := common_word hc cyc h
  exact ⟨FreeGroup.mk t, i, j, hi, hj⟩

end Arche.Lessons.GroupProofs.FreeCentralisers1.CommutingByWords
