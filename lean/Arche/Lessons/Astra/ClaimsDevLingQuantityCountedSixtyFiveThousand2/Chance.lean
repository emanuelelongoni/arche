import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Chance
open Finset
variable {R : Type*} [Fintype R] [DecidableEq R]
def Law (p : R → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- R ranges over possible relations and C is the conservative class.
The two counts are the given premises of the question. -/
theorem share_and_chance (C : Finset R) (all : Fintype.card R = 65536) (count : C.card = 512) :
    (∀ p : R → ℝ, Law p → (∀ x y, p x = p y) → ∑ x ∈ C, p x = 1/128) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ p : R → ℝ, Law p ∧ ∑ x ∈ C, p x = t ∧
      ∃ x y, p x ≠ p y) ∧
    (∃ L : Finset R, L.card = 1 ∧ (L ∩ C).card = 1 ∧
      128 * (L ∩ C).card ≠ L.card) := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < Cᶜ.card by rw [card_compl]; omega)
  have nb := mem_compl.mp hb
  refine ⟨?_, ?_, ⟨{a}, by simp, by simp [ha], by simp [ha]⟩⟩
  · intro p hp h
    have norm := hp.2
    have eq : p = fun _ => p a := funext fun x => h x a
    rw [eq, sum_const, card_univ, all, nsmul_eq_mul] at norm
    rw [eq, sum_const, count, nsmul_eq_mul]
    norm_num at norm ⊢
    linarith
  · intro t lo hi
    let p : R → ℝ := fun x => (if a = x then t else 0) + (if b = x then 1-t else 0)
    have total : ∑ x, p x = 1 := by simp [p, sum_add_distrib]
    refine ⟨p, ⟨fun x => ?_, total⟩, ?_, ?_⟩
    · unfold p
      split_ifs <;> linarith
    · simp [p, sum_add_distrib, ha, nb]
    · obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (C.erase a).card by rw [card_erase_of_mem ha]; omega)
      obtain ⟨ca, cc⟩ := mem_erase.mp hc
      have bc : b ≠ c := by rintro rfl; contradiction
      have zero : p c = 0 := by simp [p, Ne.symm ca, bc]
      by_contra! h
      have e : p = fun _ => 0 := funext fun x => (h x c).trans zero
      simp [e] at total
end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Chance
