import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany2.Cubes

private theorem bijective_cube (p : ℕ) [Fact p.Prime] (h : ¬ 3 ∣ p - 1) :
    Function.Bijective (fun x : ZMod p => x^3) := by
  have hc : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
    exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h).symm
  have hs : Function.Surjective (fun x : ZMod p => x^3) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨y, hy⟩ := hc.pow_left_bijective.surjective (Units.mk0 x hx)
    exact ⟨y.val, congrArg Units.val hy⟩
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

def allCubes (p : ℕ) : Prop :=
  ∀ n : ℤ, ∃ m : ℤ, (m : ZMod p)^3 = n

private theorem all_of_bijective {p : ℕ} [NeZero p]
    (h : Function.Bijective (fun x : ZMod p => x^3)) : allCubes p := by
  intro n
  obtain ⟨y, hy⟩ := h.surjective n
  exact ⟨y.val, by simpa using hy⟩

/-- All five choices, including the complete images for the two failures. -/
theorem all_third_powers :
    (∀ p : ℕ, ∀ [Fact p.Prime], ¬ 3 ∣ p - 1 →
      (∀ x : ZMod p, x^3 = 1 → x = 1) ∧
      Function.Bijective (fun x : ZMod p => x^3) ∧ allCubes p) ∧
    allCubes 5 ∧ ¬ allCubes 7 ∧ allCubes 11 ∧ ¬ allCubes 13 ∧ allCubes 17 ∧
    (∀ x : ZMod 7, (∃ y : ZMod 7, y^3 = x) ↔ x = 0 ∨ x = 1 ∨ x = 6) ∧
    (∀ x : ZMod 13, (∃ y : ZMod 13, y^3 = x) ↔
      x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 8 ∨ x = 12) := by
  have h7 : ∀ x : ZMod 7, (∃ y : ZMod 7, y^3 = x) ↔ x = 0 ∨ x = 1 ∨ x = 6 := by decide
  have h13 : ∀ x : ZMod 13, (∃ y : ZMod 13, y^3 = x) ↔
      x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 8 ∨ x = 12 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨?_, all_of_bijective (bijective_cube 5 (by decide)), ?_,
    all_of_bijective (bijective_cube 11 (by decide)), ?_,
    all_of_bijective (bijective_cube 17 (by decide)), h7, h13⟩
  · intro p hp h
    have hb := bijective_cube p h
    exact ⟨fun x hx => hb.injective (hx.trans (one_pow 3).symm), hb, all_of_bijective hb⟩
  · intro h
    obtain ⟨m, hm⟩ := h 2
    have hne : ¬ ∃ y : ZMod 7, y^3 = 2 := by decide
    exact hne ⟨m, by simpa using hm⟩
  · intro h
    obtain ⟨m, hm⟩ := h 2
    have hne : ¬ ∃ y : ZMod 13, y^3 = 2 := by decide
    exact hne ⟨m, by simpa using hm⟩

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany2.Cubes
