import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Sieve

open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Lessons.Sylow.ConjugateAndCounted

variable {G : Type*} [Group G]

private lemma tests [Finite G] {p a m : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) : Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact ⟨(counting h hm P).2.2.2.2.2, allowed.2⟩

theorem order_eighty_four (h : Nat.card G = 84) :
    (∀ n : ℕ, (n ∣ 12 ∧ n % 7 = 1) ↔ n = 1) ∧ Nat.card (Sylow 7 G) = 1 ∧
    ∀ P : Sylow 7 G, Nat.card P = 7 ∧ P.Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have only : ∀ n : ℕ, (n ∣ 12 ∧ n % 7 = 1) ↔ n = 1 := by
    intro n
    constructor
    · rintro ⟨d,r⟩
      have := Nat.le_of_dvd (by decide : 0 < 12) d
      have key : ∀ k ∈ List.range 13, k ∣ 12 → k % 7 = 1 → k = 1 := by decide
      exact key n (List.mem_range.mpr (by omega)) d r
    · rintro rfl
      decide
  have one := (only _).mp (tests (p := 7) (a := 1) (m := 12) h (by decide))
  exact ⟨only, one, fun P => ⟨sylowCard (n := 1) (m := 12) h (by decide) P, normalOfOne one P⟩⟩

theorem order_seventy_two (h : Nat.card G = 72) :
    (∀ n : ℕ, (n ∣ 8 ∧ n % 3 = 1) ↔ n = 1 ∨ n = 4) ∧
    (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have sieve : ∀ n : ℕ, (n ∣ 8 ∧ n % 3 = 1) ↔ n = 1 ∨ n = 4 := by
    intro n
    constructor
    · rintro ⟨d,r⟩
      have := Nat.le_of_dvd (by decide : 0 < 8) d
      have key : ∀ k ∈ List.range 9, k ∣ 8 → k % 3 = 1 → k = 1 ∨ k = 4 := by decide
      exact key n (List.mem_range.mpr (by omega)) d r
    · rintro (rfl | rfl) <;> decide
  exact ⟨sieve, (sieve _).mp (tests (p := 3) (a := 2) (m := 8) h (by decide))⟩

theorem order_forty_five (h : Nat.card G = 45) (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, P.Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  suffices one : Nat.card (Sylow p G) = 1 from ⟨one, normalOfOne one⟩
  by_cases d : p ∣ 45
  · have cases : p = 3 ∨ p = 5 := by
      have key : ∀ k ∈ List.range 46, k.Prime → k ∣ 45 → k = 3 ∨ k = 5 := by decide
      exact key p (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) Fact.out d
    rcases cases with rfl | rfl
    · obtain ⟨dv,r⟩ := tests (p := 3) (a := 2) (m := 5) h (by decide)
      rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ dv with e | e <;> omega
    · obtain ⟨dv,r⟩ := tests (p := 5) (a := 1) (m := 9) h (by decide)
      have key : ∀ k ∈ List.range 10, k ∣ 9 → k % 5 = 1 → k = 1 := by decide
      exact key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) dv; omega)) dv r
  · have bot (P : Sylow p G) : P.toSubgroup = ⊥ := by
      apply Subgroup.card_eq_one.mp
      simpa using sylowCard (p := p) (n := 0) (m := 45) (by simpa using h) d P
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q => Sylow.ext ((bot P).trans (bot Q).symm)⟩,
      Sylow.nonempty⟩

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Sieve
