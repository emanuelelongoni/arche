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

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Sieve
