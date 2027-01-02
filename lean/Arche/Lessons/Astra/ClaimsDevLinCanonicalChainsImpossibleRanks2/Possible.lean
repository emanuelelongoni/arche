import Arche.Lessons.Next.LinCanonical.Square

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks2.Possible
open Module LinearMap Arche.Lessons.Next.LinCanonical.Square

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

def Realizable (a b c : ℕ) : Prop :=
  ∃ N : End K V, IsNilpotent N ∧ rk N 1 = a ∧ rk N 2 = b ∧ rk N 3 = c

variable [FiniteDimensional K V]

private lemma realize (hd : finrank K V = 6) (a b c : ℕ)
    (h₁ : a ≤ 6) (h₂ : b ≤ a) (h₃ : c ≤ b)
    (h₄ : a - b ≤ 6 - a) (h₅ : b - c ≤ a - b) (h₆ : c ≤ b - c) :
    Realizable K V a b c := by
  let d (j : ℕ) := if j = 1 then 6 - a else if j = 2 then a - b else
    if j = 3 then b - c else if j = 4 then c else 0
  have mono : ∀ j, 1 ≤ j → d (j + 1) ≤ d j := by
    intro j hj
    dsimp [d]
    split_ifs <;> omega
  have total : ∑ j ∈ Finset.range 4, d (j + 1) = finrank K V := by
    norm_num [Finset.sum_range_succ, d, hd]
    omega
  obtain ⟨N, hN⟩ := exists_falls (K := K) (V := V) d mono 4
    (by intro j hj; dsimp [d]; split_ifs <;> omega) total
  have r₀ := (rk_zero N).trans hd
  have r₁ := fall_add N 0
  have r₂ := fall_add N 1
  have r₃ := fall_add N 2
  have r₄ := fall_add N 3
  rw [hN _ (by decide)] at r₁ r₂ r₃ r₄
  norm_num [d] at r₁ r₂ r₃ r₄
  have zero : rk N 4 = 0 := by omega
  exact ⟨N, ⟨4, range_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)⟩,
    by omega, by omega, by omega⟩

private lemma first_loss (hd : finrank K V = 6) {a b c : ℕ}
    (h : Realizable K V a b c) : a - b ≤ 6 - a := by
  obtain ⟨N, _, ha, hb, _⟩ := h
  have le := fall_succ_le N (j := 1) le_rfl
  change rk N 1 - rk N 2 ≤ rk N 0 - rk N 1 at le
  rwa [ha, hb, rk_zero, hd] at le

/-- A zero loss forces every later loss to vanish. -/
private lemma plateau (h : Realizable K V 4 2 2) : False := by
  obtain ⟨N, ⟨m, hm⟩, _, hb, hc⟩ := h
  have stable (i : ℕ) : rk N (3 + i) = 2 ∧ fall N (3 + i) = 0 := by
    induction i with
    | zero =>
      refine ⟨hc, ?_⟩
      change rk N 2 - rk N 3 = 0
      rw [hb, hc]
    | succ i ih =>
      have le := fall_succ_le N (j := 3 + i) (by omega)
      have add := fall_add N (3 + i)
      rw [← Nat.add_assoc]
      omega
  have z : rk N (3 + m) = 0 := by simp [rk, pow_add, hm]
  exact absurd (z.symm.trans (stable m).1) (by decide)

theorem possible_ranks (hd : finrank K V = 6) :
    Realizable K V 4 2 0 ∧ ¬ Realizable K V 4 1 0 ∧ ¬ Realizable K V 5 3 2 ∧
    Realizable K V 3 2 1 ∧ ¬ Realizable K V 4 2 2 := by
  refine ⟨?_, ?_, ?_, ?_, plateau K V⟩
  · apply realize K V hd <;> decide
  · intro h
    exact absurd (first_loss K V hd h) (by decide)
  · intro h
    exact absurd (first_loss K V hd h) (by decide)
  · apply realize K V hd <;> decide

end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks2.Possible
