import Mathlib

/-! Certificate of `x.tech.pass-through-a-characteristic-subgroup.04.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.NormalSylowOfNormal

open Equiv

theorem main :
    -- (1)-(5) Answer: no such example exists.  For every finite group `G`, prime
    -- `p`, normal subgroup `N` of `G`, and Sylow `p`-subgroup `P` of `N` that is
    -- normal in `N`: `P` is the unique Sylow `p`-subgroup of `N`, it is the only
    -- subgroup of `N` of its order, it is characteristic in `N`, and hence it is
    -- normal in `G`.
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ (N : Subgroup G), N.Normal →
      ∀ (P : Sylow p N),
        (P : Subgroup N).Normal →
          (∀ Q : Sylow p N, Q = P) ∧
          (∀ Q : Subgroup N,
            Nat.card Q = Nat.card (P : Subgroup N) → Q = P) ∧
          (P : Subgroup N).Characteristic ∧
          ((P : Subgroup N).map N.subtype).Normal) ∧
    -- (6) Comparison: without the hypothesis that `P` is normal in `N`,
    -- examples exist.  In `S₃`, with `N = ⊤`, a Sylow `2`-subgroup is not normal.
    (∃ P : Sylow 2 (⊤ : Subgroup (Equiv.Perm (Fin 3))),
      ¬ ((P : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 3)))).map
          (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype).Normal) := by
  constructor
  · intro G hG hFin p hp N hN P hPN
    haveI : Fact p.Prime := ⟨hp⟩
    have hchar : (P : Subgroup N).Characteristic :=
      Sylow.characteristic_of_normal P hPN
    refine ⟨?_, ?_, hchar, ?_⟩
    · intro Q
      haveI := Sylow.unique_of_normal P hPN
      exact Subsingleton.elim Q P
    · intro Q hcard
      have hQpg : IsPGroup p Q := by
        obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
        exact IsPGroup.of_card (hcard.trans hk)
      obtain ⟨S, hQS⟩ := hQpg.exists_le_sylow
      have hSP : S = P := by
        haveI := Sylow.unique_of_normal P hPN
        exact Subsingleton.elim S P
      rw [hSP] at hQS
      exact Subgroup.eq_of_le_of_card_ge hQS (le_of_eq hcard.symm)
    · exact ConjAct.normal_of_characteristic_of_normal
  · haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
      apply orderOf_eq_prime
      · rw [sq, Equiv.swap_mul_self]
      · decide
    have hHcard :
        Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers, hord]
    have hGcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm]
      norm_num
    have hHpg : IsPGroup 2 (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) :=
      IsPGroup.of_card (n := 1) (by rw [hHcard]; norm_num)
    have hindex : ¬ 2 ∣ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :
        Subgroup (Equiv.Perm (Fin 3))).index := by
      rw [Subgroup.index_eq_card_div, hHcard, hGcard]
      norm_num
    let Q : Sylow 2 (Equiv.Perm (Fin 3)) := hHpg.toSylow hindex
    refine ⟨Q.subtype le_top, ?_⟩
    have himg : (((Q.subtype le_top : Sylow 2 (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :
        Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 3)))).map
        (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype) =
        (Q : Subgroup (Equiv.Perm (Fin 3))) := by
      simp [Sylow.coe_subtype]
    rw [himg]
    have hQ : (Q : Subgroup (Equiv.Perm (Fin 3))) =
        Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
      simp [Q]
    rw [hQ]
    intro hN
    have hmem : (Equiv.swap (1 : Fin 3) 2) *
        Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (1 : Fin 3) 2)⁻¹ ∈
        Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
      hN.conj_mem _ (Subgroup.mem_zpowers _) _
    have hconj : (Equiv.swap (1 : Fin 3) 2) *
        Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (1 : Fin 3) 2)⁻¹ =
        Equiv.swap (0 : Fin 3) 2 := by decide
    rw [hconj] at hmem
    rw [mem_zpowers_iff_mem_range_orderOf] at hmem
    rw [hord] at hmem
    simp only [Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with ⟨k, hk, hk2⟩
    interval_cases k <;> simp at hk2
    · exact absurd hk2 (by decide)
    · exact absurd hk2 (by decide)

end Arche.Lessons.EasyPieces.NormalSylowOfNormal
