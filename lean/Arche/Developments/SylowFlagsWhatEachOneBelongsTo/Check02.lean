import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim02
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check02

open Subgroup Equiv

/-- The order of the normaliser is the order of the group divided by the number of Sylow
subgroups. -/
lemma card_normalizer {G : Type*} [Group G] [Finite G] {p n m : ℕ} [Fact p.Prime]
    (hn : Nat.card (Sylow p G) = n) (h0 : 0 < n) (hG : Nat.card G = m * n) (S : Sylow p G) :
    Nat.card (normalizer (S : Set G)) = m := by
  have h := (normalizer (S : Set G)).card_mul_index
  rw [← S.card_eq_index_normalizer, hn, hG] at h
  exact Nat.eq_of_mul_eq_mul_right h0 h

/-- The subgroup of the powers of a `3`-cycle is a Sylow `3`-subgroup of `S₄`. -/
lemma sylow_of_cycle (g : Perm (Fin 4)) (hg : orderOf g = 3) :
    ∃ S : Sylow 3 (Perm (Fin 4)), S.toSubgroup = zpowers g := by
  have h1 := (zpowers g).card_mul_index
  rw [Nat.card_zpowers, hg, Nat.card_perm, Nat.card_fin] at h1
  have h2 : (zpowers g).index = 8 := by
    have : Nat.factorial 4 = 24 := rfl
    omega
  have h3 : IsPGroup 3 (zpowers g) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  have h4 : ¬ 3 ∣ (zpowers g).index := by rw [h2]; decide
  exact ⟨h3.toSylow h4, rfl⟩

/-- `S₄` has four Sylow `3`-subgroups: their number divides `8` and is `1` modulo `3`, and the
powers of `(0 1 2)` and of `(0 1 3)` are two different ones. -/
lemma card_S4 : Nat.card (Sylow 3 (Perm (Fin 4))) = 4 := by
  have o1 : orderOf (c[0, 1, 2] : Perm (Fin 4)) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf (c[0, 1, 3] : Perm (Fin 4)) = 3 := orderOf_eq_prime (by decide) (by decide)
  obtain ⟨S, hS⟩ := sylow_of_cycle _ o1
  obtain ⟨T, hT⟩ := sylow_of_cycle _ o2
  have h8 : S.index = 8 := by
    have h1 := S.card_mul_index
    rw [hS, Nat.card_zpowers, o1, Nat.card_perm, Nat.card_fin] at h1
    have : Nat.factorial 4 = 24 := rfl
    rw [hS]
    omega
  have hd := S.card_dvd_index
  rw [h8] at hd
  have hm := card_sylow_modEq_one 3 (Perm (Fin 4))
  have hne : Nat.card (Sylow 3 (Perm (Fin 4))) ≠ 1 := by
    intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    have h1 : zpowers (c[0, 1, 3] : Perm (Fin 4)) = zpowers c[0, 1, 2] := by
      rw [← hS, ← hT, Subsingleton.elim S T]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (h1 ▸ mem_zpowers (c[0, 1, 3] : Perm (Fin 4)))
    have h2 : (c[0, 1, 2] : Perm (Fin 4)) * c[0, 1, 3] = c[0, 1, 3] * c[0, 1, 2] := by
      rw [← hk]; exact (Commute.refl _).zpow_right k
    exact absurd h2 (by decide)
  have hle := Nat.le_of_dvd (by norm_num) hd
  generalize Nat.card (Sylow 3 (Perm (Fin 4))) = n at *
  interval_cases n <;> simp_all [Nat.ModEq]

instance fact_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `S₄` has four Sylow `3`-subgroups, and the normaliser of each has order `6`. The group
`GL₂(𝔽₅)`, of order `480`, has six Sylow `5`-subgroups, one for each line through `0`, and the
normaliser of each has order `80`. -/
theorem certificate :
    (Nat.card (Sylow 3 (Perm (Fin 4))) = 4 ∧
      ∀ S : Sylow 3 (Perm (Fin 4)), Nat.card (normalizer (S : Set (Perm (Fin 4)))) = 6) ∧
    Nat.card (GL (Fin 2) (ZMod 5)) = 480 ∧
    (Nat.card (Sylow 5 (GL (Fin 2) (ZMod 5))) = 6 ∧
      ∀ S : Sylow 5 (GL (Fin 2) (ZMod 5)),
        Nat.card (normalizer (S : Set (GL (Fin 2) (ZMod 5)))) = 80) :=
  ⟨⟨card_S4, card_normalizer card_S4 (by norm_num) (by rw [Nat.card_perm, Nat.card_fin]; rfl)⟩,
    Claim02.card_GL_two, Claim02.sylow_lines.2.1,
    card_normalizer Claim02.sylow_lines.2.1 (by norm_num) Claim02.card_GL_two⟩

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check02
