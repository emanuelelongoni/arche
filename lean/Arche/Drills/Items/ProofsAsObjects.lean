import Mathlib
import Arche.Drills.Claims.ProofsAsObjects

/-! Certificates for the drills `how-many-proofs` and `same-proof` of
`grp.cosets.index-multiplicative`.

`IsChoice H σ` says that `σ` chooses an element in each left coset of `H`, and `Phi K σ (C, D)` is
`σ(C)D`. The integers under addition are written `Multiplicative ℤ`, `Z n` is `nℤ`, and `ofAdd n` is
the integer `n`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ProofsAsObjects

open Arche.Drills.Claims.ProofsAsObjects Multiplicative

/-- `grp.cosets.index-multiplicative/how-many-proofs`: the three rows, and that different choices
give different bijections. `K = {e}` is `⊥`. -/
theorem how_many_proofs (G : Type*) [Group G] (H : Subgroup G) (hG : Nat.card G = 6)
    (hH : Nat.card H = 2) :
    Nat.card {σ : G ⧸ H → G // IsChoice H σ} = 8 ∧
    Nat.card {e : (G ⧸ H) × (H ⧸ (⊥ : Subgroup G).subgroupOf H) ≃ G ⧸ (⊥ : Subgroup G) //
      ∃ σ, IsChoice H σ ∧ ⇑e = Phi ⊥ σ} = 8 ∧
    Nat.card ((G ⧸ H) × (H ⧸ (⊥ : Subgroup G).subgroupOf H) ≃ G ⧸ (⊥ : Subgroup G)) = 720 ∧
    ∀ σ τ : G ⧸ H → G, IsChoice H σ → IsChoice H τ →
      Phi (⊥ : Subgroup G) σ = Phi ⊥ τ → σ = τ := by
  have three : Nat.card (G ⧸ H) = 3 := by
    have := H.card_mul_index
    rw [hH, hG] at this
    have this : 2 * Nat.card (G ⧸ H) = 6 := this
    omega
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  have small : Nat.card (H ⧸ (⊥ : Subgroup G).subgroupOf H) = 2 := by
    change (⊥ : Subgroup G).relIndex H = 2
    rw [Subgroup.relIndex_bot_left, hH]
  have big : Nat.card (G ⧸ (⊥ : Subgroup G)) = 6 := by
    change (⊥ : Subgroup G).index = 6
    rw [Subgroup.index_bot, hG]
  have hN : ((⊥ : Subgroup G).subgroupOf H).Normal := by
    rw [Subgroup.bot_subgroupOf]; infer_instance
  refine ⟨?_, ?_, card_equiv_six _ _ (by rw [Nat.card_prod, three, small]) big, ?_⟩
  · obtain ⟨e⟩ := card_choices H
    rw [← Nat.card_congr e, Nat.card_fun, three, hH]; norm_num
  · rw [card_bijections bot_le hN, Nat.card_fun, three, small]; norm_num
  · intro σ τ hσ hτ e
    funext C
    have := QuotientGroup.eq.mp ((Phi_eq_iff hN hσ hτ).mp e C)
    exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp this)

/-- The coset `a + nℤ`. -/
abbrev coset (a n : ℤ) : Multiplicative ℤ ⧸ Z n := QuotientGroup.mk (ofAdd a)

theorem coset_eq (a b n : ℤ) : coset a n = coset b n ↔ n ∣ -a + b := by
  rw [coset, coset, QuotientGroup.eq, mem_Z]; rfl

/-- There are two cosets of `2ℤ`: that of 0 and that of 1. -/
theorem two_cosets (C : Multiplicative ℤ ⧸ Z 2) : C = coset 0 2 ∨ C = coset 1 2 := by
  induction C using QuotientGroup.induction_on with
  | H x =>
    change coset x.toAdd 2 = _ ∨ coset x.toAdd 2 = _
    rw [coset_eq, coset_eq]
    omega

theorem one_ne_zero : coset 1 2 ≠ coset 0 2 := by
  rw [Ne, coset_eq]; omega

/-- For an even `a` there is exactly one choice with the values `a` and 1. -/
theorem choice_with (a : ℤ) (ha : 2 ∣ a) :
    ∃! σ : Multiplicative ℤ ⧸ Z 2 → Multiplicative ℤ, IsChoice (Z 2) σ ∧
      σ (coset 0 2) = ofAdd a ∧ σ (coset 1 2) = ofAdd 1 := by
  classical
  refine ⟨fun C => if C = coset 0 2 then ofAdd a else ofAdd 1,
    ⟨fun C => ?_, ite_eq_left rfl, ite_eq_right one_ne_zero⟩, ?_⟩
  · rcases two_cosets C with rfl | rfl
    · dsimp only
      rw [ite_eq_left rfl]
      change coset a 2 = coset 0 2
      rw [coset_eq]; omega
    · dsimp only
      rw [ite_eq_right one_ne_zero]
  · rintro τ ⟨-, h0, h1⟩
    funext C
    rcases two_cosets C with rfl | rfl
    · rw [h0, ite_eq_left rfl]
    · rw [h1, ite_eq_right one_ne_zero]

/-- `grp.cosets.index-multiplicative/same-proof`. The choices `0, 1` and `6, 1` and `2, 1` exist, the
first two give the same bijection, and the third gives another one. The last part is
`6 + (h + 6ℤ) = h + 6ℤ`. -/
theorem same_proof :
    (∀ a ∈ ({0, 6, 2} : Set ℤ), ∃! σ : Multiplicative ℤ ⧸ Z 2 → Multiplicative ℤ,
      IsChoice (Z 2) σ ∧ σ (coset 0 2) = ofAdd a ∧ σ (coset 1 2) = ofAdd 1) ∧
    (∀ σ τ ρ : Multiplicative ℤ ⧸ Z 2 → Multiplicative ℤ,
      IsChoice (Z 2) σ → IsChoice (Z 2) τ → IsChoice (Z 2) ρ →
      σ (coset 0 2) = ofAdd 0 → σ (coset 1 2) = ofAdd 1 →
      τ (coset 0 2) = ofAdd 6 → τ (coset 1 2) = ofAdd 1 →
      ρ (coset 0 2) = ofAdd 2 → ρ (coset 1 2) = ofAdd 1 →
      Phi (Z 6) σ = Phi (Z 6) τ ∧ Phi (Z 6) σ ≠ Phi (Z 6) ρ) ∧
    ∀ h : ℤ, coset (6 + h) 6 = coset h 6 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rintro a (rfl | rfl | rfl) <;> exact choice_with _ (by norm_num)
  · intro σ τ ρ hσ hτ hρ s0 s1 t0 t1 r0 _
    rw [Ne, Phi_eq_iff inferInstance hσ hτ, Phi_eq_iff inferInstance hσ hρ]
    constructor
    · intro C
      rcases two_cosets C with rfl | rfl
      · rw [s0, t0]
        exact (coset_eq 0 6 6).mpr (by omega)
      · rw [s1, t1]
    · intro h
      have := h (coset 0 2)
      rw [s0, r0] at this
      have := (coset_eq 0 2 6).mp this
      omega
  · rw [coset_eq]; omega

end Arche.Drills.Items.ProofsAsObjects
