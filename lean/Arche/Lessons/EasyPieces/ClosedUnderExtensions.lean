import Mathlib

/-! Certificate of `x.grp.homs.simple-groups.06.solution`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.ClosedUnderExtensions

open Multiplicative

def FiniteCyclic (G : Type*) [Group G] : Prop := Finite G ∧ IsCyclic G

def ExponentTwo (G : Type*) [Group G] : Prop := ∀ x : G, x ^ 2 = 1

def TwoOrThreePower (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∃ k : ℕ, Nat.card G = 2 ^ k ∨ Nat.card G = 3 ^ k

def FiniteOdd (G : Type*) [Group G] : Prop := Finite G ∧ Odd (Nat.card G)

def ClosedUnderExtensions (P : ∀ (G : Type) [Group G], Prop) : Prop :=
  ∀ (A : Type) [Group A] (K : Subgroup A) [K.Normal],
    P K → P (A ⧸ K) → P A

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)
def aV : V4 := ofAdd (1, 0)
def KV : Subgroup V4 := .zpowers aV
instance : KV.Normal := inferInstance

abbrev C4 : Type := Multiplicative (ZMod 4)
def c4 : C4 := ofAdd 1
def K4 : Subgroup C4 := .zpowers (c4 ^ 2)
instance : K4.Normal := inferInstance

abbrev C6 : Type := Multiplicative (ZMod 6)
def k6gen : C6 := ofAdd 2
def K6 : Subgroup C6 := .zpowers k6gen
instance : K6.Normal := inferInstance

lemma aV_sq : aV ^ 2 = 1 := by
  rw [pow_two, aV, ← ofAdd_add]
  have : ((1, 0) + (1, 0) : ZMod 2 × ZMod 2) = 0 := by decide
  rw [this, ofAdd_zero]

lemma aV_ne_one : aV ≠ 1 := by
  intro h; have := congrArg toAdd h; simp [aV] at this

lemma orderOf_aV : orderOf aV = 2 := orderOf_eq_prime aV_sq aV_ne_one

lemma card_KV : Nat.card KV = 2 := by simp only [KV, Nat.card_zpowers, orderOf_aV]

lemma card_V4 : Nat.card V4 = 4 := IsKleinFour.card_four (G := V4)

lemma card_V4quot : Nat.card (V4 ⧸ KV) = 2 := by
  have hmul := KV.card_mul_index
  rw [card_KV, KV.index_eq_card, card_V4] at hmul
  exact Nat.mul_left_cancel (by decide : 0 < 2) hmul

lemma cyclic_of_card_two {G : Type*} [Group G] [Finite G] (h : Nat.card G = 2) : IsCyclic G := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  exact isCyclic_of_prime_card h

lemma KV_finiteCyclic : FiniteCyclic KV :=
  ⟨inferInstance, cyclic_of_card_two card_KV⟩

lemma V4quot_finiteCyclic : FiniteCyclic (V4 ⧸ KV) :=
  ⟨inferInstance, cyclic_of_card_two card_V4quot⟩

lemma not_closed_finiteCyclic : ¬ ClosedUnderExtensions FiniteCyclic := by
  intro h
  exact IsKleinFour.not_isCyclic (G := V4) (h V4 KV KV_finiteCyclic V4quot_finiteCyclic).2

lemma closed_fg : ClosedUnderExtensions fun G _ => Group.FG G := by
  intro A _ K _ hK hQ
  have : IsMulFG K := hK
  have : IsMulFG (A ⧸ K) := hQ
  exact IsMulFG.of_subgroup_quotient K

lemma c4sq_eq : c4 ^ 2 = ofAdd (2 : ZMod 4) := by
  rw [pow_two, c4, ← ofAdd_add]; rfl

lemma c4sq_sq : (c4 ^ 2) ^ 2 = 1 := by
  rw [c4sq_eq, pow_two, ← ofAdd_add]
  have : ((2 : ZMod 4) + 2) = 0 := by decide
  rw [this, ofAdd_zero]

lemma c4sq_ne_one : c4 ^ 2 ≠ (1 : C4) := by
  rw [c4sq_eq]; intro h
  have : (2 : ZMod 4) = 0 := (toAdd_eq_zero.mpr h)
  exact absurd this (by decide)

lemma orderOf_c4sq : orderOf (c4 ^ 2) = 2 := orderOf_eq_prime c4sq_sq c4sq_ne_one

lemma card_K4 : Nat.card K4 = 2 := by simp only [K4, Nat.card_zpowers, orderOf_c4sq]

lemma card_C4 : Nat.card C4 = 4 := by rw [Nat.card_eq_fintype_card]; decide

lemma card_C4quot : Nat.card (C4 ⧸ K4) = 2 := by
  have hmul := K4.card_mul_index
  rw [card_K4, K4.index_eq_card, card_C4] at hmul
  exact Nat.mul_left_cancel (by decide : 0 < 2) hmul

lemma exponentTwo_of_card_two {G : Type*} [Group G] [Finite G] (h : Nat.card G = 2) :
    ExponentTwo G := by
  intro x
  have hx : x ^ Nat.card G = 1 := pow_card_eq_one'
  simpa [h] using hx

lemma K4_exponentTwo : ExponentTwo K4 := exponentTwo_of_card_two card_K4
lemma C4quot_exponentTwo : ExponentTwo (C4 ⧸ K4) := exponentTwo_of_card_two card_C4quot

lemma not_closed_exponentTwo : ¬ ClosedUnderExtensions ExponentTwo := by
  intro h
  have : (c4 : C4) ^ 2 = 1 := h C4 K4 K4_exponentTwo C4quot_exponentTwo c4
  exact c4sq_ne_one this

lemma k6_pow3 : k6gen ^ 3 = 1 := by
  rw [k6gen]
  have : (3 : ℕ) • (2 : ZMod 6) = 0 := by decide
  simpa [← ofAdd_nsmul] using congrArg ofAdd this

lemma k6_ne_one : k6gen ≠ 1 := by
  intro h
  have : (2 : ZMod 6) = 0 := by
    simpa [k6gen] using congrArg toAdd h
  exact absurd this (by decide)

lemma k6_pow2_ne : k6gen ^ 2 ≠ 1 := by
  rw [k6gen, pow_two, ← ofAdd_add]
  intro h
  have : (2 + 2 : ZMod 6) = 0 := by
    simpa using congrArg toAdd h
  exact absurd this (by decide)

lemma orderOf_k6 : orderOf k6gen = 3 := by
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨k6_pow3, fun m hm hmpos => ?_⟩
  interval_cases m
  · simpa using k6_ne_one
  · exact k6_pow2_ne

lemma card_K6 : Nat.card K6 = 3 := by simp only [K6, Nat.card_zpowers, orderOf_k6]

lemma card_C6 : Nat.card C6 = 6 := by rw [Nat.card_eq_fintype_card]; decide

lemma card_C6quot : Nat.card (C6 ⧸ K6) = 2 := by
  have hmul := K6.card_mul_index
  rw [card_K6, K6.index_eq_card, card_C6] at hmul
  exact Nat.mul_left_cancel (by decide : 0 < 3) hmul

lemma six_not_two_or_three_power : ¬ ∃ k : ℕ, 6 = 2 ^ k ∨ 6 = 3 ^ k := by
  rintro ⟨k, h | h⟩
  · have hk : k ≤ 3 := by
      have : 2 ^ k ≤ 6 := h ▸ le_rfl
      contrapose! this
      calc 6 < 16 := by decide
        _ = 2 ^ 4 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) this
    interval_cases k <;> simp at h
  · have hk : k ≤ 2 := by
      have : 3 ^ k ≤ 6 := h ▸ le_rfl
      contrapose! this
      calc 6 < 27 := by decide
        _ = 3 ^ 3 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) this
    interval_cases k <;> simp at h

lemma not_closed_twoOrThree : ¬ ClosedUnderExtensions TwoOrThreePower := by
  intro h
  have hK : TwoOrThreePower K6 := ⟨inferInstance, ⟨1, Or.inr (by rw [card_K6]; norm_num)⟩⟩
  have hQ : TwoOrThreePower (C6 ⧸ K6) := ⟨inferInstance, ⟨1, Or.inl (by rw [card_C6quot]; norm_num)⟩⟩
  obtain ⟨k, hk⟩ := (h C6 K6 hK hQ).2
  rw [card_C6] at hk
  exact six_not_two_or_three_power ⟨k, hk⟩

lemma closed_finiteOdd : ClosedUnderExtensions FiniteOdd := by
  intro A _ K _ hK hQ
  have : Finite K := hK.1
  have : Finite (A ⧸ K) := hQ.1
  have hcard : Nat.card A = Nat.card K * Nat.card (A ⧸ K) := by
    have hmul := K.card_mul_index
    rw [K.index_eq_card] at hmul
    exact hmul.symm
  have hA : Finite A :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard]
      exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne')
  refine ⟨hA, ?_⟩
  rw [hcard]
  exact Odd.mul hK.2 hQ.2

theorem main :
    ¬ ClosedUnderExtensions FiniteCyclic ∧
    ClosedUnderExtensions (fun G _ => Group.FG G) ∧
    ¬ ClosedUnderExtensions ExponentTwo ∧
    ¬ ClosedUnderExtensions TwoOrThreePower ∧
    ClosedUnderExtensions FiniteOdd ∧
    ¬ IsCyclic V4 ∧ Nat.card KV = 2 ∧ IsCyclic KV ∧
    Nat.card (V4 ⧸ KV) = 2 ∧ IsCyclic (V4 ⧸ KV) ∧
    Nat.card K4 = 2 ∧ Nat.card (C4 ⧸ K4) = 2 ∧
    ExponentTwo K4 ∧ ExponentTwo (C4 ⧸ K4) ∧ c4 ^ 2 ≠ (1 : C4) ∧
    Nat.card K6 = 3 ∧ Nat.card (C6 ⧸ K6) = 2 ∧
    Nat.card C6 = 6 ∧ ¬ (∃ k : ℕ, 6 = 2 ^ k ∨ 6 = 3 ^ k) := by
  exact ⟨not_closed_finiteCyclic, closed_fg, not_closed_exponentTwo, not_closed_twoOrThree,
    closed_finiteOdd, IsKleinFour.not_isCyclic (G := V4), card_KV, KV_finiteCyclic.2,
    card_V4quot, V4quot_finiteCyclic.2, card_K4, card_C4quot, K4_exponentTwo, C4quot_exponentTwo,
    c4sq_ne_one, card_K6, card_C6quot, card_C6, six_not_two_or_three_power⟩

end Arche.Lessons.EasyPieces.ClosedUnderExtensions
