import Mathlib

namespace Trial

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

def KV : Subgroup V4 where
  carrier := {1, aV}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

instance : KV.Normal := inferInstance

abbrev C4 : Type := Multiplicative (ZMod 4)
def c4 : C4 := ofAdd 1
def c4sq : C4 := ofAdd 2

def K4 : Subgroup C4 where
  carrier := {1, c4sq}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

instance : K4.Normal := inferInstance

abbrev C6 : Type := Multiplicative (ZMod 6)
def k6gen : C6 := ofAdd 2

def K6 : Subgroup C6 where
  carrier := {1, ofAdd (2 : ZMod 6), ofAdd (4 : ZMod 6)}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

instance : K6.Normal := inferInstance

lemma card_KV : Nat.card KV = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_V4quot : Nat.card (V4 ⧸ KV) = 2 := by
  have hG : Nat.card V4 = 4 := IsKleinFour.card_four (G := V4)
  have hmul := KV.card_mul_index
  rw [card_KV, KV.index_eq_card] at hmul
  exact Nat.mul_left_cancel (by decide : 0 < 2) (hmul.trans hG)

lemma cyclic_of_card_two {G : Type*} [Group G] [Finite G] (h : Nat.card G = 2) : IsCyclic G := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  exact isCyclic_of_prime_card h

lemma KV_finiteCyclic : FiniteCyclic KV :=
  ⟨inferInstance, cyclic_of_card_two card_KV⟩

lemma V4quot_finiteCyclic : FiniteCyclic (V4 ⧸ KV) :=
  ⟨inferInstance, cyclic_of_card_two card_V4quot⟩

lemma not_closed_finiteCyclic : ¬ ClosedUnderExtensions FiniteCyclic := by
  intro h
  have hA := h V4 KV KV_finiteCyclic V4quot_finiteCyclic
  exact IsKleinFour.not_isCyclic (G := V4) hA.2

lemma closed_fg : ClosedUnderExtensions fun G _ => Group.FG G := by
  intro A _ K _ hK hQ
  have : IsMulFG K := hK
  have : IsMulFG (A ⧸ K) := hQ
  exact IsMulFG.of_subgroup_quotient K

lemma card_K4 : Nat.card K4 = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_C4quot : Nat.card (C4 ⧸ K4) = 2 := by
  have hG : Nat.card C4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hmul := K4.card_mul_index
  rw [card_K4, K4.index_eq_card] at hmul
  exact Nat.mul_left_cancel (by decide : 0 < 2) (hmul.trans hG)

lemma exponentTwo_of_card_two {G : Type*} [Group G] [Finite G] (h : Nat.card G = 2) :
    ExponentTwo G := by
  intro x
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx : x ^ Nat.card G = 1 := pow_card_eq_one
  simpa [h] using hx

lemma K4_exponentTwo : ExponentTwo K4 := exponentTwo_of_card_two card_K4
lemma C4quot_exponentTwo : ExponentTwo (C4 ⧸ K4) := exponentTwo_of_card_two card_C4quot

lemma c4sq_ne_one : c4sq ≠ (1 : C4) := by decide

lemma not_closed_exponentTwo : ¬ ClosedUnderExtensions ExponentTwo := by
  intro h
  have hA := h C4 K4 K4_exponentTwo C4quot_exponentTwo
  have : (c4 : C4) ^ 2 = 1 := hA c4
  exact c4sq_ne_one (by simpa [c4, c4sq, ofAdd] using this)

lemma card_K6 : Nat.card K6 = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_C6 : Nat.card C6 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_C6quot : Nat.card (C6 ⧸ K6) = 2 := by
  have hmul := K6.card_mul_index
  rw [card_K6, K6.index_eq_card, card_C6] at hmul
  exact Nat.mul_left_cancel (by decide : 0 < 3) hmul

lemma six_not_two_or_three_power : ¬ ∃ k : ℕ, 6 = 2 ^ k ∨ 6 = 3 ^ k := by
  rintro ⟨k, h⟩
  rcases h with h | h
  · have : k ≤ 3 := by
      have : 2 ^ k ≤ 6 := by omega
      interval_cases k <;> simp at h
    interval_cases k <;> simp at h
  · have : k ≤ 2 := by
      have : 3 ^ k ≤ 6 := by omega
      interval_cases k <;> simp at h
    interval_cases k <;> simp at h

lemma not_closed_twoOrThree : ¬ ClosedUnderExtensions TwoOrThreePower := by
  intro h
  have hK : TwoOrThreePower K6 := ⟨inferInstance, ⟨1, Or.inr (by rw [card_K6]; norm_num)⟩⟩
  have hQ : TwoOrThreePower (C6 ⧸ K6) := ⟨inferInstance, ⟨1, Or.inl (by rw [card_C6quot]; norm_num)⟩⟩
  have hA := h C6 K6 hK hQ
  obtain ⟨k, hk⟩ := hA.2
  rw [card_C6] at hk
  exact six_not_two_or_three_power ⟨k, hk⟩

lemma closed_finiteOdd : ClosedUnderExtensions FiniteOdd := by
  intro A _ K _ hK hQ
  have hcard : Nat.card A = Nat.card K * Nat.card (A ⧸ K) := by
    have hmul := K.card_mul_index
    rw [K.index_eq_card] at hmul
    exact hmul.symm
  refine ⟨inferInstance, ?_⟩
  rw [hcard]
  exact Odd.mul hK.2 hQ.2

lemma c4sq_eq_c4_pow : c4 ^ 2 = c4sq := by decide

theorem main :
    ¬ ClosedUnderExtensions FiniteCyclic ∧
    ClosedUnderExtensions (fun G _ => Group.FG G) ∧
    ¬ ClosedUnderExtensions ExponentTwo ∧
    ¬ ClosedUnderExtensions TwoOrThreePower ∧
    ClosedUnderExtensions FiniteOdd ∧
    ¬ IsCyclic V4 ∧
    Nat.card KV = 2 ∧ IsCyclic KV ∧ Nat.card (V4 ⧸ KV) = 2 ∧ IsCyclic (V4 ⧸ KV) ∧
    Nat.card K4 = 2 ∧ Nat.card (C4 ⧸ K4) = 2 ∧
    ExponentTwo K4 ∧ ExponentTwo (C4 ⧸ K4) ∧ c4 ^ 2 ≠ (1 : C4) ∧
    Nat.card K6 = 3 ∧ Nat.card (C6 ⧸ K6) = 2 ∧
    Nat.card C6 = 6 ∧ ¬ (∃ k : ℕ, 6 = 2 ^ k ∨ 6 = 3 ^ k) := by
  refine ⟨not_closed_finiteCyclic, closed_fg, not_closed_exponentTwo, not_closed_twoOrThree,
    closed_finiteOdd, IsKleinFour.not_isCyclic (G := V4), card_KV, KV_finiteCyclic.2, card_V4quot,
    V4quot_finiteCyclic.2, card_K4, card_C4quot, K4_exponentTwo, C4quot_exponentTwo, ?_,
    card_K6, card_C6quot, card_C6, six_not_two_or_three_power⟩
  simpa [c4sq_eq_c4_pow] using c4sq_ne_one

end Trial
