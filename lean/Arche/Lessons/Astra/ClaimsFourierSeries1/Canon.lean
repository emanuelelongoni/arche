import Arche.Lessons.Astra.ClaimsFourierSeries1.Factors

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Canon
open Finset ZMod AddChar Arche.Lessons.Astra.ClaimsFourierSeries1.Factors
noncomputable section
variable {n : ℕ} [NeZero n]

def Fills (A B : Finset (ZMod n)) : Prop :=
  ∀ j : ZMod n, ∃! x : ZMod n × ZMod n, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 = j

def counts (A B : Finset (ZMod n)) (j : ZMod n) : ℂ :=
  ↑(((A ×ˢ B).filter fun x => x.1 + x.2 = j).card)

def share (A : Finset (ZMod n)) (k : ZMod n) : ℂ :=
  ∑ x ∈ A, stdAddChar (x*k)

omit [NeZero n] in
lemma counts_one (A B : Finset (ZMod n)) : Fills A B ↔ counts A B = 1 := by
  unfold Fills
  rw [funext_iff]
  apply forall_congr'
  intro j
  simp only [counts, Pi.one_apply, Nat.cast_eq_one, card_eq_one, eq_singleton_iff_unique_mem,
    mem_filter, mem_product, and_assoc, ExistsUnique]

lemma product (A B : Finset (ZMod n)) (k : ZMod n) :
    factor (counts A B) k = share A k * share B k := by
  unfold factor counts share
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, mul_one]
  simp only [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_product, add_mul, map_add_eq_mul, sum_mul]
  rw [sum_comm]

lemma flat (k : ZMod n) (hk : k ≠ 0) :
    factor (1 : ZMod n → ℂ) k = 0 := by
  have h : ∑ x, stdAddChar (k*x) = 0 := sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n hk)
  simpa only [factor, Pi.one_apply, mul_one, mul_comm k] using h

lemma dc (A : Finset (ZMod n)) : share A 0 = A.card := by
  simp [share, map_zero_eq_one]

theorem certificate (A B : Finset (ZMod n)) :
    Fills A B ↔ A.card * B.card = n ∧
      ∀ k : ZMod n, k ≠ 0 → share A k = 0 ∨ share B k = 0 := by
  rw [counts_one, ← bij.1.eq_iff]
  have z : factor (1 : ZMod n → ℂ) 0 = n := by
    simp [factor, map_zero_eq_one, ZMod.card]
  constructor
  · intro h
    constructor
    · have h0 := congrFun h 0
      rw [product, dc, dc, z] at h0
      exact_mod_cast h0
    · intro k hk
      exact mul_eq_zero.mp ((product A B k).symm.trans ((congrFun h k).trans (flat k hk)))
  · rintro ⟨h,hk⟩
    funext k
    rw [product]
    by_cases e : k = 0
    · rw [e, dc, dc, z]
      exact_mod_cast h
    · rw [flat k e]
      exact mul_eq_zero.mpr (hk k e)

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Canon
