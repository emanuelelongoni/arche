import Arche.Lessons.First.W2Sequences.Ends
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Developments.TwiceOnFourHours.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.sequences.ends.twice-on-four-hours`, the problem
"Which two numbers fit?". `mul n a` is multiplication by `a` on the clock `ℤ/n`.
-/

open Arche.Lessons.First.W2Sequences.Ends

/-- `n / gcd(a, n)` hours arrive. -/
theorem card_range (n a : ℕ) (hn : 1 ≤ n) :
    Nat.card (LinearMap.range (mul n a)) = n / Nat.gcd a n := by
  have : NeZero n := ⟨by omega⟩
  have h := IsAddCyclic.card_nsmulAddMonoidHom_range (G := ZMod n) a
  rw [Nat.card_zmod, Nat.gcd_comm] at h
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
    simp [nsmul_eq_mul])

/-- `gcd(b, n)` hours die. -/
theorem card_ker (n b : ℕ) (hn : 1 ≤ n) :
    Nat.card (LinearMap.ker (mul n b)) = Nat.gcd b n := by
  have : NeZero n := ⟨by omega⟩
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod n) b
  rw [Nat.card_zmod, Nat.gcd_comm] at h
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
    simp [AddMonoidHom.mem_ker, nsmul_eq_mul])

/-- Exactness in the middle is the equation `gcd(a, n) gcd(b, n) = n`. -/
theorem exact_iff (n a b : ℕ) (hn : 1 ≤ n) :
    ExactAt (mul n a) (mul n b) ↔ Nat.gcd a n * Nat.gcd b n = n := by
  have : NeZero n := ⟨by omega⟩
  have hd := Nat.gcd_dvd_right a n
  have hr := card_range n a hn
  have hk := card_ker n b hn
  constructor
  · intro h
    unfold ExactAt at h
    rw [h, hk] at hr
    rw [hr, Nat.mul_div_cancel' hd]
  · intro h
    have e : n / Nat.gcd a n = Nat.gcd b n :=
      Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_right a hn) h.symm
    -- everything that arrives dies
    have le : (LinearMap.range (mul n a) : Set (ZMod n)) ⊆ LinearMap.ker (mul n b) := by
      rintro _ ⟨x, rfl⟩
      have hdvd : n ∣ b * a := by
        rw [Nat.mul_comm]
        conv_lhs => rw [← h]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_left b n)
      change (b : ZMod n) * ((a : ZMod n) * x) = 0
      rw [← mul_assoc, ← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 hdvd, zero_mul]
    -- and as many arrive as die
    refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le le (le_of_eq ?_) (Set.toFinite _))
    exact hk.trans (e.symm.trans hr.symm)

/-- The claim `m5`. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      Nat.card (LinearMap.range (mul n a)) = n / Nat.gcd a n ∧
      Nat.card (LinearMap.ker (mul n b)) = Nat.gcd b n ∧
      (LinearMap.range (mul n a) = LinearMap.ker (mul n b) ↔
        Nat.gcd a n * Nat.gcd b n = n) ∧
      (n = a * b → LinearMap.range (mul n a) = LinearMap.ker (mul n b))) ∧
    ((∃ a : ℕ, 1 ≤ a ∧ LinearMap.range (mul n a) = LinearMap.ker (mul n a)) ↔
      ∃ d : ℕ, n = d ^ 2) := by
  refine ⟨fun a b ha hb => ⟨card_range n a hn, card_ker n b hn, exact_iff n a b hn, ?_⟩, ?_, ?_⟩
  · rintro rfl
    refine (exact_iff _ a b hn).2 ?_
    rw [Nat.gcd_mul_right_right, Nat.gcd_mul_left_right]
  · rintro ⟨a, -, h⟩
    exact ⟨Nat.gcd a n, by rw [sq]; exact ((exact_iff n a a hn).1 h).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨d, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), (exact_iff _ d d hn).2 ?_⟩
    rw [Nat.gcd_eq_left (Dvd.intro_left d (sq d).symm), sq]

end Arche.Developments.TwiceOnFourHours.Claim5
