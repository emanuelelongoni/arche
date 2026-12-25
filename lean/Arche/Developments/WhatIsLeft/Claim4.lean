import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhatIsLeft.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.symmetry.larger-base.what-is-left`, stated in the section
"Two clocks" and in the problem "One statement behind two", (a) and (b).

A coset `gM` is the set `g • (M : Set G)`, and `MN` is the set `(M : Set G) * (N : Set G)` of all
products. For an integer `x` the number `x % m` is the remainder on division by `m`.
-/

open scoped Pointwise

section Cosets
variable {G : Type*} [Group G] (M N : Subgroup G) [N.Normal]

/-- `gMN = hMN` says that `g⁻¹h` is a product `mn`. -/
theorem same_product {g h : G} :
    g • ((M : Set G) * (N : Set G)) = h • ((M : Set G) * (N : Set G)) ↔
      ∃ m ∈ M, ∃ n ∈ N, m * n = g⁻¹ * h := by
  rw [← Subgroup.mul_normal, leftCoset_eq_iff, ← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul]
  rfl

/-- A pair of cosets comes from one element exactly if the cosets of `MN` are equal. -/
theorem comes_iff (g h : G) :
    (∃ x : G, x • (M : Set G) = g • (M : Set G) ∧ x • (N : Set G) = h • (N : Set G)) ↔
      g • ((M : Set G) * (N : Set G)) = h • ((M : Set G) * (N : Set G)) := by
  rw [same_product]
  simp only [leftCoset_eq_iff]
  constructor
  · rintro ⟨x, h1, h2⟩
    exact ⟨g⁻¹ * x, by simpa using M.inv_mem h1, x⁻¹ * h, h2, by group⟩
  · rintro ⟨m, hm, n, hn, e⟩
    -- the element `gm = hn⁻¹`
    refine ⟨g * m, by simpa using hm, ?_⟩
    rwa [show (g * m)⁻¹ * h = n by rw [mul_inv_rev, mul_assoc, ← e, inv_mul_cancel_left]]

end Cosets

/-- Two integers have the same remainder exactly if the difference is a multiple. -/
theorem same_remainder (m : ℕ) (x y : ℤ) : x % m = y % m ↔ (m : ℤ) ∣ x - y :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

/-- Remainders `r` and `s` come from one integer exactly if `r - s` is a multiple of `gcd(m, n)`. -/
theorem remainders {m n r s : ℕ} (hr : r < m) (hs : s < n) :
    (∃ x : ℤ, x % m = r ∧ x % n = s) ↔ ((Nat.gcd m n : ℕ) : ℤ) ∣ (r : ℤ) - s := by
  have hr' : (r : ℤ) % m = r := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr)
  have hs' : (s : ℤ) % n = s := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hs)
  constructor
  · rintro ⟨x, h1, h2⟩
    have d1 : (m : ℤ) ∣ x - r := (same_remainder _ _ _).mp (h1.trans hr'.symm)
    have d2 : (n : ℤ) ∣ x - s := (same_remainder _ _ _).mp (h2.trans hs'.symm)
    have g1 : ((Nat.gcd m n : ℕ) : ℤ) ∣ m := by exact_mod_cast Nat.gcd_dvd_left m n
    have g2 : ((Nat.gcd m n : ℕ) : ℤ) ∣ n := by exact_mod_cast Nat.gcd_dvd_right m n
    have := Int.dvd_sub (g2.trans d2) (g1.trans d1)
    rwa [sub_sub_sub_cancel_left] at this
  · rintro ⟨k, hk⟩
    have b := Nat.gcd_eq_gcd_ab m n
    refine ⟨r - m * (Nat.gcdA m n * k), ?_, ?_⟩
    · refine Eq.trans ((same_remainder _ _ _).mpr ⟨-(Nat.gcdA m n * k), by ring⟩) hr'
    · refine Eq.trans ((same_remainder _ _ _).mpr ⟨Nat.gcdB m n * k, ?_⟩) hs'
      linear_combination hk + k * b

/-- The claim `m4`. -/
theorem certificate :
    -- `G` is a group with normal subgroups `M` and `N`
    (∀ (G : Type*) [Group G] (M N : Subgroup G), M.Normal → N.Normal →
      -- the pair `(gM, hN)` comes from one element exactly if `gMN = hMN`
      (∀ g h : G,
        (∃ x : G, x • (M : Set G) = g • (M : Set G) ∧ x • (N : Set G) = h • (N : Set G)) ↔
          g • ((M : Set G) * (N : Set G)) = h • ((M : Set G) * (N : Set G))) ∧
      -- `x` and `y` give the same pair exactly if `x⁻¹y` lies in `M ∩ N`
      ∀ x y : G, (x • (M : Set G) = y • (M : Set G) ∧ x • (N : Set G) = y • (N : Set G)) ↔
        x⁻¹ * y ∈ M ⊓ N) ∧
    -- remainders `r` modulo `m` and `s` modulo `n`
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (∀ r < m, ∀ s < n, (∃ x : ℤ, x % m = r ∧ x % n = s) ↔
        ((Nat.gcd m n : ℕ) : ℤ) ∣ (r : ℤ) - s) ∧
      -- the integer is determined exactly up to multiples of `lcm(m, n)`
      ∀ x y : ℤ, (x % m = y % m ∧ x % n = y % n) ↔ ((Nat.lcm m n : ℕ) : ℤ) ∣ x - y) ∧
    -- for 4 and 6 there are 24 pairs, and 12 of them occur
    Nat.card (Fin 4 × Fin 6) = 24 ∧
    Nat.card {p : Fin 4 × Fin 6 // ∃ x : ℤ, x % 4 = (p.1 : ℕ) ∧ x % 6 = (p.2 : ℕ)} = 12 := by
  refine ⟨fun G _ M N _ _ => ⟨comes_iff M N, fun x y => ?_⟩,
    fun m n _ _ => ⟨fun r hr s hs => remainders hr hs, fun x y => ?_⟩, ?_, ?_⟩
  · rw [leftCoset_eq_iff, leftCoset_eq_iff]
    rfl
  · rw [same_remainder, same_remainder, Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd,
      Nat.lcm_dvd_iff]
  · rw [Nat.card_eq_fintype_card]
    rfl
  · have key (p : Fin 4 × Fin 6) : (∃ x : ℤ, x % 4 = (p.1 : ℕ) ∧ x % 6 = (p.2 : ℕ)) ↔
        (2 : ℤ) ∣ ((p.1 : ℕ) : ℤ) - (p.2 : ℕ) := by
      have := remainders p.1.2 p.2.2
      exact_mod_cast this
    rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card]
    decide

end Arche.Developments.WhatIsLeft.Claim4
