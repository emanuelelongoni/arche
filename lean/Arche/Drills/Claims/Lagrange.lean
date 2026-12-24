import Arche.Developments.LagrangeEqualCosets.Shared
import Arche.Developments.LagrangeEqualCosets.Check02
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Drills.Claims.Lagrange

open Pointwise Arche.Developments.LagrangeEqualCosets.Shared

/-!
Certificates for claims of `docs/proposals/mastery/claims.yaml` that use the index or the theorem of
Lagrange: `index-n`, `prime-order` and `below-six`.
-/

/-- The symmetric group on three letters, with `1, 2, 3` written `0, 1, 2`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
abbrev H₀ : Subgroup S3 := Arche.Developments.LagrangeEqualCosets.Check02.H

/-- Among the `n + 1` cosets `H, gH, …, gⁿH` two are equal, and the criterion gives a power of `g` in
`H`. -/
theorem some_power {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) (pos : 0 < n)
    (index : H.index = n) (g : G) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ g ^ k ∈ H := by
  have card : Nat.card (G ⧸ H) = n := index
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  have two : ∃ i j : Fin (n + 1), i < j ∧ (↑(g ^ (i : ℕ)) : G ⧸ H) = ↑(g ^ (j : ℕ)) := by
    have : ¬ Function.Injective (fun i : Fin (n + 1) => (↑(g ^ (i : ℕ)) : G ⧸ H)) := by
      intro inj
      have := Nat.card_le_card_of_injective _ inj
      rw [card, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at this
    obtain ⟨i, j, e, ne⟩ := this
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i, j, h, e⟩
    · exact ⟨j, i, h, e.symm⟩
  obtain ⟨i, j, lt, e⟩ := two
  have lt : (i : ℕ) < j := lt
  refine ⟨j - i, by omega, by omega, ?_⟩
  have := QuotientGroup.eq.1 e
  rwa [show g ^ (j : ℕ) = g ^ (i : ℕ) * g ^ ((j : ℕ) - i) by rw [← pow_add]; congr 1; omega,
    inv_mul_cancel_left] at this

/-- The claim `index-n`. The group may be infinite. -/
theorem index_n :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (n : ℕ), 0 < n → H.index = n → ∀ g : G,
      (∃ k, 1 ≤ k ∧ k ≤ n ∧ g ^ k ∈ H) ∧ g ^ n.factorial ∈ H ∧
        g ^ ((Finset.Icc 1 n).lcm id) ∈ H) ∧
    (∀ x : S3, x ∈ H₀ ↔ x = 1 ∨ x = Equiv.swap 0 1) ∧
    H₀.index = 3 ∧ IsLeast {N : ℕ | 0 < N ∧ ∀ g : S3, g ^ N ∈ H₀} 6 := by
  have mem (x : S3) : x ∈ H₀ ↔ x = 1 ∨ x = Equiv.swap 0 1 := Iff.rfl
  refine ⟨fun G _ H n pos index g => ?_, mem, ?_, ?_, ?_⟩
  · obtain ⟨k, h1, hn, hk⟩ := some_power H n pos index g
    have mult (N : ℕ) (h : k ∣ N) : g ^ N ∈ H := by
      obtain ⟨m, rfl⟩ := h
      rw [pow_mul]
      exact H.pow_mem hk m
    exact ⟨⟨k, h1, hn, hk⟩, mult _ (Nat.dvd_factorial h1 hn),
      mult _ (Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, hn⟩))⟩
  · have two : Nat.card H₀ = 2 := by
      have : (H₀ : Set S3) = ({1, Equiv.swap 0 1} : Finset S3) := by
        ext x
        simp [mem]
      show Nat.card (H₀ : Set S3) = 2
      rw [Nat.card_coe_set_eq, this, Set.ncard_coe_finset]
      decide
    have := H₀.card_mul_index
    rw [two, Nat.card_eq_fintype_card, show Fintype.card S3 = 6 by decide] at this
    omega
  · refine ⟨by norm_num, ?_⟩
    simp only [mem]
    decide
  · rintro N ⟨pos, all⟩
    have a := all (Equiv.swap 0 2)
    have b := all (finRotate 3)
    rw [mem] at a b
    by_contra lt
    have : N < 6 := not_le.1 lt
    interval_cases N <;> revert a b <;> decide

/-- The claim `prime-order`: the powers of `g ≠ e` form a subgroup whose order divides `p`. -/
theorem prime_order (G : Type*) [Group G] (p : Nat.card G |>.Prime) (g : G) (ne : g ≠ 1) :
    ∀ x : G, ∃ k : ℕ, x = g ^ k := by
  have : Finite G := Nat.finite_of_card_ne_zero p.ne_zero
  have all : Subgroup.zpowers g = ⊤ := by
    rcases p.eq_one_or_self_of_dvd _ (Subgroup.card_subgroup_dvd_card (Subgroup.zpowers g)) with h | h
    · exact absurd (Subgroup.zpowers_eq_bot.1 (Subgroup.card_eq_one.1 h)) ne
    · exact Subgroup.eq_top_of_card_eq _ h
  intro x
  have hx : x ∈ Subgroup.zpowers g := all ▸ Subgroup.mem_top x
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 hx
  exact ⟨k, hk.symm⟩

/-- The claim `below-six`. -/
theorem below_six :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ x y : G, x * y = y * x) ∧
    Nat.card S3 = 6 ∧ ¬ ∀ x y : S3, x * y = y * x := by
  refine ⟨fun G _ _ lt x y => ?_, ?_, by decide⟩
  · have pos : 0 < Nat.card G := Nat.card_pos
    -- a group that consists of the powers of one element is commutative
    have powers (g : G) (all : ∀ x : G, ∃ k : ℕ, x = g ^ k) : x * y = y * x := by
      obtain ⟨i, rfl⟩ := all x
      obtain ⟨j, rfl⟩ := all y
      rw [← pow_add, ← pow_add, add_comm]
    have prime (p : (Nat.card G).Prime) : x * y = y * x := by
      by_cases hx : x = 1
      · rw [hx, one_mul, mul_one]
      · exact powers x (prime_order G p x hx)
    have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 := by omega
    rcases cases with h | h | h | h | h
    · have := (Nat.card_eq_one_iff_unique.1 h).1
      exact Subsingleton.elim _ _
    · exact prime (h ▸ Nat.prime_two)
    · exact prime (h ▸ Nat.prime_three)
    · by_cases four : ∃ g : G, orderOf g = 4
      · -- the powers of an element of order 4 are the whole group
        obtain ⟨g, hg⟩ := four
        have all : Subgroup.zpowers g = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg, h])
        refine powers g fun x => ?_
        have hx : x ∈ Subgroup.zpowers g := all ▸ Subgroup.mem_top x
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 hx
        exact ⟨k, hk.symm⟩
      · -- every element is its own inverse
        have own (z : G) : z⁻¹ = z := by
          have dvd : orderOf z ∣ 4 := h ▸ orderOf_dvd_natCard z
          have ne : orderOf z ≠ 4 := fun e => four ⟨z, e⟩
          have le := Nat.le_of_dvd (by norm_num) dvd
          have two : orderOf z ∣ 2 := by
            interval_cases orderOf z <;> revert dvd ne <;> decide
          have := orderOf_dvd_iff_pow_eq_one.1 two
          rw [pow_two] at this
          exact inv_eq_of_mul_eq_one_left this
        calc x * y = (x * y)⁻¹ := (own _).symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [own, own]
    · exact prime (h ▸ Nat.prime_five)
  · rw [Nat.card_eq_fintype_card]
    decide

end Arche.Drills.Claims.Lagrange
