import Arche.Developments.AskTheIdentity.Claim1
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
answer to the problem "Matchings that one can count".

`C 3` is the group of remainders modulo `3` with addition, written as a product, and `Multiplicative.ofAdd 1`
is the remainder `1` in it. So `C 3 × C 3` is the group of pairs of the text, with `(1,0)` and `(0,1)` below.
-/

open Arche.Developments.AskTheIdentity.Claim1 (C from_cyclic)

/-- The pair `(1, 0)`. -/
def e₁ : C 3 × C 3 := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)

/-- The pair `(0, 1)`. -/
def e₂ : C 3 × C 3 := (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)

/-- The pairs `(x, y)` with `x` not neutral and `y` not a power of `x`. -/
def pairs (B : Type*) [Group B] : Set (B × B) := {p | p.1 ≠ 1 ∧ p.2 ∉ Subgroup.zpowers p.1}

/-- In `C 3` every element but `1` generates. -/
theorem generates : ∀ b : C 3, b ≠ 1 → ∃ k : Fin 3, b ^ (k : ℕ) = Multiplicative.ofAdd 1 := by decide

theorem matching (B : Type*) [Group B] (iso : Nonempty (C 3 × C 3 ≃* B)) :
    Set.BijOn (fun f : C 3 × C 3 ≃* B => (f e₁, f e₂)) Set.univ (pairs B) := by
  obtain ⟨j⟩ := iso
  have comm (x y : B) : x * y = y * x := by
    rw [← j.apply_symm_apply x, ← j.apply_symm_apply y, ← map_mul j, ← map_mul j, mul_comm]
  have cube (x : B) : x ^ 3 = 1 := by
    have : ∀ z : C 3 × C 3, z ^ 3 = 1 := by decide
    rw [← j.apply_symm_apply x, ← map_pow, this, map_one]
  refine ⟨fun f _ => ⟨fun h => ?_, ?_⟩, fun f _ g _ h => ?_, ?_⟩
  · exact absurd (f.injective (h.trans (map_one f).symm)) (by decide)
  · rintro ⟨k, hk⟩
    have hk : f e₁ ^ k = f e₂ := hk
    rw [← map_zpow] at hk
    have := congrArg Prod.snd (f.injective hk)
    have one : (e₁ ^ k).2 = 1 := one_zpow k
    rw [one] at this
    exact absurd this (by decide)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have all : ∀ z : C 3 × C 3, ∃ m n : Fin 3, z = e₁ ^ (m : ℕ) * e₂ ^ (n : ℕ) := by decide
    refine MulEquiv.ext fun z => ?_
    obtain ⟨m, n, rfl⟩ := all z
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2]
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    obtain ⟨α, -, hα⟩ := (from_cyclic 3 B).2.2 (cube x)
    obtain ⟨β, -, hβ⟩ := (from_cyclic 3 B).2.2 (cube y)
    have hα : α (Multiplicative.ofAdd 1) = x := hα
    have hβ : β (Multiplicative.ofAdd 1) = y := hβ
    have power (a : C 3) : α a ∈ Subgroup.zpowers x := by
      have : ∀ a : C 3, ∃ k : Fin 3, a = Multiplicative.ofAdd 1 ^ (k : ℕ) := by decide
      obtain ⟨k, rfl⟩ := this a
      rw [map_pow, hα]
      exact pow_mem (Subgroup.mem_zpowers x) _
    let F : C 3 × C 3 →* B := α.noncommCoprod β fun _ _ => comm _ _
    have F_apply (z : C 3 × C 3) : F z = α z.1 * β z.2 := rfl
    have inj : Function.Injective F := by
      refine (injective_iff_map_eq_one F).2 fun z hz => ?_
      obtain ⟨a, b⟩ := z
      rw [F_apply] at hz
      dsimp only at hz
      have hb : b = 1 := by
        by_contra ne
        obtain ⟨k, hk⟩ := generates b ne
        apply hy
        rw [← hβ, ← hk, map_pow, eq_inv_of_mul_eq_one_right hz]
        exact pow_mem (inv_mem (power a)) _
      subst hb
      rw [map_one, mul_one] at hz
      have ha : a = 1 := by
        by_contra ne
        obtain ⟨k, hk⟩ := generates a ne
        apply hx
        rw [← hα, ← hk, map_pow, hz, one_pow]
      rw [ha]
      rfl
    have : Finite B := .of_equiv _ j.toEquiv
    have bij : Function.Bijective F :=
      (Nat.bijective_iff_injective_and_card F).2 ⟨inj, Nat.card_congr j.toEquiv⟩
    refine ⟨MulEquiv.ofBijective F bij, trivial, Prod.ext ?_ ?_⟩
    · change α (Multiplicative.ofAdd 1) * β (1 : C 3) = x
      rw [map_one β, mul_one, hα]
    · change α (1 : C 3) * β (Multiplicative.ofAdd 1) = y
      rw [map_one α, one_mul, hβ]

/-- There are `8 · 6` such pairs in the group of pairs itself. -/
theorem card_self : Nat.card (C 3 × C 3 ≃* C 3 × C 3) = 48 := by
  have m := matching (C 3 × C 3) ⟨MulEquiv.refl _⟩
  have powers (p : (C 3 × C 3) × (C 3 × C 3)) :
      p ∈ pairs (C 3 × C 3) ↔ p.1 ≠ 1 ∧ ∀ k : Fin 3, p.2 ≠ p.1 ^ (k : ℕ) := by
    refine and_congr_right fun _ => ⟨fun h k e => h (e ▸ pow_mem (Subgroup.mem_zpowers _) _), ?_⟩
    rintro h ⟨k, hk⟩
    have cube : ∀ z : C 3 × C 3, z ^ 3 = 1 := by decide
    have hk : p.1 ^ k = p.2 := hk
    have nonneg := Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0)
    have less := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
    refine h ⟨(k % 3).toNat, by omega⟩ ?_
    rw [← hk]
    dsimp only
    rw [← zpow_natCast, Int.toNat_of_nonneg nonneg]
    conv_lhs => rw [← Int.mul_ediv_add_emod k 3, zpow_add, zpow_mul]
    have cube' : p.1 ^ (3 : ℤ) = 1 := by exact_mod_cast cube p.1
    rw [cube', one_zpow, one_mul]
  rw [← Nat.card_univ, Nat.card_congr (m.equiv _), Nat.card_congr (Equiv.subtypeEquivRight powers),
    Nat.card_eq_fintype_card]
  decide +kernel

/-- Claim `m6`, for every group `B` isomorphic to the group of pairs. -/
theorem certificate (B : Type*) [Group B] (iso : Nonempty (C 3 × C 3 ≃* B)) :
    Set.BijOn (fun f : C 3 × C 3 ≃* B => (f e₁, f e₂)) Set.univ
      {p : B × B | p.1 ≠ 1 ∧ p.2 ∉ Subgroup.zpowers p.1} ∧
    Nat.card (C 3 × C 3 ≃* B) = 48 ∧ Nat.card (B ≃* B) = 48 := by
  refine ⟨matching B iso, ?_, ?_⟩ <;> obtain ⟨j⟩ := iso <;> rw [← card_self]
  · exact Nat.card_congr
      ⟨fun f => f.trans j.symm, fun f => f.trans j, fun f => by ext; simp, fun f => by ext <;> simp⟩
  · exact Nat.card_congr
      ⟨fun f => (j.trans f).trans j.symm, fun f => (j.symm.trans f).trans j,
        fun f => by ext; simp, fun f => by ext <;> simp⟩

end Arche.Developments.WhichDoesNothing.Claim6
