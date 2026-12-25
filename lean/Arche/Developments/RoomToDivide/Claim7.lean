import Arche.Developments.RoomToDivide.Claim4
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim7

/-!
Certificate for the claim `m7` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
problem "How many elements can a finite field have?". `Nat.card` is the number of elements of a
finite type (and 0 for an infinite one), and `n • 1` is the sum of `n` ones.
-/

open Module

/-- Part (a): count the coordinates. -/
theorem count {L : Type*} [Field L] [Finite L] (K : Subfield L) :
    Nat.card L = Nat.card K ^ finrank K L := by
  have b := finBasis K L
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

/-- Part (b): the least number `m` of ones with the sum 0 is prime, and the sums of ones are a field
with `m` elements. -/
theorem ones {L : Type*} [Field L] [Finite L] :
    ∃ m : ℕ, IsLeast {n : ℕ | 0 < n ∧ n • (1 : L) = 0} m ∧ m.Prime ∧
      ∃ K : Subfield L, (K : Set L) = Set.range (fun n : ℕ => n • (1 : L)) ∧ Nat.card K = m := by
  classical
  -- two sums of ones are equal, and their difference is 0
  have ex : ∃ n : ℕ, 0 < n ∧ n • (1 : L) = 0 := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => n • (1 : L)
    wlog lt : i < j generalizing i j
    · exact this j i hij.symm h.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    have : (j - i) • (1 : L) + i • (1 : L) = i • (1 : L) := by
      rw [← add_nsmul, Nat.sub_add_cancel lt.le]
      exact h.symm
    exact add_eq_right.mp this
  obtain ⟨m, ⟨pos, zero⟩, least⟩ : ∃ m, IsLeast {n : ℕ | 0 < n ∧ n • (1 : L) = 0} m :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  have small {k : ℕ} (hk : k < m) (h : k • (1 : L) = 0) : k = 0 := by
    by_contra hne
    exact absurd (least ⟨Nat.pos_of_ne_zero hne, h⟩) (by omega)
  -- the sums of ones form a ring
  let S : Subring L :=
    { carrier := Set.range fun n : ℕ => n • (1 : L)
      zero_mem' := ⟨0, zero_nsmul _⟩
      one_mem' := ⟨1, one_nsmul _⟩
      add_mem' := by
        rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
        exact ⟨k + l, add_nsmul _ _ _⟩
      mul_mem' := by
        rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
        exact ⟨k * l, by simp⟩
      neg_mem' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨k * (m - 1), ?_⟩
        have : (m - 1) • (1 : L) = -1 := by
          rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel pos, zero]
        simp only [mul_nsmul', this]
        simp }
  -- and, being finite, a field
  have field : IsField S := Claim4.certificate S one_ne_zero fun a b => mul_eq_zero.mp
  let K : Subfield L :=
    { S with
      inv_mem' := by
        intro x hx
        by_cases h0 : x = 0
        · rw [h0, inv_zero]
          exact S.zero_mem
        · obtain ⟨y, hy⟩ := field.mul_inv_cancel (a := ⟨x, hx⟩) fun e => h0 (congrArg Subtype.val e)
          rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)]
          exact y.2 }
  refine ⟨m, ⟨⟨pos, zero⟩, least⟩, ?_, K, rfl, ?_⟩
  · -- a factorisation of `m` would give a product 0
    refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨?_, ?_⟩
    · by_contra h
      have : m = 1 := by omega
      rw [this, one_nsmul] at zero
      exact one_ne_zero zero
    · rintro ⟨k, l, hk, hl, rfl⟩
      have : k • (1 : L) * l • (1 : L) = 0 := by rw [← zero]; simp
      rcases mul_eq_zero.mp this with h | h
      · rw [small hk h] at pos
        simp at pos
      · rw [small hl h] at pos
        simp at pos
  · -- the sums of fewer than `m` ones are different, and they are all sums of ones
    have bij : Function.Bijective
        (fun i : Fin m => (⟨(i : ℕ) • (1 : L), (i : ℕ), rfl⟩ : K)) := by
      constructor
      · intro i j hij
        have h : (i : ℕ) • (1 : L) = (j : ℕ) • (1 : L) := congrArg Subtype.val hij
        wlog le : i ≤ j generalizing i j
        · exact (this hij.symm h.symm (le_of_not_ge le)).symm
        have le' : (i : ℕ) ≤ j := le
        have : ((j : ℕ) - i) • (1 : L) + (i : ℕ) • (1 : L) = (i : ℕ) • (1 : L) := by
          rw [← add_nsmul, Nat.sub_add_cancel le', h]
        have := small (by omega) (add_eq_right.mp this)
        exact Fin.ext (by omega)
      · rintro ⟨_, n, rfl⟩
        refine ⟨⟨n % m, Nat.mod_lt _ pos⟩, Subtype.ext ?_⟩
        change (n % m) • (1 : L) = n • (1 : L)
        conv_rhs => rw [← Nat.mod_add_div n m, add_nsmul, mul_nsmul, zero, nsmul_zero, add_zero]
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_fin]

/-- The claim `m7`. -/
theorem certificate :
    -- (a) a finite field `L` with a subfield `K` of `q` elements has `q ^ [L : K]` elements
    (∀ (L : Type*) [Field L] [Finite L] (K : Subfield L),
      Nat.card L = Nat.card K ^ finrank K L) ∧
    -- no field with 8 elements has a subfield with 4 elements
    (∀ (L : Type*) [Field L], Nat.card L = 8 → ¬ ∃ K : Subfield L, Nat.card K = 4) ∧
    -- (b) in a finite field the least `m > 0` for which `m` ones have the sum 0 is prime, the sums
    -- of ones are a subfield with `m` elements, and the number of elements is a power of `m`
    (∀ (L : Type*) [Field L] [Finite L],
      ∃ m : ℕ, IsLeast {n : ℕ | 0 < n ∧ n • (1 : L) = 0} m ∧ m.Prime ∧
        (∃ K : Subfield L, (K : Set L) = Set.range (fun n : ℕ => n • (1 : L)) ∧ Nat.card K = m) ∧
        ∃ n : ℕ, Nat.card L = m ^ n) ∧
    -- no field has exactly 6 elements
    (∀ (L : Type*) [Field L], Nat.card L ≠ 6) := by
  refine ⟨fun L _ _ K => count K, ?_, ?_, ?_⟩
  · rintro L _ h8 ⟨K, h4⟩
    have : Finite L := Nat.finite_of_card_ne_zero (by omega)
    have h := count K
    rw [h8, h4] at h
    generalize finrank K L = n at h
    match n with
    | 0 | 1 => omega
    | n + 2 =>
      have := Nat.one_le_pow n 4 (by norm_num)
      rw [pow_add] at h
      omega
  · intro L _ _
    obtain ⟨m, hm, prime, K, hK, card⟩ := ones (L := L)
    exact ⟨m, hm, prime, ⟨K, hK, card⟩, finrank K L, by rw [count K, card]⟩
  · intro L _ h6
    have : Finite L := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨m, -, prime, K, -, card⟩ := ones (L := L)
    have h := count K
    rw [h6, card] at h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp
      (Nat.prime_two.dvd_of_dvd_pow (h ▸ (by norm_num : 2 ∣ 6)))
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      (Nat.prime_three.dvd_of_dvd_pow (h ▸ (by norm_num : 3 ∣ 6)))
    omega

end Arche.Developments.RoomToDivide.Claim7
