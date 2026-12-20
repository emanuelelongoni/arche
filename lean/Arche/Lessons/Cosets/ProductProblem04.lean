import Mathlib

set_option autoImplicit false

open scoped Pointwise

namespace Arche.Lessons.Cosets.ProductProblem04

/-!
Certificate for `x.grp.cosets.product-of-subgroups.04.solution`.

In `ℤ` under addition, with `H = 4ℤ` and `K = 6ℤ` or `10ℤ`: the sum is found from a
Bézout-style witness `2 = 4u + cv`, the cosets of `K` in `2ℤ` are listed as `2j + K`
(`0 ≤ j < c/2`), and the intersection `H ∩ K` is the multiples of the least common multiple,
whose index in `H` is computed from the indices in `ℤ`.
-/

/-- The sum `4ℤ + cℤ` is `2ℤ` when `2 = 4u + cv` and `c` is even. -/
theorem sum_eq (c u v : ℤ) (hc : 2 ∣ c) (hw : 2 = 4 * u + c * v) :
    ((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
      ((AddSubgroup.zmultiples c : AddSubgroup ℤ) : Set ℤ) =
      ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ) := by
  obtain ⟨q, rfl⟩ := hc
  ext x
  simp only [Set.mem_add, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨2 * a + q * b, by ring⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, ⟨m * u, rfl⟩, _, ⟨m * v, rfl⟩, by
      linear_combination (-m) * hw⟩

/-- The cosets of `K = (2q)ℤ` lying in `2ℤ` are exactly the `q` cosets `2j + K`, `0 ≤ j < q`. -/
theorem cosets_card (q : ℕ) (hq : 0 < q) :
    Nat.card {C : Set ℤ | (∃ a : ℤ, C = a +ᵥ ((AddSubgroup.zmultiples ((2 * q : ℕ) : ℤ) :
        AddSubgroup ℤ) : Set ℤ)) ∧
      C ⊆ ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ)} = q := by
  set K : Set ℤ := ((AddSubgroup.zmultiples ((2 * q : ℕ) : ℤ) : AddSubgroup ℤ) : Set ℤ) with hK
  have memK : ∀ x : ℤ, x ∈ K ↔ ((2 * q : ℕ) : ℤ) ∣ x := by
    intro x
    simp only [hK, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, smul_eq_mul]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  have memC : ∀ a x : ℤ, x ∈ a +ᵥ K ↔ ((2 * q : ℕ) : ℤ) ∣ x - a := by
    intro a x
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [memK] at hy
      simpa using hy
    · intro h
      exact ⟨x - a, (memK _).2 h, by simp⟩
  let f : Fin q → {C : Set ℤ | (∃ a : ℤ, C = a +ᵥ K) ∧
      C ⊆ ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ)} :=
    fun j => ⟨(2 * (j : ℤ)) +ᵥ K, ⟨2 * (j : ℤ), rfl⟩, by
      intro x hx
      rw [memC] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, smul_eq_mul]
      exact ⟨k * q + j, by push_cast at hk; linarith⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 : (2 * (i : ℤ)) +ᵥ K = (2 * (j : ℤ)) +ᵥ K := congrArg Subtype.val hij
      have h2 : (2 * (i : ℤ)) ∈ (2 * (j : ℤ)) +ᵥ K := by
        rw [← h1, memC]; simp
      rw [memC] at h2
      obtain ⟨k, hk⟩ := h2
      have hi := i.2
      have hj := j.2
      push_cast at hk
      have hi' : (i : ℤ) < q := by exact_mod_cast hi
      have hj' : (j : ℤ) < q := by exact_mod_cast hj
      have hi0 : (0 : ℤ) ≤ i := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have : (i : ℤ) = j := by
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · nlinarith
        · subst hk0; linarith
        · nlinarith
      exact Fin.ext (by exact_mod_cast this)
    · rintro ⟨C, ⟨a, rfl⟩, hsub⟩
      have h0 : a ∈ ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ) := by
        apply hsub
        rw [memC]; simp
      simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, smul_eq_mul] at h0
      obtain ⟨m, hm⟩ := h0
      have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
      refine ⟨⟨(m % q).toNat, ?_⟩, ?_⟩
      · have := Int.emod_nonneg m hqpos.ne'
        have := Int.emod_lt_of_pos m hqpos
        omega
      · apply Subtype.ext
        show (2 * (((m % q).toNat : ℕ) : ℤ)) +ᵥ K = a +ᵥ K
        ext x
        rw [memC, memC]
        have hnn := Int.emod_nonneg m hqpos.ne'
        have htn : (((m % q).toNat : ℕ) : ℤ) = m % q := Int.toNat_of_nonneg hnn
        rw [htn]
        have := Int.emod_add_mul_ediv m q
        have e : x - 2 * (m % q) = (x - a) + 2 * (q * (m / q)) := by
          rw [← hm]; nlinarith [this]
        rw [e]
        push_cast
        constructor
        · intro h
          have : (2 * (q : ℤ)) ∣ 2 * (q * (m / q)) := ⟨m / q, by ring⟩
          exact (dvd_add_left this).1 h
        · intro h
          have : (2 * (q : ℤ)) ∣ 2 * (q * (m / q)) := ⟨m / q, by ring⟩
          exact dvd_add h this
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm]
  simp

/-- The intersection of `4ℤ` and `cℤ` is `dℤ` when divisibility by both is divisibility by `d`. -/
theorem inf_eq (c d : ℤ) (h : ∀ x : ℤ, (4 ∣ x ∧ c ∣ x) ↔ d ∣ x) :
    AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples c = AddSubgroup.zmultiples d := by
  ext x
  simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
  exact h x

/-- `[4ℤ : dℤ] = r` when `d = 4r`. -/
theorem relIndex_eq (r : ℕ) (hr : 0 < r) :
    (AddSubgroup.zmultiples (((4 * r : ℕ)) : ℤ)).relIndex (AddSubgroup.zmultiples (4 : ℤ)) = r := by
  have hle : AddSubgroup.zmultiples (((4 * r : ℕ)) : ℤ) ≤ AddSubgroup.zmultiples (4 : ℤ) := by
    rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨r, by push_cast; ring⟩
  have h := AddSubgroup.relIndex_mul_index hle
  rw [Int.index_zmultiples, Int.index_zmultiples] at h
  simp at h
  push_cast at h ⊢
  omega

/-- Part (a): `H = 4ℤ`, `K = 6ℤ`. -/
theorem partA :
    (((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
        ((AddSubgroup.zmultiples (6 : ℤ) : AddSubgroup ℤ) : Set ℤ) =
      ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ)) ∧
    Nat.card {C : Set ℤ | (∃ a : ℤ, C = a +ᵥ ((AddSubgroup.zmultiples (6 : ℤ) : AddSubgroup ℤ) :
        Set ℤ)) ∧ C ⊆ ((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
          ((AddSubgroup.zmultiples (6 : ℤ) : AddSubgroup ℤ) : Set ℤ)} = 3 ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (6 : ℤ) =
      AddSubgroup.zmultiples (12 : ℤ)) ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (6 : ℤ)).relIndex
      (AddSubgroup.zmultiples (4 : ℤ)) = 3 := by
  have hs := sum_eq 6 (-1) 1 (by norm_num) (by norm_num)
  have hi := inf_eq 6 12 (by intro x; omega)
  refine ⟨hs, ?_, hi, ?_⟩
  · rw [hs]
    exact cosets_card 3 (by norm_num)
  · rw [hi]
    exact relIndex_eq 3 (by norm_num)

/-- Part (b): `H = 4ℤ`, `K = 10ℤ`. -/
theorem partB :
    (((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
        ((AddSubgroup.zmultiples (10 : ℤ) : AddSubgroup ℤ) : Set ℤ) =
      ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ)) ∧
    Nat.card {C : Set ℤ | (∃ a : ℤ, C = a +ᵥ ((AddSubgroup.zmultiples (10 : ℤ) : AddSubgroup ℤ) :
        Set ℤ)) ∧ C ⊆ ((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
          ((AddSubgroup.zmultiples (10 : ℤ) : AddSubgroup ℤ) : Set ℤ)} = 5 ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ) =
      AddSubgroup.zmultiples (20 : ℤ)) ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).relIndex
      (AddSubgroup.zmultiples (4 : ℤ)) = 5 := by
  have hs := sum_eq 10 3 (-1) (by norm_num) (by norm_num)
  have hi := inf_eq 10 20 (by intro x; omega)
  refine ⟨hs, ?_, hi, ?_⟩
  · rw [hs]
    exact cosets_card 5 (by norm_num)
  · rw [hi]
    exact relIndex_eq 5 (by norm_num)

/-- The solution: both parts, with `H = 4ℤ` and `K = 6ℤ`, `10ℤ`. -/
theorem solution :
    (((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
        ((AddSubgroup.zmultiples (6 : ℤ) : AddSubgroup ℤ) : Set ℤ) =
      ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ)) ∧
    Nat.card {C : Set ℤ | (∃ a : ℤ, C = a +ᵥ ((AddSubgroup.zmultiples (6 : ℤ) : AddSubgroup ℤ) :
        Set ℤ)) ∧ C ⊆ ((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
          ((AddSubgroup.zmultiples (6 : ℤ) : AddSubgroup ℤ) : Set ℤ)} = 3 ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (6 : ℤ) =
      AddSubgroup.zmultiples (12 : ℤ)) ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (6 : ℤ)).relIndex
      (AddSubgroup.zmultiples (4 : ℤ)) = 3 ∧
    (((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
        ((AddSubgroup.zmultiples (10 : ℤ) : AddSubgroup ℤ) : Set ℤ) =
      ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ)) ∧
    Nat.card {C : Set ℤ | (∃ a : ℤ, C = a +ᵥ ((AddSubgroup.zmultiples (10 : ℤ) : AddSubgroup ℤ) :
        Set ℤ)) ∧ C ⊆ ((AddSubgroup.zmultiples (4 : ℤ) : AddSubgroup ℤ) : Set ℤ) +
          ((AddSubgroup.zmultiples (10 : ℤ) : AddSubgroup ℤ) : Set ℤ)} = 5 ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ) =
      AddSubgroup.zmultiples (20 : ℤ)) ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).relIndex
      (AddSubgroup.zmultiples (4 : ℤ)) = 5 := by
  obtain ⟨a1, a2, a3, a4⟩ := partA
  obtain ⟨b1, b2, b3, b4⟩ := partB
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩

end Arche.Lessons.Cosets.ProductProblem04
