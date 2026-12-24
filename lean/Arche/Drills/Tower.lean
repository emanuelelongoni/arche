import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Arche.Drills.Json

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Tower

open Arche.Drills.Json

/-!
Certificate and rows for the drill family `tower`: the cosets of `abℤ` inside a coset of `aℤ`.
-/

/-- The multiples of `m`. -/
abbrev mult (m : ℕ) : AddSubgroup ℤ := AddSubgroup.zmultiples (m : ℤ)

/-- The cosets of `K` that lie in the set `C`. -/
def cosetsIn (K : AddSubgroup ℤ) (C : Set ℤ) : Set (Set ℤ) :=
  {D | (∃ x : ℤ, D = x +ᵥ (K : Set ℤ)) ∧ D ⊆ C}

theorem mem_coset (m : ℕ) (x y : ℤ) : y ∈ x +ᵥ (mult m : Set ℤ) ↔ (m : ℤ) ∣ y - x := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff, vadd_eq_add,
    neg_add_eq_sub]

theorem coset_eq (m : ℕ) (x y : ℤ) :
    x +ᵥ (mult m : Set ℤ) = y +ᵥ (mult m : Set ℤ) ↔ (m : ℤ) ∣ y - x := by
  rw [leftAddCoset_eq_iff, Int.mem_zmultiples_iff, neg_add_eq_sub]

theorem count (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (c : ℤ) :
    (cosetsIn (mult (a * b)) (c +ᵥ (mult a : Set ℤ))).ncard = b := by
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have key : cosetsIn (mult (a * b)) (c +ᵥ (mult a : Set ℤ)) =
      (fun j : ℕ => (c + a * j) +ᵥ (mult (a * b) : Set ℤ)) '' (Finset.range b : Set ℕ) := by
    ext D
    simp only [cosetsIn, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨⟨x, rfl⟩, hD⟩
      obtain ⟨k, hk⟩ := (mem_coset a c x).1 (hD ((mem_coset _ x x).2 (by simp)))
      refine ⟨(k % b).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos k hb'
        have := Int.emod_nonneg k hb'.ne'
        omega
      · rw [coset_eq, Int.toNat_of_nonneg (Int.emod_nonneg k hb'.ne')]
        refine ⟨k / b, ?_⟩
        have e := Int.emod_add_mul_ediv k b
        push_cast
        linear_combination hk - (a : ℤ) * e
    · rintro ⟨j, -, rfl⟩
      refine ⟨⟨_, rfl⟩, fun y hy => ?_⟩
      rw [mem_coset] at hy ⊢
      have h1 : (a : ℤ) ∣ y - (c + a * j) := (by push_cast; exact dvd_mul_right _ _ :
        (a : ℤ) ∣ ((a * b : ℕ) : ℤ)).trans hy
      have h2 := dvd_add h1 (dvd_mul_right (a : ℤ) j)
      have e : y - (c + a * j) + a * j = y - c := by ring
      rwa [e] at h2
  rw [key, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h := (coset_eq _ _ _).1 h
  have e : c + a * (j : ℤ) - (c + a * (i : ℤ)) = a * ((j : ℤ) - i) := by ring
  rw [e] at h
  push_cast at h
  have h' := (mul_dvd_mul_iff_left ha').1 h
  have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; constructor <;> omega)
  omega

/-- `ℤ` is cut into `m` cosets of `mℤ`. -/
theorem count_all (m : ℕ) (hm : 0 < m) : (cosetsIn (mult m) Set.univ).ncard = m := by
  have h := count 1 m one_pos hm 0
  rw [one_mul] at h
  convert h using 3
  ext y
  rw [mem_coset]; simp

theorem infinite (m : ℕ) (hm : 0 < m) : (mult m : Set ℤ).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => k * m) ?_ ?_
  · intro x y h
    exact mul_right_cancel₀ (by exact_mod_cast hm.ne') h
  · intro k
    exact Int.mem_zmultiples_iff.2 (dvd_mul_left _ _)

theorem nested (a b : ℕ) : mult (a * b) ≤ mult a := by
  intro x hx
  rw [Int.mem_zmultiples_iff] at hx ⊢
  exact (by push_cast; exact dvd_mul_right _ _ : (a : ℤ) ∣ ((a * b : ℕ) : ℤ)).trans hx

/-- One case: `K = abℤ` in `H = aℤ`. -/
structure Row where
  a : ℕ
  b : ℕ
  ab : ℕ
  key : List ℕ

/-- `a` from 2 to 9 and `b` from 2 to 6. -/
def rows : List Row :=
  (List.range' 2 8).flatMap fun a => (List.range' 2 5).map fun b => ⟨a, b, a * b, [b, b]⟩

theorem rows_ok : ∀ r ∈ rows, 0 < r.a ∧ 0 < r.b ∧ r.ab = r.a * r.b ∧ r.key = [r.b, r.b] ∧
    r.ab / r.a = r.b := by decide +kernel

/-- Certificate of the family `tower`. For all `a, b > 0`: each coset of `aℤ` contains exactly `b`
cosets of `abℤ`, and `ℤ` is cut into `a` cosets of the one and `ab` of the other, all infinite. For
each row the key is the number in `aℤ` followed by the number in `1 + aℤ`. -/
theorem certificate :
    (∀ a b : ℕ, 0 < a → 0 < b →
      (∀ c : ℤ, (cosetsIn (mult (a * b)) (c +ᵥ (mult a : Set ℤ))).ncard = b) ∧
      (cosetsIn (mult a) Set.univ).ncard = a ∧
      (cosetsIn (mult (a * b)) Set.univ).ncard = a * b ∧
      mult (a * b) ≤ mult a ∧ (mult (a * b) : Set ℤ).Infinite ∧ (mult a : Set ℤ).Infinite) ∧
    (∀ r ∈ rows, r.ab = r.a * r.b ∧ r.ab / r.a = r.b ∧
      r.key = [(cosetsIn (mult r.ab) (mult r.a : Set ℤ)).ncard,
        (cosetsIn (mult r.ab) ((1 : ℤ) +ᵥ (mult r.a : Set ℤ))).ncard]) := by
  refine ⟨fun a b ha hb => ⟨count a b ha hb, count_all a ha, count_all _ (Nat.mul_pos ha hb),
    nested a b, infinite _ (Nat.mul_pos ha hb), infinite _ ha⟩, fun r hr => ?_⟩
  obtain ⟨ha, hb, hab, hk, hd⟩ := rows_ok r hr
  refine ⟨hab, hd, ?_⟩
  have h0 := count r.a r.b ha hb 0
  rw [zero_vadd] at h0
  rw [hk, hab, h0, count r.a r.b ha hb 1]

def Row.json (r : Row) : String :=
  rowObject s!"a{r.a}-b{r.b}" "Z" none
    [("a", toString r.a), ("b", toString r.b), ("ab", toString r.ab)]
    none (numbers r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Tower
