import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! The words of `n` digits in base `q` and the elements of a field with `q ^ n` elements: the
`q`-th power moves the first digit to the end. -/

namespace Arche.Lessons.Next.N3Finite.Digits

open Finset

/-- A word `k_{n-1} … k_1 k_0` of `n` digits from `0, …, q - 1`. The digit `w i` is `k_i`, so the
first digit of the word is `w (n - 1)`. -/
abbrev Word (n q : ℕ) := Fin n → Fin q

/-- The number `k = k_{n-1} q^{n-1} + ⋯ + k_1 q + k_0`. -/
def num {n q : ℕ} (w : Word n q) : ℕ := ∑ i, (w i : ℕ) * q ^ (i : ℕ)

/-- The word `00…0` gets `0`, every other word gets `a ^ k`. -/
def elt {n q : ℕ} {K : Type*} [Field K] (a : Kˣ) (w : Word n q) : K :=
  if ∀ i, (w i : ℕ) = 0 then 0 else (a : K) ^ num w

/-- The word `k_{n-2} … k_0 k_{n-1}`: the digit in place `i` is the old digit in place `i - 1`,
counted modulo `n`. -/
def rot {n q : ℕ} [NeZero n] (w : Word n q) : Word n q := fun i => w (i - 1)

/-- `rot` spelled out: the new last digit is `k_{n-1}`, and every other digit moves one place. -/
lemma rot_spelled {m q : ℕ} (w : Word (m + 1) q) :
    rot w 0 = w (Fin.last m) ∧ ∀ i : Fin m, rot w i.succ = w i.castSucc := by
  constructor
  · exact congrArg w (sub_eq_iff_eq_add.mpr (Fin.last_add_one m).symm)
  · intro i
    refine congrArg w ?_
    rw [sub_eq_iff_eq_add]
    exact (Fin.coeSucc_eq_succ (a := i)).symm

/-- Only the word `00…0` has the number `0`. -/
lemma num_eq_zero {n q : ℕ} (w : Word n q) : num w = 0 ↔ ∀ i, (w i : ℕ) = 0 := by
  rw [num, sum_eq_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => by rw [h i, zero_mul]⟩
  have q0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact (w i).elim0)
  exact (mul_eq_zero.mp (h i (mem_univ i))).resolve_right (pow_pos q0 _).ne'

/-- Writing in base `q`: the words are the numbers below `q ^ n`. -/
lemma num_lt {n q : ℕ} (w : Word n q) : num w < q ^ n := by
  have := (finFunctionFinEquiv w).2
  rwa [finFunctionFinEquiv_apply] at this

lemma num_inj {n q : ℕ} : Function.Injective (num : Word n q → ℕ) := by
  intro v w h
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  exact h

lemma num_surj {n q k : ℕ} (hk : k < q ^ n) : ∃ w : Word n q, num w = k := by
  obtain ⟨w, hw⟩ := finFunctionFinEquiv.surjective (⟨k, hk⟩ : Fin (q ^ n))
  refine ⟨w, ?_⟩
  have := congrArg Fin.val hw
  rwa [finFunctionFinEquiv_apply] at this

/-- `q k = k_{n-1} (q ^ n - 1) + k'`, without subtraction. -/
lemma mul_num {m q : ℕ} (w : Word (m + 1) q) :
    q * num w + w (Fin.last m) = w (Fin.last m) * q ^ (m + 1) + num (rot w) := by
  have h1 : num w = (∑ i : Fin m, (w i.castSucc : ℕ) * q ^ (i : ℕ)) +
      w (Fin.last m) * q ^ m := by
    rw [num, Fin.sum_univ_castSucc]; rfl
  have h2 : num (rot w) = w (Fin.last m) +
      ∑ i : Fin m, (w i.castSucc : ℕ) * q ^ ((i : ℕ) + 1) := by
    rw [num, Fin.sum_univ_succ, (rot_spelled w).1]
    simp only [(rot_spelled w).2, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [h1, h2, mul_add, mul_sum]
  have : ∀ i : Fin m, q * ((w i.castSucc : ℕ) * q ^ (i : ℕ)) =
      (w i.castSucc : ℕ) * q ^ ((i : ℕ) + 1) := fun i => by ring
  simp only [this]
  ring

section
variable {K : Type*} [Field K] {n q : ℕ}

/-- The generator has order `q ^ n - 1`. -/
lemma order (hK : Nat.card K = q ^ n) (a : Kˣ) (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) :
    orderOf a = q ^ n - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_units, hK]

/-- Step 1. The assignment is a bijection. -/
lemma bijective [Finite K] (hK : Nat.card K = q ^ n) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) : Function.Bijective (elt a : Word n q → K) := by
  have ord := order hK a ha
  have pos : 0 < orderOf a := orderOf_pos a
  constructor
  · intro v w h
    by_cases hv : ∀ i, (v i : ℕ) = 0 <;> by_cases hw : ∀ i, (w i : ℕ) = 0
    · exact num_inj (((num_eq_zero v).mpr hv).trans ((num_eq_zero w).mpr hw).symm)
    · rw [elt, elt, ite_eq_left hv, ite_eq_right hw] at h
      exact absurd h.symm (pow_ne_zero _ a.ne_zero)
    · rw [elt, elt, ite_eq_right hv, ite_eq_left hw] at h
      exact absurd h (pow_ne_zero _ a.ne_zero)
    · rw [elt, elt, ite_eq_right hv, ite_eq_right hw] at h
      have h' : a ^ num v = a ^ num w := Units.ext (by simpa using h)
      have v1 := Nat.pos_of_ne_zero (mt (num_eq_zero v).mp hv)
      have w1 := Nat.pos_of_ne_zero (mt (num_eq_zero w).mp hw)
      have v2 := num_lt v
      have w2 := num_lt w
      -- both numbers lie between `1` and the order
      have e : a ^ (num v - 1) = a ^ (num w - 1) := by
        apply mul_right_cancel (b := a)
        rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel v1, Nat.sub_add_cancel w1, h']
      have := pow_injOn_Iio_orderOf (x := a) (Set.mem_Iio.mpr (by omega))
        (Set.mem_Iio.mpr (by omega)) e
      exact num_inj (by omega)
  · intro x
    by_cases hx : x = 0
    · have : 0 < q ^ n := by rw [← hK]; exact Nat.card_pos
      obtain ⟨w, hw⟩ := num_surj this
      exact ⟨w, by rw [elt, ite_eq_left ((num_eq_zero w).mp hw), hx]⟩
    · obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (ha (Units.mk0 x hx))
      -- the exponent may be taken between `1` and `q ^ n - 1`
      have hj' : a ^ j = Units.mk0 x hx := hj
      have small := Nat.mod_lt j pos
      by_cases h0 : j % orderOf a = 0
      · obtain ⟨w, hw⟩ := num_surj (q := q) (n := n) (k := orderOf a) (by omega)
        refine ⟨w, ?_⟩
        rw [elt, ite_eq_right (mt (num_eq_zero w).mpr (by omega)), hw, ← Units.val_pow_eq_pow_val,
          pow_orderOf_eq_one, ← pow_zero a, ← h0, pow_mod_orderOf, hj', Units.val_mk0]
      · obtain ⟨w, hw⟩ := num_surj (q := q) (n := n) (k := j % orderOf a) (by omega)
        refine ⟨w, ?_⟩
        rw [elt, ite_eq_right (mt (num_eq_zero w).mpr (by omega)), hw, ← Units.val_pow_eq_pow_val,
          pow_mod_orderOf, hj', Units.val_mk0]

/-- Step 2. The `q`-th power rotates the word. -/
lemma power [Finite K] [NeZero n] (hK : Nat.card K = q ^ n) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) (w : Word n q) : elt a w ^ q = elt a (rot w) := by
  obtain _ | m := n
  · exact absurd rfl (NeZero.ne 0)
  have q0 : q ≠ 0 := by rintro rfl; exact (w 0).elim0
  by_cases hw : ∀ i, (w i : ℕ) = 0
  · have hr : ∀ i, (rot w i : ℕ) = 0 := fun i => hw (i - 1)
    rw [elt, elt, ite_eq_left hw, ite_eq_left hr, zero_pow q0]
  · have hr : ¬ ∀ i, (rot w i : ℕ) = 0 := fun h => hw fun i => by
      have := h (i + 1)
      rwa [rot, add_sub_cancel_right] at this
    rw [elt, elt, ite_eq_right hw, ite_eq_right hr, ← pow_mul, mul_comm]
    have one : (a : K) ^ (q ^ (m + 1) - 1) = 1 := by
      rw [← order hK a ha, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have key : q * num w = (w (Fin.last m) : ℕ) * (q ^ (m + 1) - 1) + num (rot w) := by
      have h := mul_num w
      have : 1 ≤ q ^ (m + 1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ q0)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le this
      rw [ht] at h ⊢
      rw [Nat.add_sub_cancel_left]
      linarith
    rw [key, pow_add, mul_comm (w _ : ℕ), pow_mul, one, one_pow, one_mul]

/-- The remark: the word with all digits `q - 1` belongs to `1`. -/
lemma all_top [NeZero n] [Finite K] (hK : Nat.card K = q ^ n) (hq : 1 < q) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) (w : Word n q) (hw : ∀ i, (w i : ℕ) = q - 1) :
    elt a w = 1 := by
  have h : num w = q ^ n - 1 := by
    rw [num]
    simp only [hw]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => q ^ i), mul_comm,
      Nat.geomSum_eq (by omega), Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one q n)]
  rw [elt, ite_eq_right (fun h0 => by have := h0 0; have := hw 0; omega), h, ← order hK a ha,
    ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

end

/-- Certifies `fld.power.digits.proof`. The field `K` has `q ^ n` elements, `F` is a subfield with
`q` elements, and `a` generates `Kˣ`. The assignment of elements to words is a bijection, and the
`q`-th power moves the first digit to the end. The last part is the remark. -/
theorem main {F K : Type*} [Field F] [Field K] [Finite K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) :
    Function.Bijective (elt a : Word n q → K) ∧
    (∀ (x : K) (w : Word n q), x = elt a w → x ^ q = elt a (rot w)) ∧
    ∀ w : Word n q, (∀ i, (w i : ℕ) = q - 1) → elt a w = 1 := by
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  exact ⟨bijective hK a ha, fun x w h => h ▸ power hK a ha w,
    all_top hK (hF ▸ Finite.one_lt_card) a ha⟩

end Arche.Lessons.Next.N3Finite.Digits
