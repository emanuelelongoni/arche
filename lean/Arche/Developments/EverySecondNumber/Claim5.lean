import Arche.Lessons.QuadraticForms.Formulas

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim5

open Arche.Lessons.QuadraticForms Shared

/-!
Certificate for the claim `m5` of `dev.nt.quadratic.formulas.every-second-number`, stated in the
section "The numbers that can be reached".

A place `v` is a prime or infinity, and `v.Completion` is the field of the p-adic numbers or of the
real numbers. The symbol `(a, b)` is `hilb a b`: it is 1 if `z ^ 2 = a x ^ 2 + b y ^ 2` has a solution
other than zero, and -1 otherwise.
-/

/-- The set of all `z ^ 2 - a x ^ 2` with `z` and `x` not both zero. -/
def Reached {K : Type*} [Field K] (a : K) : Set K :=
  {b | ∃ z x : K, (z, x) ≠ (0, 0) ∧ b = z ^ 2 - a * x ^ 2}

section
variable {K : Type*} [Field K] {a : K}

/-- If `a` is not a square, no number of the set is zero. -/
theorem ne_zero (sq : ¬ IsSquare a) {b : K} (h : b ∈ Reached a) : b ≠ 0 := by
  obtain ⟨z, x, ne, rfl⟩ := h
  intro e
  have hx : x ≠ 0 := by
    rintro rfl
    apply ne
    have : z = 0 := by simpa using e
    rw [this]
  exact sq ⟨z / x, by field_simp; linear_combination -e⟩

/-- The symbol `(a, b)` is 1 exactly for the numbers `b` of the set. -/
theorem symbol_iff (sq : ¬ IsSquare a) {b : K} (hb : b ≠ 0) : hilb a b = 1 ↔ b ∈ Reached a := by
  rw [swap, hilb_one, isNorm sq]
  constructor
  · rintro ⟨z, x, e⟩
    refine ⟨z, x, ?_, e⟩
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hb (by simpa using e)
  · rintro ⟨z, x, _, e⟩
    exact ⟨z, x, e⟩

/-- The set, as a subgroup of the group of all numbers other than zero. -/
def group (sq : ¬ IsSquare a) : Subgroup Kˣ where
  carrier := {b | (b : K) ∈ Reached a}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro b c hb hc
    have hbc := (b * c).ne_zero
    obtain ⟨z, x, _, hb⟩ := hb
    obtain ⟨t, s, _, hc⟩ := hc
    have e : ((b * c : Kˣ) : K) = (z * t + a * x * s) ^ 2 - a * (z * s + x * t) ^ 2 := by
      rw [Units.val_mul, hb, hc]; ring
    exact (symbol_iff sq hbc).mp (by rw [swap, hilb_one, isNorm sq]; exact ⟨_, _, e⟩)
  inv_mem' := by
    rintro b hb
    obtain ⟨z, x, _, hb⟩ := hb
    have h0 := b.ne_zero
    refine (symbol_iff sq (b⁻¹).ne_zero).mp ?_
    rw [swap, hilb_one, isNorm sq]
    refine ⟨z / b, x / b, ?_⟩
    rw [Units.val_inv_eq_inv_val]
    field_simp
    exact hb

end

/-- The subgroup has index two. -/
theorem index_two (v : Place) {a : v.Completion} (ha : a ≠ 0) (sq : ¬ IsSquare a) :
    (group sq).index = 2 := by
  have mem (b : v.Completionˣ) : b ∈ group sq ↔ hilb a (b : v.Completion) = 1 :=
    (symbol_iff sq b.ne_zero).symm
  obtain ⟨c, hc, h⟩ := Formulas.witness v ha sq
  rw [Subgroup.index_eq_two_iff]
  refine ⟨Units.mk0 c hc, fun b => ?_⟩
  have m : hilb a ((b : v.Completion) * c) = hilb a (b : v.Completion) * hilb a c := by
    rw [swap, Formulas.mul v b.ne_zero hc ha, swap (b : v.Completion), swap c]
  rw [mem, mem, Units.val_mul, Units.val_mk0, m, h]
  rcases Int.units_eq_one_or (hilb a (b : v.Completion)) with k | k <;> rw [k] <;> decide

/-- The claim `m5`. -/
theorem certificate (v : Place) (a : v.Completion) (ha : a ≠ 0) (sq : ¬ IsSquare a) :
    -- `(a, b) = 1` if and only if `b` is reached
    (∀ b : v.Completion, b ≠ 0 → (hilb a b = 1 ↔ b ∈ Reached a)) ∧
    -- the set of the numbers that are reached is a subgroup of index two
    ∃ N : Subgroup v.Completionˣ, (Units.val '' (N : Set v.Completionˣ)) = Reached a ∧
      N.index = 2 := by
  refine ⟨fun b hb => symbol_iff sq hb, group sq, ?_, index_two v ha sq⟩
  ext b
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hb; exact ⟨Units.mk0 b (ne_zero sq hb), hb, rfl⟩

end Arche.Developments.EverySecondNumber.Claim5
