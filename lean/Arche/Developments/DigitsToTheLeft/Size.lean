import Mathlib.Analysis.SpecificLimits.Basic
import Arche.Lessons.First.W8Digits.Units

/-!
# The size of a `p`-adic integer

A helper for the certificates of `dev.nt.digits.expansion.digits-to-the-left`. The `p`-adic integers
are those of the page: systems of remainders. The size is read off from the digits.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Size

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion

variable {p : ℕ} [hp : Fact p.Prime]

/-- The number of zeros at the right end of `x`: the first place with a digit that is not `0`. -/
noncomputable def zerosAtEnd (x : Adic p) : ℕ := sInf {k | (Expansion.step1 x).choose k ≠ 0}

open Classical in
/-- The size of `x`: `1 / p ^ v` if `x ≠ 0` ends in exactly `v` zeros, and `0` for `x = 0`. -/
noncomputable def size (x : Adic p) : ℝ := if x = 0 then 0 else ((p : ℝ) ^ zerosAtEnd x)⁻¹

theorem size_zero : size (0 : Adic p) = 0 := ite_eq_left rfl

theorem p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem rem_of_zero (n : ℕ) : rem (0 : Adic p) n = 0 := rem_eq (by simp) le_rfl (pos_pow n)

/-- The size, from any description of the digits. -/
theorem size_eq {x : Adic p} {a : ℕ → ℤ} {v : ℕ} (h : IsExpansion x a) (h0 : ∀ i < v, a i = 0)
    (hv : a v ≠ 0) : size x = ((p : ℝ) ^ v)⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    have := h.succ v
    rw [rem_of_zero, rem_of_zero, sub_zero] at this
    exact mul_ne_zero hv (pos_pow v).ne' this.symm
  have e : (Expansion.step1 x).choose = a :=
    ((Expansion.step1 x).choose_spec.2 a h).symm
  have z : zerosAtEnd x = v := by
    rw [zerosAtEnd, e]
    refine le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ fun k hk => ?_)
    by_contra c
    exact hk (h0 k (by omega))
  rw [size, ite_eq_right hx, z]

/-- The size of `p ^ v * u` for a unit `u`. -/
theorem size_unit {u : Adic p} (hu : Units.Unit u) (v : ℕ) :
    size ((p : Adic p) ^ v * u) = ((p : ℝ) ^ v)⁻¹ := by
  obtain ⟨a, ha, -⟩ := Expansion.step1 ((p : Adic p) ^ v * u)
  obtain ⟨h0, hv⟩ := Units.zeros_digits ha (Units.zeros hu rfl)
  exact size_eq ha h0 hv

/-- A number other than `0` is `p ^ v * u` with a unit `u`. -/
theorem factor {x : Adic p} (hx : x ≠ 0) :
    ∃ (v : ℕ) (u : Adic p), Units.Unit u ∧ x = (p : Adic p) ^ v * u := by
  obtain ⟨a, ha, -⟩ := Expansion.step1 x
  obtain ⟨v, h0, hv⟩ := Units.first ha hx
  exact ⟨v, Units.step2 ha h0 hv⟩

theorem size_nonneg (x : Adic p) : 0 ≤ size x := by
  rw [size]
  split_ifs
  · exact le_rfl
  · have := p_pos (p := p)
    positivity

theorem size_eq_zero {x : Adic p} (h : size x ≤ 0) : x = 0 := by
  by_contra hx
  rw [size, ite_eq_right hx] at h
  have : 0 < ((p : ℝ) ^ zerosAtEnd x)⁻¹ := inv_pos.mpr (pow_pos p_pos _)
  linarith

/-- The size is at most `1 / p ^ n` exactly if the last `n` digits are `0`. -/
theorem size_le_iff (x : Adic p) (n : ℕ) : size x ≤ ((p : ℝ) ^ n)⁻¹ ↔ rem x n = 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [size_zero, rem_of_zero]
    have := p_pos (p := p)
    exact ⟨fun _ => rfl, fun _ => by positivity⟩
  · obtain ⟨v, u, hu, rfl⟩ := factor hx
    obtain ⟨z0, z1⟩ := Units.zeros hu rfl
    rw [size_unit hu, inv_le_inv₀ (pow_pos p_pos _) (pow_pos p_pos _),
      pow_le_pow_iff_right₀ one_lt_p]
    refine ⟨z0 n, fun h => ?_⟩
    by_contra c
    refine z1 ?_
    have e : cls n ((p : Adic p) ^ v * u) = cls n 0 := cls_eq_iff.mpr (by rw [h, rem_of_zero])
    rw [cls_eq_iff.mp (cls_of_le (by omega : v + 1 ≤ n) e), rem_of_zero]

theorem size_mul (x y : Adic p) : size (x * y) = size x * size y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, size_zero, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, size_zero, mul_zero]
  obtain ⟨v, u, ⟨u', hu⟩, rfl⟩ := factor hx
  obtain ⟨w, t, ⟨t', ht⟩, rfl⟩ := factor hy
  have ut : Units.Unit (u * t) := ⟨u' * t', by rw [mul_mul_mul_comm, hu, ht, one_mul]⟩
  rw [size_unit ⟨u', hu⟩, size_unit ⟨t', ht⟩, ← mul_inv, ← pow_add, ← size_unit ut]
  congr 1
  ring

theorem size_add (x y : Adic p) : size (x + y) ≤ max (size x) (size y) := by
  wlog h : size y ≤ size x generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (le_of_not_ge h)
  rw [max_eq_left h]
  by_cases hx : x = 0
  · subst hx
    rw [size_zero] at h
    rw [size_eq_zero h, add_zero]
  obtain ⟨v, u, hu, e⟩ := factor hx
  have s : size x = ((p : ℝ) ^ v)⁻¹ := by rw [e, size_unit hu]
  rw [s] at h ⊢
  rw [size_le_iff, (calculation x y 0 v).1, (size_le_iff x v).mp s.le, (size_le_iff y v).mp h]
  simp

theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → Adic p) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i ∈ s, size (f i) ≤ ε) : size (∑ i ∈ s, f i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, size_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (size_add _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Two numbers are at distance at most `1 / p ^ n` exactly if their remainders modulo `p ^ n`
are equal. -/
theorem size_sub_le_iff (x y : Adic p) (n : ℕ) :
    size (x - y) ≤ ((p : ℝ) ^ n)⁻¹ ↔ rem x n = rem y n := by
  rw [size_le_iff, ← rem_of_zero (p := p) n, ← cls_eq_iff, ← cls_eq_iff, map_sub, map_zero,
    sub_eq_zero]

theorem size_pow (n : ℕ) : size ((p : Adic p) ^ n) = ((p : ℝ) ^ n)⁻¹ := by
  simpa using size_unit (p := p) (u := 1) ⟨1, one_mul 1⟩ n

end Arche.Developments.DigitsToTheLeft.Size
