import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! One modulus decides a linear equation (`nt.remainders.one-modulus`). -/

namespace Arche.Lessons.Next.N5Remainders.OneModulus
open Finset

/-- The values `a₁x₁ + ⋯ + a_kx_k` form a subgroup of `ℤ`. -/
def values {k : ℕ} (a : Fin k → ℤ) : AddSubgroup ℤ where
  carrier := {c | ∃ x : Fin k → ℤ, ∑ i, a i * x i = c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by simp [mul_add, sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by simp⟩

/-- Step 2. If the congruence modulo `g` is solvable, `g` divides `c`. -/
lemma dvd_of_congruence {k : ℕ} {a : Fin k → ℤ} {g c : ℤ} (hg : ∀ i, g ∣ a i)
    (h : ∃ x : Fin k → ℤ, ∑ i, a i * x i ≡ c [ZMOD g]) : g ∣ c := by
  obtain ⟨x, hx⟩ := h
  have zero : ∑ i, a i * x i ≡ 0 [ZMOD g] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_sum fun i _ => (hg i).mul_right _)
  exact Int.modEq_zero_iff_dvd.mp (hx.symm.trans zero)

/-- Step 3. If `g` is the greatest of the common divisors, every multiple of `g` is a value. -/
lemma multiples {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i, a i ≠ 0) {g : ℤ}
    (hg : IsGreatest {d : ℤ | ∀ i, d ∣ a i} g) {c : ℤ} (hc : g ∣ c) :
    ∃ x : Fin k → ℤ, ∑ i, a i * x i = c := by
  -- the subgroup consists of the multiples of some `d ≥ 0`
  obtain ⟨d, d0, hd⟩ : ∃ d : ℤ, 0 ≤ d ∧ ∀ z, z ∈ values a ↔ d ∣ z := by
    obtain ⟨⟨d, hdm⟩, hd⟩ := (AddSubgroup.isAddCyclic (values a)).exists_generator
    refine ⟨|d|, abs_nonneg d, fun z => ?_⟩
    rw [abs_dvd]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hd ⟨z, hz⟩)
      have hn := congrArg Subtype.val hn
      exact ⟨n, by simpa [mul_comm] using hn.symm⟩
    · rintro ⟨n, rfl⟩
      simpa [mul_comm] using (values a).zsmul_mem hdm n
  -- it contains every `a i`, so `d` is a common divisor
  have common : ∀ i, d ∣ a i := fun i => (hd _).mp ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
  have dpos : 0 < d := by
    refine lt_of_le_of_ne d0 ?_
    rintro rfl
    obtain ⟨i, hi⟩ := ha
    exact hi (zero_dvd_iff.mp (common i))
  have dg : d ≤ g := hg.2 common
  -- and `d` is a value, so `g` divides `d`
  have gd : g ∣ d := by
    obtain ⟨x, hx⟩ := (hd d).mpr dvd_rfl
    rw [← hx]
    exact dvd_sum fun i _ => (hg.1 i).mul_right _
  have e : d = g := le_antisymm dg (Int.le_of_dvd dpos gd)
  exact (hd c).mpr (e ▸ hc)

/-- `nt.remainders.one-modulus.proof`: `g` is the greatest common divisor (it exists, and is the one
of Mathlib), the three statements are equivalent; and the remark on two equations. -/
theorem one_modulus :
    (∀ (k : ℕ) (a : Fin k → ℤ), (∃ i, a i ≠ 0) →
      IsGreatest {d : ℤ | ∀ i, d ∣ a i} (univ.gcd a) ∧
      ∀ g : ℤ, IsGreatest {d : ℤ | ∀ i, d ∣ a i} g → ∀ c : ℤ,
        List.TFAE [
          ∃ x : Fin k → ℤ, ∑ i, a i * x i = c,
          ∀ m : ℕ, 1 ≤ m → ∃ x : Fin k → ℤ, ∑ i, a i * x i ≡ c [ZMOD m],
          ∃ x : Fin k → ℤ, ∑ i, a i * x i ≡ c [ZMOD g]]) ∧
    (∃ x y : ℤ, x + y = 0) ∧ (∃ x y : ℤ, x - y = 1) ∧
    (¬ ∃ x y : ℤ, x + y = 0 ∧ x - y = 1) ∧
    ¬ ∃ x y : ℤ, x + y ≡ 0 [ZMOD 2] ∧ x - y ≡ 1 [ZMOD 2] := by
  have two : ¬ ∃ x y : ℤ, x + y ≡ 0 [ZMOD 2] ∧ x - y ≡ 1 [ZMOD 2] := by
    rintro ⟨x, y, h1, h2⟩
    have same : x - y ≡ x + y [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨y, by ring⟩
    exact absurd ((h2.symm.trans same).trans h1) (by decide)
  refine ⟨fun k a ha => ⟨⟨fun i => gcd_dvd (mem_univ i), fun d hd => ?_⟩, fun g hg c => ?_⟩,
    ⟨0, 0, rfl⟩, ⟨1, 0, rfl⟩, ?_, two⟩
  · have n0 : univ.gcd a ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ := ha
      exact hi (gcd_eq_zero_iff.mp h i (mem_univ i))
    have nn : 0 ≤ univ.gcd a := by
      have h : normalize (univ.gcd a) = univ.gcd a := normalize_gcd
      rw [← h, ← Int.abs_eq_normalize]
      exact abs_nonneg _
    exact Int.le_of_dvd (lt_of_le_of_ne nn n0.symm) (dvd_gcd fun i _ => hd i)
  · have g1 : 1 ≤ g := hg.2 fun i => one_dvd _
    -- Step 1
    tfae_have 1 → 2 := by
      rintro ⟨x, hx⟩ m -
      exact ⟨x, by rw [hx]⟩
    tfae_have 2 → 3 := by
      intro h
      have := h g.toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this
    -- Step 4
    tfae_have 3 → 1 := fun h => multiples ha hg (dvd_of_congruence hg.1 h)
    tfae_finish
  · rintro ⟨x, y, h1, h2⟩
    exact two ⟨x, y, by rw [h1], by rw [h2]⟩

end Arche.Lessons.Next.N5Remainders.OneModulus
