import Mathlib

namespace Arche.Lessons.Astra.TreatisesNew.Grids

open Ideal
abbrev R := QuadraticAlgebra ℤ (-5) 0
def s : R := ⟨0, 1⟩
def P : Ideal R := span {2, 1+s}
def Q : Ideal R := span {3, 1+s}
def Q' : Ideal R := span {3, 1-s}

private theorem generators (a b c d z : R)
    (ha : z ∣ a) (hb : z ∣ b) (hc : z ∣ c) (hd : z ∣ d)
    (u v w t : R) (h : z = u*a + v*b + w*c + t*d) :
    span {a,b,c,d} = span {z} := by
  apply le_antisymm
  · rw [span_le]
    rintro x (rfl|rfl|rfl|rfl) <;> apply mem_span_singleton.mpr <;> assumption
  · rw [span_singleton_le_iff_mem, h]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_ <;>
      apply Ideal.mul_mem_left <;> apply Ideal.subset_span <;> simp

theorem products : P * P = span {2} ∧ Q * Q' = span {3} ∧
    P * Q = span {1+s} ∧ P * Q' = span {1-s} := by
  unfold P Q Q'
  simp only [span_pair_mul_span_pair]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact generators _ _ _ _ _ ⟨2, by decide⟩ ⟨1+s, by decide⟩
      ⟨1+s, by decide⟩ ⟨s-2, by decide⟩ (-1) 1 0 (-1) (by decide)
  · exact generators _ _ _ _ _ ⟨3, by decide⟩ ⟨1-s, by decide⟩
      ⟨1+s, by decide⟩ ⟨2, by decide⟩ 1 0 0 (-1) (by decide)
  · exact generators _ _ _ _ _ ⟨1-s, by decide⟩ ⟨2, by decide⟩
      ⟨3, by decide⟩ ⟨1+s, by decide⟩ 0 (-1) 1 0 (by decide)
  · exact generators _ _ _ _ _ ⟨1+s, by decide⟩ ⟨2, by decide⟩
      ⟨s-2, by decide⟩ ⟨1+s, by decide⟩ (-1) 2 1 0 (by decide)

set_option maxHeartbeats 1500000 in
theorem forty (x : ℕ) (h : x ≤ 39) : Nat.Prime (x^2 + x + 41) := by
  interval_cases x <;> norm_num

private theorem residues (x : ℤ) :
    (x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4) ∧
    (x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4) := by
  constructor
  · rw [pow_two, Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (5:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (5:ℤ) > 0)
    interval_cases x % 5 <;> decide
  · rw [pow_two, Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (8:ℤ) > 0)
    interval_cases x % 8 <;> decide

theorem formResidues (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) (x y : ℤ) :
    ((p:ℤ) = x^2 + 5*y^2 → p % 20 = 1 ∨ p % 20 = 9) ∧
    (2*(p:ℤ) = x^2 + 5*y^2 → p % 20 = 3 ∨ p % 20 = 7) := by
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have h5 : p % 5 ≠ 0 := fun h =>
    h₅ ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hx := (residues x).1
  have hx' := (residues x).2
  have hy' := (residues y).2
  constructor <;> intro H
  · have a : p % 5 = 1 ∨ p % 5 = 4 := by omega
    have b : p % 4 = 1 := by omega
    omega
  · have a : p % 5 = 2 ∨ p % 5 = 3 := by omega
    have b : p % 4 = 3 := by omega
    omega

theorem reciprocity (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    (∃ n : ℕ, p ∣ n^2 + 5) ↔ p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 5 h₅
  have h : (∃ n : ℕ, p ∣ n^2 + 5) ↔ IsSquare ((-5 : ℤ) : ZMod p) := by
    simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Int.cast_neg, Int.cast_ofNat, IsSquare, pow_two]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (eq_neg_of_add_eq_zero_left hn).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n.val, by rw [ZMod.natCast_zmod_val, ← hn, neg_add_cancel]⟩
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) h₂
  rw [h, ← legendreSym.eq_one_iff _ nz, show (-5:ℤ) = -1*(5:ℕ) by decide,
    legendreSym.mul, legendreSym.at_neg_one h₂, qr, ZMod.χ₄_nat_eq_if_mod_four,
    legendreSym.mod, ← Int.natCast_emod]
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have lt := Nat.mod_lt p (by decide : 0 < 5)
  interval_cases p % 5 <;> norm_num <;> split_ifs <;> omega
#check Int.natCast_emod
#check Int.ofNat_emod
#check Ideal.span_singleton_mul_left_inj
#check Ideal.span_singleton_mul_right_inj
#check QuadraticAlgebra.algebraMap_norm_eq_mul_star
#check QuadraticAlgebra.omega
#check QuadraticAlgebra.norm_intCast
#check QuadraticAlgebra.norm_star
#check QuadraticAlgebra.ext
#check Int.ediv_add_emod
#check Int.emod_add_mul_ediv
