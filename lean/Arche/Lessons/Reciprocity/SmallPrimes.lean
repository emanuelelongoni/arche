import Mathlib
namespace Arche.Lessons.Reciprocity.SmallPrimes
open Finset ZMod
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma seven : legendreSym 3 7 = 1 :=
  (legendreSym.eq_one_iff 3 (by decide : ((7 : ℤ) : ZMod 3) ≠ 0)).mpr ⟨1,by decide⟩

private lemma three : legendreSym 7 3 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x,h⟩
  exact (by decide : ∀ x : ZMod 7, ((3 : ℤ) : ZMod 7) ≠ x*x) x h

/-- nt.reciprocity.eg-minus-three -/
theorem minusThree (p : ℕ) [P : Fact p.Prime] (h : 3 < p) :
    (IsSquare (-3 : ZMod p) ↔ p%3 = 1) ∧
    (IsSquare (3 : ZMod p) ↔ p%12 = 1 ∨ p%12 = 11) := by
  have hp : p ≠ 2 := by omega
  have odd := Nat.odd_iff.mp (P.out.odd_of_ne_two hp)
  have n3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    have := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) h
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp this)
  have rem : p%3 ≠ 0 := by
    rw [Ne, ← Nat.dvd_iff_mod_eq_zero]
    exact Nat.prime_three.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes Nat.prime_three P.out).mpr (by omega))
  have law : legendreSym p 3 = legendreSym p (-1) * legendreSym 3 p := by
    rw [legendreSym.at_neg_one hp, χ₄_eq_neg_one_pow odd]
    simpa using legendreSym.quadratic_reciprocity' (p := 3) (by decide) hp
  have neg : legendreSym p (-3) = legendreSym 3 p := by
    rw [show (-3 : ℤ) = -1*3 by decide, legendreSym.mul, law, ← mul_assoc, ← sq,
      legendreSym.sq_one p (by simp), one_mul]
  have mod3 : legendreSym 3 p = if p%3 = 1 then 1 else -1 := by
    rw [legendreSym.mod, ← Int.natCast_emod]
    rcases (by omega : p%3 = 1 ∨ p%3 = 2) with e|e
    · simp [e]
    · simp only [e]
      norm_num

  have m := legendreSym.eq_one_iff p (a := -3) (by simpa using n3)
  have t := legendreSym.eq_one_iff p n3
  rw [neg, mod3] at m
  rw [law, legendreSym.at_neg_one hp, χ₄_nat_eq_if_mod_four, mod3] at t
  push_cast at m t
  rw [← m, ← t]
  split_ifs <;> norm_num <;> omega

-- Count by adjoining one coordinate, keeping the desired residue as state.
private def count (n : ℕ) (a : ZMod 3) : ℕ :=
  ∑ x : Fin n → ZMod 3, if ∑ i, (x i)^2 = a then 1 else 0

private lemma step (n : ℕ) (a : ZMod 3) :
    count (n+1) a = count n a + 2 * count n (a-1) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 3)).sum_comp,
    Fintype.sum_prod_type]
  have expand (f : ZMod 3 → ℕ) : ∑ z, f z = f 0 + f 1 + f 2 :=
    Fin.sum_univ_three f
  rw [expand]
  simp [Fin.consEquiv, Fin.sum_univ_succ, show (2 : ZMod 3)^2 = 1 by decide, ← eq_sub_iff_add_eq',
    two_mul, add_assoc]

/-- nt.reciprocity.eg-three-and-seven, the sphere and its constant solutions. -/
theorem sphere : count 7 1 = 702 ∧
    {x ∈ (univ : Finset (ZMod 3)) | (7 : ZMod 3)*x^2 = 1} = ({1,-1} : Finset (ZMod 3)) ∧
    702 - 2 = 100 * 7 := by
  refine ⟨?_, by decide, by decide⟩
  have zero (a : ZMod 3) : count 0 a = if 0 = a then 1 else 0 := by simp [count]
  simp only [step, zero]
  decide

/-- nt.reciprocity.eg-three-and-seven, the rectangle, sum, cards and products. -/
theorem fiveCounts :
    legendreSym 3 7 = 1 ∧ legendreSym 7 3 = -1 ∧
    Icc 1 (3/2 : ℕ) ×ˢ Icc 1 (7/2 : ℕ) = {(1,1),(1,2),(1,3)} ∧
    #{y ∈ Icc 1 (3 : ℕ) | 3*y < 7} = 2 ∧ #{y ∈ Icc 1 (3 : ℕ) | 7 < 3*y} = 1 ∧
    orderOf (2 : ZMod 7) = 3 ∧
    (let g := (2 : ZMod 7) - 2^2; g = -2 ∧ g^2 = -3 ∧ g^7 = g) ∧
    (∀ i : ZMod 3, 7*i = i) ∧
    (List.map (fun i : ZMod 7 => 3*i) [1,3,2,6,4,5,0] = [3,2,6,4,5,1,0]) ∧
    (-1 : ℤ)^(1-1 : ℕ) = 1 ∧ (-1 : ℤ)^(6-1 : ℕ) = -1 ∧
    Nat.choose 3 2 * Nat.choose 7 2 = 63 ∧ 63%2 = 1 ∧
    (let s := {k ∈ Icc 1 (10 : ℕ) | ¬3 ∣ k ∧ ¬7 ∣ k}
     s = {1,2,4,5,8,10} ∧ ∏ k ∈ s, k = 3200) ∧
    (∏ x ∈ Icc 1 (2 : ℕ) ×ˢ Icc 1 (3 : ℕ), x) = (8,36) ∧
    (2 : ℕ)^3 = 8 ∧ (6 : ℕ)^2 = 36 ∧
    (3200 : ZMod 3) = 8 ∧ (8 : ZMod 3) = -1 ∧
    (3200 : ZMod 7) = 36 ∧ (36 : ZMod 7) = 1 := by
  exact ⟨seven, three, by decide, by decide, by decide,
    orderOf_eq_prime (by decide) (by decide), by decide⟩
/-- nt.reciprocity.eg-three-and-seven, signs of the two indicated multiplications. -/
theorem parities :
    (Equiv.mulLeft₀ (7 : ZMod 3) (by decide)).sign = 1 ∧
    (Equiv.mulLeft₀ (3 : ZMod 7) (by decide)).sign = -1 := by
  constructor
  · have h : Equiv.mulLeft₀ (7 : ZMod 3) (by decide) = 1 := by
      apply Equiv.ext
      exact (by decide : ∀ i : ZMod 3, 7*i = i)
    rw [h, map_one]
  · let σ : Equiv.Perm (Fin 7) := (Equiv.mulLeft₀ (3 : ZMod 7) (by decide) : Equiv.Perm (ZMod 7))
    change σ.sign = -1
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    change (∏ j : Fin 7, ∏ i ∈ Iio j, if (3 : Fin 7)*i < 3*j then (1 : ℤˣ) else -1) = -1
    decide

/-- nt.reciprocity.eg-three-and-seven, the constant solutions and free rotations. -/
theorem rotations (x : ZMod 7 → ZMod 3) (sol : ∑ i, (x i)^2 = 1) :
    (∃ d : ZMod 7, d ≠ 0 ∧ ∀ i, x (i+d) = x i) ↔
      x = (fun _ => 1) ∨ x = (fun _ => -1) := by
  constructor
  · rintro ⟨d,hd,h⟩
    have iter (n : ℕ) : x (n*d) = x 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
    have constant (i : ZMod 7) : x i = x 0 := by
      simpa [div_mul_cancel₀ _ hd] using iter (i/d).val
    have eq : x = fun _ => x 0 := funext constant
    rw [eq] at sol
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at sol
    have test : ∀ z : ZMod 3, 7*z^2 = 1 → z = 1 ∨ z = -1 := by decide
    rcases test _ sol with a|a
    · exact Or.inl (eq.trans (by rw [a]))
    · exact Or.inr (eq.trans (by rw [a]))
  · rintro (rfl|rfl) <;> exact ⟨1,one_ne_zero,fun _ => rfl⟩

/-- nt.reciprocity.eg-minus-three, the checks at 7, 13 and 5. -/
theorem checks : (2 : ZMod 7)^2 = -3 ∧ (6 : ZMod 13)^2 = -3 ∧
    (-3 : ZMod 5) = 2 ∧ ((univ.erase 0 : Finset (ZMod 5)).image (· ^ 2)) = {1,4} := by
  decide


/-- nt.reciprocity.eg-minus-three, including the numerical checks. -/
theorem minusThreeExample (p : ℕ) [Fact p.Prime] (h : 3 < p) :
    (IsSquare (-3 : ZMod p) ↔ p%3 = 1) ∧
    (IsSquare (3 : ZMod p) ↔ p%12 = 1 ∨ p%12 = 11) ∧
    ((2 : ZMod 7)^2 = -3 ∧ (6 : ZMod 13)^2 = -3 ∧
    (-3 : ZMod 5) = 2 ∧ ((univ.erase 0 : Finset (ZMod 5)).image (· ^ 2)) = {1,4}) :=
  ⟨(minusThree p h).1, (minusThree p h).2, checks⟩

/-- nt.reciprocity.eg-three-and-seven, all five computations. -/
theorem threeSeven :
    (legendreSym 3 7 = 1 ∧ legendreSym 7 3 = -1 ∧
    Icc 1 (3/2 : ℕ) ×ˢ Icc 1 (7/2 : ℕ) = {(1,1),(1,2),(1,3)} ∧
    #{y ∈ Icc 1 (3 : ℕ) | 3*y < 7} = 2 ∧ #{y ∈ Icc 1 (3 : ℕ) | 7 < 3*y} = 1 ∧
    orderOf (2 : ZMod 7) = 3 ∧
    (let g := (2 : ZMod 7) - 2^2; g = -2 ∧ g^2 = -3 ∧ g^7 = g) ∧
    (∀ i : ZMod 3, 7*i = i) ∧
    (List.map (fun i : ZMod 7 => 3*i) [1,3,2,6,4,5,0] = [3,2,6,4,5,1,0]) ∧
    (-1 : ℤ)^(1-1 : ℕ) = 1 ∧ (-1 : ℤ)^(6-1 : ℕ) = -1 ∧
    Nat.choose 3 2 * Nat.choose 7 2 = 63 ∧ 63%2 = 1 ∧
    (let s := {k ∈ Icc 1 (10 : ℕ) | ¬3 ∣ k ∧ ¬7 ∣ k}
     s = {1,2,4,5,8,10} ∧ ∏ k ∈ s, k = 3200) ∧
    (∏ x ∈ Icc 1 (2 : ℕ) ×ˢ Icc 1 (3 : ℕ), x) = (8,36) ∧
    (2 : ℕ)^3 = 8 ∧ (6 : ℕ)^2 = 36 ∧
    (3200 : ZMod 3) = 8 ∧ (8 : ZMod 3) = -1 ∧
    (3200 : ZMod 7) = 36 ∧ (36 : ZMod 7) = 1) ∧
    ((Equiv.mulLeft₀ (7 : ZMod 3) (by decide)).sign = 1 ∧
    (Equiv.mulLeft₀ (3 : ZMod 7) (by decide)).sign = -1) ∧
    (count 7 1 = 702 ∧
    {x ∈ (univ : Finset (ZMod 3)) | (7 : ZMod 3)*x^2 = 1} = ({1,-1} : Finset (ZMod 3)) ∧
    702 - 2 = 100 * 7) ∧
    (∀ x : ZMod 7 → ZMod 3, (∑ i, (x i)^2) = 1 →
      ((∃ d : ZMod 7, d ≠ 0 ∧ ∀ i, x (i+d) = x i) ↔
      x = (fun _ => 1) ∨ x = (fun _ => -1))) :=
  ⟨fiveCounts, parities, sphere, rotations⟩
end Arche.Lessons.Reciprocity.SmallPrimes
