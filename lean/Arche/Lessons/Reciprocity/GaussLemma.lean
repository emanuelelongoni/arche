import Mathlib

namespace Arche.Lessons.Reciprocity.GaussLemma
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

/-- nt.reciprocity.gauss-lemma.proof. Count by ordinary remainders. -/
theorem gauss (ho : Odd p) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1) ^ #{k ∈ Icc (1 : ℕ) ((p - 1) / 2) |
      (p - 1) / 2 < (((k : ℕ) : ZMod p) * a).val} := by
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have : Fact (2 < p) := ⟨by omega⟩
  let h := (p - 1) / 2
  let S := Icc 1 h
  let x := fun k : ℕ => (k : ZMod p) * a
  let big := fun k => h < (x k).val
  let r := fun k => if big k then (-(x k)).val else (x k).val
  have bounds (k : ℕ) (hk : k ∈ S) : 1 ≤ k ∧ k ≤ h := mem_Icc.mp hk
  have nz (k : ℕ) (hk : k ∈ S) : (k : ZMod p) ≠ 0 := by
    have := bounds k hk
    rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega : k < p)]
    omega
  -- Step 1. The absolute representatives permute S.
  have into : Set.MapsTo r S S := by
    intro k hk
    have ne := mul_ne_zero (nz k hk) ha
    have : NeZero (x k) := ⟨ne⟩
    have nv := mt (ZMod.val_eq_zero (x k)).mp ne
    have lt := (x k).val_lt
    change r k ∈ Icc 1 h
    simp only [mem_Icc, r, big, ZMod.val_neg_of_ne_zero]
    split <;> omega
  have rep (k : ℕ) : (r k : ZMod p) = if big k then -x k else x k := by
    unfold r
    split <;> simp
  have inj : Set.InjOn r S := by
    intro k hk l hl eq
    have bk := bounds k hk
    have bl := bounds l hl
    have sign := congrArg (fun n : ℕ => (n : ZMod p)) eq
    change (r k : ZMod p) = (r l : ZMod p) at sign
    rw [rep, rep] at sign
    have cases : x k = x l ∨ x k = -x l := by
      split_ifs at sign <;> grind
    rcases cases with e | e
    · have v := congrArg ZMod.val (mul_right_cancel₀ ha e :
        (k : ZMod p) = (l : ZMod p))
      rwa [ZMod.val_natCast_of_lt (by omega : k < p),
        ZMod.val_natCast_of_lt (by omega : l < p)] at v
    · have z : ((k + l : ℕ) : ZMod p) = 0 := by
        apply mul_right_cancel₀ ha
        rw [Nat.cast_add, add_mul, zero_mul]
        exact add_eq_zero_iff_eq_neg.mpr e
      rw [← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega : k + l < p)] at z
      omega
  have perm : S.image r = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun k hk => into hk))
      (card_image_of_injOn inj).ge
  -- Step 2. Multiply, rearrange, cancel.
  let μ := (S.filter big).card
  have pow : (a : ZMod p) ^ h = (-1) ^ μ := by
    apply mul_left_cancel₀ (prod_ne_zero_iff.mpr nz : (∏ k ∈ S, (k : ZMod p)) ≠ 0)
    calc
      _ = ∏ k ∈ S, x k := by simp [x, prod_mul_distrib, S, Nat.card_Icc]
      _ = ∏ k ∈ S, (r k : ZMod p) * (if big k then -1 else 1) := by
        apply prod_congr rfl
        intro k _
        rw [rep]
        split <;> simp
      _ = _ := by
        rw [prod_mul_distrib, ← prod_image inj (f := fun k : ℕ => (k : ZMod p)), perm,
          ← prod_filter, prod_const]
  -- Step 3. Lift the equality of signs.
  have e := legendreSym.eq_pow p a
  rw [show p / 2 = h by omega, pow] at e
  change legendreSym p a = (-1) ^ μ
  rcases legendreSym.eq_one_or_neg_one p ha with t | t <;> rw [t] at e ⊢
  · exact ((neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp
      (by simpa using e.symm : (-1 : ZMod p) ^ μ = 1)).neg_one_pow.symm
  · refine (Nat.not_even_iff_odd.mp ?_).neg_one_pow.symm
    intro ev
    rw [ev.neg_one_pow] at e
    exact ZMod.neg_one_ne_one (by simpa using e : (-1 : ZMod p) = 1)

/-- nt.reciprocity.two.proof-count-the-large-even-numbers -/
theorem two (ho : Odd p) :
    (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7) ∧
    legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8) := by
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ← ZMod.val_eq_zero, show ((2 : ℤ) : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num,
      ZMod.val_natCast_of_lt (by omega : 2 < p)]
    decide
  let h := (p - 1) / 2
  -- Step 1. A multiple is large precisely beyond the midpoint of the index interval.
  have count : {k ∈ Icc (1 : ℕ) h | h < (((k : ℕ) : ZMod p) * (2 : ℤ)).val} = Ioc (h / 2) h := by
    ext k
    simp only [mem_filter, mem_Icc, mem_Ioc]
    by_cases b : k ≤ h
    · rw [show (k : ZMod p) * (2 : ℤ) = ((k * 2 : ℕ) : ZMod p) by simp,
        ZMod.val_natCast_of_lt (by omega : k * 2 < p)]
      omega
    · tauto
  have g := gauss ho 2 ne
  change legendreSym p 2 = (-1) ^ #{k ∈ Icc (1 : ℕ) h | h < (((k : ℕ) : ZMod p) * (2 : ℤ)).val} at g
  rw [count, Nat.card_Ioc] at g
  -- Step 2. The four odd remainders and the exponent in the statement.
  have par : (h - h / 2) % 2 = 0 ↔ p % 8 = 1 ∨ p % 8 = 7 := by omega
  have exp : (h - h / 2) % 2 = ((p ^ 2 - 1) / 8) % 2 := by
    let m := p / 8
    have cases : p = 8*m+1 ∨ p = 8*m+3 ∨ p = 8*m+5 ∨ p = 8*m+7 := by omega
    rcases cases with e|e|e|e <;>
      have sq := congrArg (fun n : ℕ => n^2) e <;>
      ring_nf at sq <;> omega
  constructor
  · have c := legendreSym.eq_one_iff p ne
    rw [g, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1), Nat.even_iff, par] at c
    simpa using c.symm
  · rw [g, neg_one_pow_eq_pow_mod_two, exp, ← neg_one_pow_eq_pow_mod_two]

end Arche.Lessons.Reciprocity.GaussLemma
