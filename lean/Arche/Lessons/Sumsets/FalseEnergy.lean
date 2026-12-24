import Arche.Lessons.Sumsets.Fibres
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Large energy without few sums

`nt.sumsets.false-energy.witness`: an interval together with powers of two.
-/

open scoped Pointwise
open Finset
open Arche.Lessons.Sumsets.Fibres

namespace Arche.Lessons.Sumsets.FalseEnergy

/-- The additive energy: the number of quadruples `((a, b), (c, d))` in `A⁴` with `a + b = c + d`. -/
def energy (A : Finset ℤ) : ℕ :=
  #(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)

/-- The refuted claim: large energy forces few sums. -/
def Claim : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ A : Finset ℤ, A.Nonempty →
    c * (#A : ℝ) ^ 3 ≤ energy A → (#(A + A) : ℝ) ≤ C * #A

/-- The interval `{1, …, m}`. -/
def I (m : ℕ) : Finset ℤ := Icc 1 (m : ℤ)

/-- The powers `2 ^ (m + 1), …, 2 ^ (2m)`. -/
def P (m : ℕ) : Finset ℤ := (Icc (m + 1) (2 * m)).image fun i => (2 : ℤ) ^ i

lemma card_I (m : ℕ) : #(I m) = m := by simp [I]

lemma card_P (m : ℕ) : #(P m) = m := by
  rw [P, card_image_of_injective _ (pow_right_injective₀ two_pos (by norm_num)), Nat.card_Icc]
  omega

/-- `|A| = 2m`, since `2 ^ (m + 1) > m`. -/
lemma card_union (m : ℕ) : #(I m ∪ P m) = 2 * m := by
  rw [card_union_of_disjoint, card_I, card_P, two_mul]
  refine disjoint_right.2 fun x hx h => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  have h1 := (mem_Icc.1 h).2
  have h2 : m < 2 ^ i := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right two_pos (by have := (mem_Icc.1 hi).1; omega))
  have : (m : ℤ) < 2 ^ i := by exact_mod_cast h2
  omega

/-- The interval has large energy: there are at most `2m - 1` sums. -/
lemma energy_I (m : ℕ) (hm : 1 ≤ m) : m ^ 4 ≤ (2 * m - 1) * energy (I m) := by
  have h : ∀ p ∈ I m ×ˢ I m, p.1 + p.2 ∈ Icc (2 : ℤ) (2 * m) := fun p hp => by
    simp only [I, mem_product, mem_Icc] at hp ⊢; omega
  have hcs := cauchy_schwarz (I m ×ˢ I m) (Icc (2 : ℤ) (2 * m)) (fun p => p.1 + p.2) h
  rw [sum_squares _ _ _ h, card_product, card_I, Int.card_Icc] at hcs
  have e : (2 * (m : ℤ) + 1 - 2).toNat = 2 * m - 1 := by omega
  rw [e] at hcs
  calc m ^ 4 = (m * m) ^ 2 := by ring
    _ ≤ _ := hcs

lemma energy_mono {A B : Finset ℤ} (h : A ⊆ B) : energy A ≤ energy B :=
  card_le_card (filter_subset_filter _
    (product_subset_product (product_subset_product h h) (product_subset_product h h)))

/-- *Large energy.* `E(A) ≥ |A|³ / 16`. -/
lemma large_energy (m : ℕ) (hm : 1 ≤ m) :
    (1 / 16 : ℝ) * (#(I m ∪ P m) : ℝ) ^ 3 ≤ energy (I m ∪ P m) := by
  have h1 := energy_I m hm
  have h2 : energy (I m) ≤ energy (I m ∪ P m) := energy_mono subset_union_left
  have h3 : m * m ^ 3 ≤ m * (2 * energy (I m)) :=
    calc m * m ^ 3 = m ^ 4 := by ring
      _ ≤ (2 * m - 1) * energy (I m) := h1
      _ ≤ 2 * m * energy (I m) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h4 : m ^ 3 ≤ 2 * energy (I m ∪ P m) :=
    (Nat.le_of_mul_le_mul_left h3 hm).trans (Nat.mul_le_mul_left _ h2)
  have h5 : (m : ℝ) ^ 3 ≤ 2 * energy (I m ∪ P m) := by exact_mod_cast h4
  rw [card_union]
  push_cast
  linarith [show (1 / 16 : ℝ) * (2 * m) ^ 3 = m ^ 3 / 2 by ring]

/-- The binary digits of `2 ^ i + 2 ^ j` determine `i ≤ j`. -/
lemma digits {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) (h : 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l) :
    i = k ∧ j = l := by
  have key : ∀ {i j k l : ℕ}, i ≤ j → 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l → l ≤ j := by
    intro i j k l hij h
    by_contra hlt
    have h1 : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hij
    have h2 : 2 ^ (j + 1) ≤ 2 ^ l := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 0 < 2 ^ k := Nat.pow_pos two_pos
    rw [pow_succ] at h2
    omega
  obtain rfl : j = l := le_antisymm (key hkl h.symm) (key hij h)
  exact ⟨Nat.pow_right_injective le_rfl (Nat.add_right_cancel h), rfl⟩

/-- *Many sums.* `|A + A| ≥ m (m + 1) / 2`. -/
lemma many_sums (m : ℕ) : m * (m + 1) ≤ 2 * #((I m ∪ P m) + (I m ∪ P m)) := by
  -- the pairs `m < i ≤ j ≤ 2m`
  let T : Finset (Σ _ : ℕ, ℕ) := (Icc (m + 1) (2 * m)).sigma fun j => Icc (m + 1) j
  have hT : 2 * #T = m * (m + 1) := by
    rw [card_sigma]
    have : ∀ n : ℕ, 2 * ∑ j ∈ Icc (m + 1) (m + n), #(Icc (m + 1) j) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, sum_Icc_succ_top (by omega), mul_add, ih, Nat.card_Icc,
          show m + n + 1 + 1 - (m + 1) = n + 1 by omega]
        ring
    rw [two_mul m]; exact this m
  have hle : #T ≤ #((I m ∪ P m) + (I m ∪ P m)) := by
    refine card_le_card_of_injOn (fun x => (2 : ℤ) ^ x.2 + 2 ^ x.1) (fun x hx => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
      rw [mem_Icc] at h1 h2
      exact add_mem_add
        (mem_union_right _ (mem_image_of_mem _ (mem_Icc.2 ⟨h2.1, h2.2.trans h1.2⟩)))
        (mem_union_right _ (mem_image_of_mem _ (mem_Icc.2 h1)))
    · rintro ⟨j, i⟩ hx ⟨l, k⟩ hy h
      have hij := (mem_Icc.1 (mem_sigma.1 (mem_coe.1 hx)).2).2
      have hkl := (mem_Icc.1 (mem_sigma.1 (mem_coe.1 hy)).2).2
      obtain ⟨h1, h2⟩ := digits hij hkl (by simp only at h; exact_mod_cast h)
      simp only at h1 h2
      rw [h1, h2]
  omega

/-- `nt.sumsets.false-energy.witness`. For `m ≥ 1` the set `A = {1, …, m} ∪ {2^(m+1), …, 2^(2m)}`
has `2m` elements, energy at least `|A|³ / 16`, and at least `(m + 1) / 4 · |A|` sums. So the claim
that large energy forces few sums is false; it fails for `c = 1 / 16`. -/
theorem falseEnergy :
    (∀ m : ℕ, 1 ≤ m → #(I m ∪ P m) = 2 * m ∧
      (1 / 16 : ℝ) * (#(I m ∪ P m) : ℝ) ^ 3 ≤ energy (I m ∪ P m) ∧
      ((m : ℝ) + 1) / 4 * #(I m ∪ P m) ≤ #((I m ∪ P m) + (I m ∪ P m))) ∧
    ¬ Claim := by
  have hsums : ∀ m : ℕ, ((m : ℝ) + 1) / 4 * #(I m ∪ P m) ≤ #((I m ∪ P m) + (I m ∪ P m)) := by
    intro m
    have : (m : ℝ) * (m + 1) ≤ 2 * #((I m ∪ P m) + (I m ∪ P m)) := by exact_mod_cast many_sums m
    rw [card_union]; push_cast; linarith
  refine ⟨fun m hm => ⟨card_union m, large_energy m hm, hsums m⟩, fun h => ?_⟩
  obtain ⟨C, hC⟩ := h (1 / 16) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (4 * C))
  obtain ⟨hm1, hm2⟩ := max_lt_iff.1 hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1.le
  have hcard : (0 : ℝ) < #(I m ∪ P m) := by rw [card_union]; exact_mod_cast (by omega : 0 < 2 * m)
  have h1 := hC _ (card_pos.1 (by exact_mod_cast hcard)) (large_energy m hm1')
  have h2 := le_of_mul_le_mul_right ((hsums m).trans h1) hcard
  linarith

end Arche.Lessons.Sumsets.FalseEnergy
