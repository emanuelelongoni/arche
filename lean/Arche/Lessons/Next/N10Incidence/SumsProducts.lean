import Arche.Lessons.Next.N10Incidence.SharedC
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! geo.incidence.sums-products: many sums or many products. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Arche.Lessons.Next.N10Incidence.SumsProducts

open Arche.Lessons.Probabilistic.Incidences SharedC

/-- The line `y = a (x - b)`. -/
def line (z : ℝ × ℝ) : Set Point := {p | p.2 = z.1 * (p.1 - z.2)}

/-- The lines with `a, b ∈ A` and `a ≠ 0`. -/
def lines (A : Finset ℝ) : Finset (Set Point) := (A.erase 0 ×ˢ A).image line

/-- The points: a sum and a product. -/
def points (A : Finset ℝ) : Finset Point := (A + A) ×ˢ (A * A)

lemma line_isLine (z : ℝ × ℝ) : IsLine (line z) := by
  refine ⟨z.1, -1, z.1 * z.2, Or.inr (by norm_num), ?_⟩
  ext p
  simp only [line, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Different pairs give different lines: the slope is `a` and the zero is `b`. -/
lemma line_inj {z w : ℝ × ℝ} (hz : z.1 ≠ 0) (h : line z = line w) : z = w := by
  have a : (z.2, (0 : ℝ)) ∈ line w := h ▸ by simp [line]
  have b : (z.2 + 1, z.1) ∈ line w := h ▸ by simp [line]
  simp only [line, Set.mem_ofPred_eq] at a b
  have slope : z.1 = w.1 := by linear_combination b - a
  rw [← slope] at a
  have zero : z.2 - w.2 = 0 := (mul_eq_zero.mp a.symm).resolve_left hz
  exact Prod.ext slope (by linarith)

/-- Step 1. The numbers of points and lines, and `n` points on each line. -/
lemma step1 (A : Finset ℝ) :
    (points A).card = (A + A).card * (A * A).card ∧
    A.card * (A.card - 1) ≤ (lines A).card ∧ (∀ ℓ ∈ lines A, IsLine ℓ) ∧
    ∀ ℓ ∈ lines A, A.card ≤ (on (points A) ℓ).card := by
  refine ⟨card_product _ _, ?_, ?_, ?_⟩
  · rw [lines, card_image_of_injOn, card_product, mul_comm]
    · exact Nat.mul_le_mul_right _ pred_card_le_card_erase
    · intro z hz w _ h
      exact line_inj (mem_erase.mp (mem_product.mp hz).1).1 h
  · intro ℓ h
    obtain ⟨z, _, rfl⟩ := mem_image.mp h
    exact line_isLine z
  · intro ℓ h
    obtain ⟨⟨a, b⟩, hz, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hz
    refine card_le_card_of_injOn (fun c => (b + c, a * c)) (fun c hc => ?_) ?_
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨add_mem_add hb hc,
        mul_mem_mul (mem_of_mem_erase ha) hc⟩, ?_⟩
      simp [line]
    · intro c _ d _ e
      exact add_left_cancel (Prod.mk.inj e).1

/-- Step 2. `N ≥ n^(5/2) / 100`, written with squares. -/
lemma step2 {A : Finset ℝ} (hn : 2 ≤ A.card) :
    (A.card : ℝ) ^ 5 / 100 ^ 2 ≤ ((points A).card : ℝ) ^ 2 := by
  obtain ⟨-, hL, isL, rich⟩ := step1 A
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hP : 1 ≤ (points A).card := card_pos.mpr ((hne.add hne).product (hne.mul hne))
  have hL1 : 1 ≤ (lines A).card := le_trans (Nat.mul_pos (by omega) (by omega)) hL
  have key := one_term_large (points A) (lines A) isL A.card hP hL1 rich
  have hL' : (A.card : ℝ) * (A.card - 1) ≤ (lines A).card := by
    have : ((A.card * (A.card - 1) : ℕ) : ℝ) ≤ (lines A).card := by exact_mod_cast hL
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
  have hn' : (2 : ℝ) ≤ A.card := by exact_mod_cast hn
  have hL0 : (0 : ℝ) < (lines A).card := by exact_mod_cast hL1
  have hN0 : (0 : ℝ) < (points A).card := by exact_mod_cast hP
  set n : ℝ := (A.card : ℝ)
  set l : ℝ := ((lines A).card : ℝ)
  set N : ℝ := ((points A).card : ℝ)
  have half : n / 2 ≤ n - 1 := by linarith
  have half0 : 0 ≤ n / 2 := by linarith
  rcases key with c | c
  · -- the term `4 N` is large
    have h1 : n * (n - 1) ^ 2 / 8 ≤ N := by
      have := mul_le_mul_of_nonneg_left hL' (by linarith : 0 ≤ n - 1)
      nlinarith
    have h2 : n ^ 3 / 32 ≤ N := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ half0 half 2) (by linarith : 0 ≤ n)
      nlinarith
    calc n ^ 5 / 100 ^ 2 ≤ (n ^ 3 / 32) ^ 2 := by
          have : n ^ 5 * 1 ≤ n ^ 5 * n := by gcongr; linarith
          nlinarith [pow_pos (by linarith : 0 < n) 5]
      _ ≤ N ^ 2 := by gcongr
  · -- the term with the power is large
    have h1 : ((n - 1) * l / 8) ^ 3 ≤ (l * N) ^ 2 := by
      rw [← cube (by positivity : 0 ≤ l * N)]
      exact pow_le_pow_left₀ (by have : 0 ≤ n - 1 := by linarith
                                 positivity) (by linarith) 3
    have h2 : (n - 1) ^ 3 * l / 8 ^ 3 ≤ N ^ 2 := by
      have : l ^ 2 * ((n - 1) ^ 3 * l / 8 ^ 3) ≤ l ^ 2 * N ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h3 : n * (n - 1) ^ 4 / 8 ^ 3 ≤ N ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL' (pow_nonneg (by linarith : 0 ≤ n - 1) 3)
      nlinarith
    have h4 : n * (n / 2) ^ 4 ≤ n * (n - 1) ^ 4 := by gcongr
    have : n ^ 5 / 100 ^ 2 ≤ n * (n / 2) ^ 4 / 8 ^ 3 := by
      have := pow_pos (by linarith : 0 < n) 5
      ring_nf at this ⊢
      linarith
    linarith

/-- geo.incidence.sums-products.proof. A set of `n ≥ 2` real numbers has at least `n^(5/4) / 10`
sums or at least so many products. -/
theorem sums_products (A : Finset ℝ) (hn : 2 ≤ A.card) :
    (A.card : ℝ) ^ (5 / 4 : ℝ) / 10 ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  have h := step2 hn
  have e : ((points A).card : ℝ) = (A + A).card * (A * A).card := by
    exact_mod_cast (step1 A).1
  set M := max ((A + A).card : ℝ) ((A * A).card : ℝ)
  have hM : 0 ≤ M := le_max_of_le_left (Nat.cast_nonneg _)
  have larger : ((points A).card : ℝ) ≤ M ^ 2 := by
    rw [e, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hM
  have p : ((A.card : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = (A.card : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_natCast _ 5]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hM ?_
  calc ((A.card : ℝ) ^ (5 / 4 : ℝ) / 10) ^ 4 = (A.card : ℝ) ^ 5 / 100 ^ 2 := by
        rw [div_pow, p]; norm_num
    _ ≤ ((points A).card : ℝ) ^ 2 := h
    _ ≤ (M ^ 2) ^ 2 := by gcongr
    _ = M ^ 4 := by ring

/-- The remark: a finite field with `n` elements has only `n` sums and `n` products. -/
theorem finite_field (K : Type*) [Field K] [Fintype K] :
    ((univ : Finset K) + univ).card = Fintype.card K ∧
      ((univ : Finset K) * univ).card = Fintype.card K := by
  constructor
  · rw [← card_univ]; congr 1
    exact eq_univ_of_forall fun x => mem_add.mpr ⟨x, mem_univ _, 0, mem_univ _, add_zero x⟩
  · rw [← card_univ]; congr 1
    exact eq_univ_of_forall fun x => mem_mul.mpr ⟨x, mem_univ _, 1, mem_univ _, mul_one x⟩

end Arche.Lessons.Next.N10Incidence.SumsProducts
