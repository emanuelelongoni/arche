import Mathlib

namespace Arche.Lessons.Astra.ClaimsNearest1.Means
open Finset
noncomputable section

section Guess
variable {P A : Type*} [Fintype P] [DecidableEq A]

def mean (a : P → A) (h : P → ℝ) (y : A) : ℝ :=
  (∑ i with a i = y, h i) / (univ.filter fun i => a i = y).card

lemma average_gap (a : P → A) (h : P → ℝ) (g : A → ℝ) :
    (∑ i, (h i - g (a i))^2) = (∑ i, (h i - mean a h (a i))^2) +
      ∑ i, (mean a h (a i) - g (a i))^2 := by
  have orth : (∑ i, (h i - mean a h (a i)) * (mean a h (a i) - g (a i))) = 0 := by
    rw [← sum_fiberwise_of_maps_to (t := univ.image a) (g := a)
      (fun i hi => mem_image_of_mem a hi)]
    apply sum_eq_zero
    intro y hy
    have hn : ((univ.filter fun i => a i = y).card : ℝ) ≠ 0 := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact_mod_cast (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩).ne'
    calc
      _ = ∑ i with a i = y, (h i - mean a h y) * (mean a h y - g y) := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = 0 := by
        rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mean,
          mul_div_cancel₀ _ hn, sub_self, zero_mul]
  calc
    _ = ∑ i, ((h i - mean a h (a i))^2 + (mean a h (a i) - g (a i))^2 +
          2*((h i - mean a h (a i)) * (mean a h (a i) - g (a i)))) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, orth, mul_zero, add_zero]

theorem guess (a : P → A) (h : P → ℝ) (g : A → ℝ) :
    (∀ f : A → ℝ, (∑ i, (h i - g (a i))^2) ≤ ∑ i, (h i - f (a i))^2) ↔
    ∀ y ∈ Set.range a, g y = mean a h y := by
  constructor
  · intro hg
    specialize hg (mean a h)
    rw [average_gap a h g, add_le_iff_nonpos_right] at hg
    have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (le_antisymm hg (sum_nonneg fun _ _ => sq_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (he i (mem_univ _)))).symm
  · intro he f
    have hg (i : P) := he (a i) ⟨i,rfl⟩
    simp_rw [hg]
    rw [average_gap a h f]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end Guess

section Tables
variable {m n : ℕ}

def Balanced (w : Fin m → Fin n → ℝ) : Prop :=
  (∀ i, ∑ j, w i j = 0) ∧ (∀ j, ∑ i, w i j = 0)

def energy (w : Fin m → Fin n → ℝ) : ℝ := ∑ i, ∑ j, w i j ^ 2

lemma nonneg (w : Fin m → Fin n → ℝ) : 0 ≤ energy w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma split (w : Fin m → Fin n → ℝ) (hw : Balanced w) (r : Fin m → ℝ) (c : Fin n → ℝ) :
    energy (fun i j => w i j + (r i + c j)) =
      energy w + energy (fun i j => r i + c j) := by
  have hr : (∑ i, ∑ j, w i j * r i) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [← sum_mul, hw.1, zero_mul]
  have hc : (∑ i, ∑ j, w i j * c j) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul, hw.2, zero_mul]
  calc
    _ = ∑ i, ∑ j, (w i j ^ 2 + (r i + c j)^2 + 2 * (w i j * r i) + 2 * (w i j * c j)) := by
      unfold energy
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [energy, sum_add_distrib, ← mul_sum, hr, hc, mul_zero, add_zero]

def row (a : Fin m → Fin n → ℝ) (i : Fin m) := (∑ j, a i j) / n
def col (a : Fin m → Fin n → ℝ) (j : Fin n) := (∑ i, a i j) / m
def grand (a : Fin m → Fin n → ℝ) := (∑ i, ∑ j, a i j) / (m*n : ℝ)
def center (a : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :=
  a i j - row a i - col a j + grand a

lemma centered (a : Fin m → Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) :
    Balanced (center a) := by
  constructor
  · intro i
    simp only [center, row, col, grand, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
    rw [sum_comm (f := fun j i => a i j)]
    field_simp
    <;> ring
  · intro j
    simp only [center, row, col, grand, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
    field_simp
    <;> ring

theorem sums (a : Fin m → Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) :
    Balanced (center a) ∧ ∀ b : Fin m → Fin n → ℝ, Balanced b →
      energy (fun i j => a i j - center a i j) ≤ energy (fun i j => a i j - b i j) := by
  have hw := centered a hm hn
  refine ⟨hw, ?_⟩
  intro b hb
  let w := fun i j => center a i j - b i j
  have hw' : Balanced w := by
    constructor
    · intro i
      simp [w, sum_sub_distrib, hw.1, hb.1]
    · intro j
      simp [w, sum_sub_distrib, hw.2, hb.2]
  have he (i) (j) : a i j - center a i j = row a i + (col a j - grand a) := by
    unfold center
    ring
  have hf (i) (j) : a i j - b i j = w i j + (row a i + (col a j - grand a)) := by
    unfold w
    linear_combination he i j
  simp_rw [he, hf]
  rw [split w hw' (row a) (fun j => col a j - grand a)]
  exact le_add_of_nonneg_left (nonneg w)
