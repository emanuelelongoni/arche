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
      apply Nat.cast_ne_zero.mpr
      apply Nat.ne_of_gt
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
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
    ring
  · intro j
    simp only [center, row, col, grand, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
    field_simp
    ring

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

def loss (d : Fin n → Fin n → ℝ) (h : Fin n → ℝ) :=
  ∑ i, ∑ j with i < j, (d i j - h i + h j)^2

def res (d : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (i j : Fin n) :=
  d i j - h i + h j

variable (d : Fin n → Fin n → ℝ) (hd : ∀ i j, d i j = - d j i)

include hd in
lemma twice (h : Fin n → ℝ) : energy (res d h) = 2 * loss d h := by
  let p (i j : Fin n) := if i < j then (d i j - h i + h j)^2 else 0
  have pt (i j : Fin n) : res d h i j ^ 2 = p i j + p j i := by
    unfold p res
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · have he : d i i = 0 := by linarith [hd i i]
      simp [he]
    · simp only [ite_eq_right (not_lt.mpr hji.le), ite_eq_left hji, zero_add]
      rw [hd i j]
      ring
  unfold energy
  simp_rw [pt, sum_add_distrib]
  rw [sum_comm (f := fun i j => p j i), two_mul]
  simp only [loss, sum_filter, p]

include hd in
lemma zeroSum : (∑ i, row d i) = 0 := by
  have e : (∑ i, ∑ j, d i j) = -(∑ i, ∑ j, d i j) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => hd i j
  simp only [row, ← sum_div, show (∑ i, ∑ j, d i j) = 0 by linarith, zero_div]

include hd in
lemma residual (hn : 0 < n) : Balanced (res d (row d)) := by
  have h (i : Fin n) : (∑ j, res d (row d) i j) = 0 := by
    simp only [res, sum_add_distrib, sum_sub_distrib, zeroSum d hd, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [row, mul_div_cancel₀ _ (by positivity), sub_self, add_zero]
  refine ⟨h, fun j => ?_⟩
  have e (i : Fin n) : res d (row d) i j = -res d (row d) j i := by
    unfold res
    linarith [hd i j]
  simp_rw [e, sum_neg_distrib, h, neg_zero]

include hd in
lemma loss_gap (hn : 0 < n) (h : Fin n → ℝ) :
    2 * loss d h = 2 * loss d (row d) +
      energy (fun i j => (row d i - h i) + (h j - row d j)) := by
  rw [← twice d hd, ← twice d hd, ← split _ (residual d hd hn)
    (fun i => row d i - h i) (fun j => h j - row d j)]
  congr 1
  funext i j
  unfold res
  ring

include hd in
theorem pairs (hn : 0 < n) (h : Fin n → ℝ) :
    ((∑ i, h i) = 0 ∧ ∀ g : Fin n → ℝ, (∑ i, g i) = 0 → loss d h ≤ loss d g) ↔
      h = row d := by
  constructor
  · rintro ⟨hz,hmin⟩
    let w := fun i j => (row d i - h i) + (h j - row d j)
    have he : energy w = 0 := by
      refine le_antisymm ?_ (nonneg w)
      unfold w
      linarith [loss_gap d hd hn h, hmin (row d) (zeroSum d hd)]
    funext i
    have e := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg (s := univ) (fun j _ => sq_nonneg (w i j)))).mp he i (mem_univ _)
    have e' (j) := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w i j))).mp e j (mem_univ _))
    have et : (∑ j, w i j) = 0 := sum_eq_zero fun j _ => e' j
    simp only [w, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hz, zeroSum d hd] at et
    have hp : (0:ℝ) < n := by positivity
    apply (mul_left_cancel₀ hp.ne')
    linarith
  · rintro rfl
    refine ⟨zeroSum d hd, ?_⟩
    intro g _
    have e := loss_gap d hd hn g
    linarith [nonneg (fun i j => (row d i - g i) + (g j - row d j))]

end Tables
end
end Arche.Lessons.Astra.ClaimsNearest1.Means
