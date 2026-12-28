import Mathlib
namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Lists
open Finset
variable {n : ℕ}

theorem pairs {R : Type*} [CommRing R] (a b : Fin n → R) :
    (∑ i, a i ^ 2) * (∑ i, b i ^ 2) - (∑ i, a i * b i) ^ 2 =
      ∑ i, ∑ j with i < j, (a i * b j - a j * b i) ^ 2 := by
  let f (i j : Fin n) := a i ^ 2 * b j ^ 2 - (a i * b i) * (a j * b j)
  let g (i j : Fin n) := if i < j then f i j else 0
  let h (i j : Fin n) := if i < j then f j i else 0
  have split (i j : Fin n) : f i j = g i j + h j i := by
    rcases lt_trichotomy i j with l|rfl|l
    · simp [g, h, l, l.not_gt]
    · simp [g, h, f]; ring
    · simp [g, h, l, l.not_gt]
  calc
    _ = ∑ i, ∑ j, f i j := by
      simp only [f, sum_sub_distrib, ← mul_sum, ← sum_mul, sq]
    _ = (∑ i, ∑ j, g i j) + ∑ j, ∑ i, h j i := by
      simp only [split, sum_add_distrib]
      rw [sum_comm (f := fun i j => h j i)]
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases l : i < j
      · simp [g, h, f, l]; ring
      · simp [g, h, l]

variable (a b : Fin n → ℝ)

private theorem expand (t : ℝ) :
    (∑ i, (a i - t * b i)^2) =
      (∑ i, a i ^ 2) - 2*t*(∑ i, a i * b i) + t^2*(∑ i, b i ^ 2) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem eq_of_error_zero (t : ℝ) (h : (∑ i, (a i - t * b i)^2) = 0) :
    a = t • b := by
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

theorem bestMultiple (hb : 0 < ∑ i, b i ^ 2) :
    let A := ∑ i, a i ^ 2
    let B := ∑ i, b i ^ 2
    let C := ∑ i, a i * b i
    let E := fun t : ℝ => ∑ i, (a i - t * b i)^2
    (∀ t, E t = A - 2*t*C + t^2*B) ∧
    (∀ t, (∀ s, E t ≤ E s) ↔ t = C/B) ∧
    E (C/B) = A - C^2/B ∧ A - C^2/B =
      (1/B) * ∑ i, ∑ j with i < j, (a i * b j - a j * b i) ^ 2 := by
  intro A B C E
  have hp : 0 < B := hb
  have he (t : ℝ) : E t = A - 2*t*C + t^2*B := expand a b t
  have hc (t : ℝ) : E t = A - C^2/B + B * (t - C/B)^2 := by
    rw [he]; field_simp; ring
  have hm : E (C/B) = A - C^2/B := by simp [hc]
  refine ⟨he, ?_, hm, ?_⟩
  · intro t
    constructor
    · intro h
      have hh := h (C/B)
      rw [hm, hc] at hh
      by_contra ht
      exact (not_lt_of_ge hh) (lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))))
    · rintro rfl s
      rw [hm, hc]
      exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))
  · rw [← pairs]
    change A - C^2/B = (1/B)*(A*B-C^2)
    field_simp

theorem sizeOne (ha : (∑ i, a i ^ 2) = 1) (hb : (∑ i, b i ^ 2) = 1) :
    let C := ∑ i, a i * b i
    |C| ≤ ∑ i, |a i * b i| ∧ (∑ i, |a i * b i|) ≤ 1 ∧ (|C| = 1 → a = C • b) := by
  intro C
  refine ⟨abs_sum_le_sum_abs _ _, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (1/2 : ℝ) * (a i^2 + b i^2) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)]
      _ = 1 := by rw [← mul_sum, sum_add_distrib, ha, hb]; norm_num
  · intro h
    apply eq_of_error_zero
    rw [expand, ha, hb]
    change 1 - 2*C*C + C^2*1 = 0
    nlinarith [sq_abs C]

private theorem positive (ha : a ≠ 0) : 0 < ∑ i, a i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

theorem quotient (ha : a ≠ 0) (hb : b ≠ 0) :
    let A := ∑ i, a i ^ 2
    let B := ∑ i, b i ^ 2
    let C := ∑ i, a i * b i
    let q := C / (Real.sqrt A * Real.sqrt B)
    (-1) ≤ q ∧ q ≤ 1 ∧ (q = 1 ↔ ∃ t : ℝ, 0 < t ∧ a = t • b) := by
  intro A B C q
  have hA : 0 < A := positive a ha
  have hB : 0 < B := positive b hb
  let d := Real.sqrt A * Real.sqrt B
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = A * B := by unfold d; rw [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  have hcs : C^2 ≤ A * B := by
    apply sub_nonneg.mp
    rw [show A * B - C^2 = _ from pairs a b]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have bound : |C| ≤ d := by nlinarith [sq_abs C]
  change -1 ≤ C/d ∧ C/d ≤ 1 ∧ (C/d = 1 ↔ _)
  refine ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · simpa using (abs_le.mp bound).1
  · simpa using (abs_le.mp bound).2
  rw [div_eq_one_iff_eq hd.ne']
  constructor
  · intro he
    refine ⟨C/B, div_pos (he.symm ▸ hd) hB, eq_of_error_zero a b _ ?_⟩
    rw [expand]
    change A - 2*(C/B)*C + (C/B)^2*B = 0
    rw [he]
    field_simp
    nlinarith
  · rintro ⟨t, ht, he⟩
    have hc : C = t*B := by
      unfold C B
      rw [he, mul_sum]
      exact sum_congr rfl fun i _ => by simp [sq, mul_assoc]
    have hsq : A = t^2*B := by
      unfold A B
      rw [he, mul_sum]
      exact sum_congr rfl fun i _ => by simp [mul_pow]
    rw [hc]
    have eq : d^2 = (t*B)^2 := by rw [hd2, hsq]; ring
    nlinarith [mul_pos ht hB]

end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Lists
