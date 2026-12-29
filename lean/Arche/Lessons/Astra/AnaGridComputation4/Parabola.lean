import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.AnaGridComputation4.Parabola
open Finset

def front (s : Finset ℤ) (a : ℤ → ℝ) (j : ℤ) := ∑ m ∈ s, if j ≤ m then a m else 0
def q (m : ℤ) : ℝ := (m:ℝ)^2 - m

lemma telescope (L U m : ℤ) (hl : L ≤ m) (hu : m ≤ U) :
    (∑ j ∈ Ico L U, if j < m then 2*(j:ℝ) else 0) = q m - q L := by
  induction m, hl using Int.leInduction with
  | base =>
    rw [sub_self]
    exact sum_eq_zero fun j hj => ite_eq_right (not_lt.mpr (mem_Ico.mp hj).1)
  | succ m hm ih =>
    have h : m ∈ Ico L U := mem_Ico.mpr ⟨hm, by omega⟩
    have e (j : ℤ) : (if j < m+1 then 2*(j:ℝ) else 0) =
        (if j < m then 2*(j:ℝ) else 0) + (if m = j then 2*(j:ℝ) else 0) := by
      split_ifs <;> first | omega | ring
    simp_rw [e]
    rw [sum_add_distrib, ih (by omega), sum_ite_eq_of_mem _ _ _ h]
    unfold q
    push_cast
    ring

lemma total (s : Finset ℤ) (a : ℤ → ℝ) (L U : ℤ)
    (hs : ∀ m ∈ s, L ≤ m ∧ m ≤ U) :
    (∑ j ∈ Ico L U, 2*(j:ℝ) * front s a (j+1)) =
      ∑ m ∈ s, (q m - q L)*a m := by
  unfold front
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← telescope L U m (hs m hm).1 (hs m hm).2, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_ite, ite_mul]

lemma escape (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (s : Finset ℤ) (a : ℤ → ℝ) (h0 : ∑ m ∈ s, a m = 1)
    (h1 : ∑ m ∈ s, (m:ℝ)*a m = r) (h2 : ∑ m ∈ s, (m:ℝ)^2*a m = r^2) :
    ∃ j, front s a j < 0 ∨ 1 < front s a j := by
  by_contra! h
  obtain ⟨l, hl⟩ := s.bddBelow
  obtain ⟨u, hu⟩ := s.bddAbove
  let L := min l 0
  let U := max u 0
  have hh := total s a L U fun m hm =>
    ⟨(min_le_left _ _).trans (hl hm), (hu hm).trans (le_max_left _ _)⟩
  have cmp : (∑ j ∈ Ico L U, if j < 0 then 2*(j:ℝ) else 0) ≤
      ∑ j ∈ Ico L U, 2*(j:ℝ) * front s a (j+1) := by
    refine sum_le_sum fun j _ => ?_
    split
    · simpa using mul_le_mul_of_nonpos_left (h (j+1)).2 (show 2*(j:ℝ) ≤ 0 by norm_cast; omega)
    · exact mul_nonneg (by norm_cast; omega) (h _).1
  rw [telescope _ _ _ (min_le_right _ _) (le_max_right _ _), hh] at cmp
  simp only [q, sub_mul, sum_sub_distrib, ← mul_sum, h0, h1, h2, Int.cast_zero] at cmp
  nlinarith


def step (r x y z : ℝ) := r*(1+r)/2*x + (1-r^2)*y - r*(1-r)/2*z

open Complex in
def factor (r t : ℝ) : ℂ := 1 - I*r*Real.sin t - (r:ℂ)^2*(1-Real.cos t)

open Complex in
theorem certificate (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (∀ a b c x h : ℝ, let p := fun u => a*u^2 + b*u + c
      step r (p (x-h)) (p x) (p (x+h)) = p (x-r*h)) ∧
    (∀ t : ℝ, (r:ℂ)*(1+r)/2 * exp (-(t:ℂ)*I) + (1-(r:ℂ)^2) -
      (r:ℂ)*(1-r)/2 * exp (t*I) = factor r t ∧ ‖factor r t‖ ≤ 1) ∧
    (step (1/2) 1 1 0 = 9/8 ∧ (1:ℝ) < 9/8) ∧
    (r < 1 → ∀ (s : Finset ℤ) (a : ℤ → ℝ), (∑ m ∈ s, a m) = 1 →
      (∑ m ∈ s, (m:ℝ)*a m) = r → (∑ m ∈ s, (m:ℝ)^2*a m) = r^2 →
      ∃ j, front s a j < 0 ∨ 1 < front s a j) := by
  refine ⟨?_, ?_, by norm_num [step], escape r hr⟩
  · intro a b c x h
    dsimp [step]
    ring
  intro t
  constructor
  · rw [exp_mul_I, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin]
    unfold factor
    ring
  · have hs : ‖factor r t‖^2 = 1-r^2*(1-r^2)*(1-Real.cos t)^2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp [factor, pow_two, -ofReal_sin, -ofReal_cos]
      linear_combination r^2 * Real.sin_sq_add_cos_sq t
    have hh : 0 ≤ r^2*(1-r^2)*(1-Real.cos t)^2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (sq_nonneg _)
    nlinarith

end Arche.Lessons.Astra.AnaGridComputation4.Parabola
