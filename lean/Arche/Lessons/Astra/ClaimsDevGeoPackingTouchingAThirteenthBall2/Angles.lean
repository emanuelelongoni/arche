import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Angles
set_option autoImplicit false

open Finset InnerProductGeometry
open scoped RealInnerProductSpace
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n N : ℕ}

def f (t : ℝ) := t * (t + 1)

private lemma lower (x : Fin N → V n) (hu : ∀ i, ‖x i‖ = 1) :
    (N:ℝ)^2 ≤ n * ∑ i, ∑ j, f ⟪x i,x j⟫ := by
  let M := fun a b => ∑ i, x i a * x i b
  have coords (u v : V n) : ⟪u,v⟫ = ∑ a, u a * v a := by
    simp [PiLp.inner_apply, mul_comm]
  have tr : ∑ a, M a a = N := by
    unfold M
    rw [sum_comm]
    simp [← coords,hu]
  have sqs : ∑ a, ∑ b, M a b ^ 2 = ∑ i, ∑ j, ⟪x i, x j⟫ ^ 2 := by
    simp only [M, coords, sq, sum_mul_sum]
    conv_lhs =>
      rw [← Fintype.sum_prod_type']
      arg 2
      ext a
      rw [← Fintype.sum_prod_type']
    conv_rhs =>
      rw [← Fintype.sum_prod_type']
      arg 2
      ext i
      rw [← Fintype.sum_prod_type']
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => M a a)
  rw [tr, card_univ, Fintype.card_fin] at cs
  have lin : (∑ i, ∑ j, ⟪x i, x j⟫) = ‖∑ i, x i‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    exact sum_comm
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp only [f, mul_add, mul_one, ← sq, sum_add_distrib, lin, ← sqs]
  exact (sum_le_sum fun a _ => single_le_sum (f := fun b => M a b ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The constant term of the score is 1/n. The estimate is written
without division, so it works in every positive dimension. -/
theorem which_angles (hn : 0 < n) (x : Fin N → V n) (hu : ∀ i, ‖x i‖ = 1)
    (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 0) :
    N ≤ 2*n ∧ (N = 2*n →
      (∑ i, ∑ j, f ⟪x i,x j⟫) = 2*N ∧
      ∀ i j, i ≠ j → f ⟪x i,x j⟫ = 0 ∧
        ((⟪x i,x j⟫ = 0 ∧ angle (x i) (x j) = π/2) ∨
         (⟪x i,x j⟫ = -1 ∧ angle (x i) (x j) = π))) := by
  let g (i j : Fin N) : ℝ := if i = j then 2 else 0
  have dom (i j : Fin N) : f ⟪x i,x j⟫ ≤ g i j := by
    unfold g
    split
    · subst j
      norm_num [f,hu]
    · have h := abs_real_inner_le_norm (x i) (x j)
      rw [hu,hu,mul_one] at h
      exact mul_nonpos_of_nonpos_of_nonneg (sep i j ‹_›) (by linarith [(abs_le.mp h).1])
  have tot : ∑ i, ∑ j, g i j = 2*N := by simp [g,mul_comm]
  have high := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => dom i j
  have low := lower x hu
  have bd := low.trans (mul_le_mul_of_nonneg_left (high.trans_eq tot) (Nat.cast_nonneg _))
  constructor
  · have le : (N:ℝ) ≤ 2*n := by
      by_contra! h
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast le
  intro eq
  have hn' : 0 < (n:ℝ) := by positivity
  have eqs := le_antisymm high (by
    apply le_of_mul_le_mul_left _ hn'
    rw [tot]
    refine le_trans (le_of_eq ?_) low
    rw [eq]
    push_cast
    ring)
  refine ⟨eqs.trans tot, fun i j ne => ?_⟩
  have row := (sum_eq_sum_iff_of_le (fun i _ => sum_le_sum fun j _ => dom i j)).mp
    eqs i (mem_univ _)
  have cell := (sum_eq_sum_iff_of_le (fun j _ => dom i j)).mp row j (mem_univ _)
  have hz : f ⟪x i,x j⟫ = 0 := by simpa [g,ne] using cell
  refine ⟨hz, ?_⟩
  rcases mul_eq_zero.mp hz with h|h
  · left
    exact ⟨h,by simp [angle,h]⟩
  · right
    have e : ⟪x i,x j⟫ = -1 := by linarith
    exact ⟨e,by simp [angle,e,hu]⟩

/-- Both possibilities occur together at equality, even in dimension two. -/
theorem certificate :
    (∀ {n N : ℕ} (_ : 0 < n) (x : Fin N → V n) (_ : ∀ i, ‖x i‖ = 1)
      (_ : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 0),
    N ≤ 2*n ∧ (N = 2*n →
      (∑ i, ∑ j, f ⟪x i,x j⟫) = 2*N ∧
      ∀ i j, i ≠ j → f ⟪x i,x j⟫ = 0 ∧
        ((⟪x i,x j⟫ = 0 ∧ angle (x i) (x j) = π/2) ∨
         (⟪x i,x j⟫ = -1 ∧ angle (x i) (x j) = π)))) ∧
    f (-1/2) = -1/4 ∧
    ∃ x : Fin 4 → V 2, (∀ i, ‖x i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 0) ∧
      ⟪x 0,x 1⟫ = 0 ∧ ⟪x 0,x 2⟫ = -1 := by
  let x : Fin 4 → V 2 := ![!₂[1,0], !₂[0,1], !₂[-1,0], !₂[0,-1]]
  have pair (i j : Fin 4) : ⟪x i,x j⟫ = x i 0 * x j 0 + x i 1 * x j 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  refine ⟨@which_angles, by norm_num [f], x, ?_, ?_, ?_, ?_⟩
  · intro i
    have h : ‖x i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,pair]
      fin_cases i <;> norm_num [x]
    nlinarith [norm_nonneg (x i)]
  · intro i j h
    rw [pair]
    fin_cases i <;> fin_cases j <;> norm_num [x] at *
  · rw [pair]; norm_num [x]
  · rw [pair]; norm_num [x]

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Angles
