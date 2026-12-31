import Mathlib

set_option autoImplicit false
open scoped RealInnerProductSpace
noncomputable section

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Corners

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Index := Fin 3 × Bool × Bool

def turn (i : Fin 3) (a b : ℝ) : Point :=
  ![(!₂[0, a, b] : Point), !₂[a, b, 0], !₂[b, 0, a]] i

def sign (b : Bool) : ℝ := if b then 1 else -1

def raw (t : ℝ) (i : Index) : Point :=
  turn i.1 (sign i.2.1) (sign i.2.2 * t)

theorem same (i : Fin 3) (a b c d : ℝ) :
    ⟪turn i a b, turn i c d⟫ = a * c + b * d := by
  fin_cases i <;> simp [turn, PiLp.inner_apply, Fin.sum_univ_succ, mul_comm, add_comm]

theorem different (i j : Fin 3) (h : i ≠ j) (a b c d : ℝ) :
    ⟪turn i a b, turn j c d⟫ = a * d ∨ ⟪turn i a b, turn j c d⟫ = b * c := by
  fin_cases i <;> fin_cases j <;> simp_all [turn, PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

theorem length (t : ℝ) (i : Index) : ⟪raw t i, raw t i⟫ = 1 + t ^ 2 := by
  rcases i with ⟨i, a, b⟩
  unfold raw
  rw [same]
  cases a <;> cases b <;> simp [sign, sq]

theorem bound (t : ℝ) (ht : 1 ≤ t) (ht' : t ^ 2 ≤ t + 1)
    (i j : Index) (h : i ≠ j) : ⟪raw t i, raw t j⟫ ≤ t := by
  rcases i with ⟨i, a, b⟩
  rcases j with ⟨j, c, d⟩
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [raw, same, sign] at h ⊢ <;> nlinarith
  · unfold raw
    rcases different i j hij (sign a) (sign b * t) (sign c) (sign d * t) with he | he
    · rw [he]
      cases a <;> cases d <;> simp [sign] <;> linarith
    · rw [he]
      cases b <;> cases c <;> simp [sign] <;> linarith

def corner (t : ℝ) (i : Index) : Point :=
  (Real.sqrt (1 + t ^ 2))⁻¹ • raw t i

theorem dot (t : ℝ) (i j : Index) :
    ⟪corner t i, corner t j⟫ = ⟪raw t i, raw t j⟫ / (1 + t ^ 2) := by
  rw [corner, corner, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]

theorem unit (t : ℝ) (i : Index) : ‖corner t i‖ = 1 := by
  have he := dot t i i
  rw [length, div_self (by positivity), real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (corner t i)]

theorem certificate :
    ∃ x y : Fin 12 → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖x i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ < 1 / 2) ∧
      (∀ i, ‖y i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪y i, y j⟫ ≤ 1 / 2) ∧
      (∃ i j, ⟪y i, y j⟫ = 1 / 2) := by
  let e : Fin 12 ≃ Index := Fintype.equivOfCardEq (by simp [Index])
  let t := (1 + Real.sqrt 5) / 2
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 1 < t := by unfold t; nlinarith [Real.sqrt_nonneg 5]
  have hsq : t ^ 2 = t + 1 := by unfold t; nlinarith
  refine ⟨fun i => corner t (e i), fun i => corner 1 (e i),
    fun _ => unit _ _, ?_, fun _ => unit _ _, ?_, ?_⟩
  · intro i j hij
    rw [dot, div_lt_iff₀ (by positivity)]
    exact lt_of_le_of_lt (bound t ht.le hsq.le _ _ (e.injective.ne hij)) (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht)])
  · intro i j hij
    rw [dot, div_le_iff₀ (by positivity)]
    exact le_trans (bound 1 le_rfl (by norm_num) _ _ (e.injective.ne hij)) (by norm_num)
  · refine ⟨e.symm (1, true, true), e.symm (2, true, true), ?_⟩
    simp only [e.apply_symm_apply, dot]
    norm_num [raw, turn, sign, PiLp.inner_apply, Fin.sum_univ_succ]

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Corners
