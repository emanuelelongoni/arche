import Arche.Lessons.Mechanics.Global
import Arche.Lessons.Mechanics.Vectors
import Mathlib.Tactic

/-!
Euler's equations of a free rigid body, `M' = M × N` with `N_i = M_i / I_i`: the conserved
quantities, the constant solutions, and the existence of solutions for all times.
-/

open Set
open scoped RealInnerProductSpace

namespace Arche.Lessons.Mechanics.Rigid

open Vectors Global Solutions

/-- The moments of inertia, `0 < I₁ < I₂ < I₃`. The indices here are `0, 1, 2`. -/
structure Moments (I : Fin 3 → ℝ) : Prop where
  pos : 0 < I 0
  one : I 0 < I 1
  two : I 1 < I 2

/-- The vector `N` with the components `M_i / I_i`. -/
noncomputable def angular (I : Fin 3 → ℝ) (M : E3) : E3 := WithLp.toLp 2 fun i => M i / I i

/-- The right side of Euler's equations, `M × N`. -/
noncomputable def field (I : Fin 3 → ℝ) (M : E3) : E3 := cross M (angular I M)

/-- The energy `½ ∑ M_i² / I_i`. -/
noncomputable def energy (I : Fin 3 → ℝ) (M : E3) : ℝ := 1 / 2 * ∑ i, M i ^ 2 / I i

/-- `M` solves Euler's equations on `T`. -/
def Solves (I : Fin 3 → ℝ) (T : Set ℝ) (M : ℝ → E3) : Prop :=
  ∀ t ∈ T, HasDerivWithinAt M (field I (M t)) T t

variable {I : Fin 3 → ℝ} {T : Set ℝ} {M : ℝ → E3}

/-- The equations in components. -/
lemma field_apply (I : Fin 3 → ℝ) (M : E3) :
    field I M 0 = (1 / I 2 - 1 / I 1) * M 1 * M 2 ∧
    field I M 1 = (1 / I 0 - 1 / I 2) * M 0 * M 2 ∧
    field I M 2 = (1 / I 1 - 1 / I 0) * M 0 * M 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [field, cross_zero']
    simp only [angular]
    ring
  · rw [field, cross_one']
    simp only [angular]
    ring
  · rw [field, cross_two']
    simp only [angular]
    ring

lemma Moments.pos1 (h : Moments I) : 0 < I 1 := h.pos.trans h.one
lemma Moments.pos2 (h : Moments I) : 0 < I 2 := h.pos1.trans h.two

/-- The three differences of `1/I₁ > 1/I₂ > 1/I₃`. -/
lemma Moments.diff (h : Moments I) : 0 < 1 / I 0 - 1 / I 1 ∧ 0 < 1 / I 1 - 1 / I 2 ∧
    0 < 1 / I 0 - 1 / I 2 := by
  have a := one_div_lt_one_div_of_lt h.pos h.one
  have b := one_div_lt_one_div_of_lt h.pos1 h.two
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma norm_sq (M : E3) : ‖M‖ ^ 2 = M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

/-! ### Step 1 -/

/-- `(|M|²)' = 2M · M' = 0`, for both directions of time. -/
lemma norm_const (hT : T.OrdConnected) {σ : ℝ}
    (h : ∀ t ∈ T, HasDerivWithinAt M (σ • field I (M t)) T t) :
    ∀ s ∈ T, ∀ t ∈ T, ‖M s‖ ^ 2 = ‖M t‖ ^ 2 := by
  refine constant hT fun t ht => (h t ht).norm_sq.congr_deriv ?_
  rw [real_inner_smul_right, field, inner_cross_left, mul_zero, mul_zero]

/-- `E' = N · M' = 0`. -/
lemma energy_const (hT : T.OrdConnected) (h : Solves I T M) :
    ∀ s ∈ T, ∀ t ∈ T, energy I (M s) = energy I (M t) := by
  refine constant hT fun t ht => ?_
  have d := hasDerivWithinAt_coord.mp (h t ht)
  have dE : HasDerivWithinAt (fun s => energy I (M s))
      (1 / 2 * ∑ i, 2 * M t i * field I (M t) i / I i) T t := by
    refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum fun i _ => ?_)
    simpa using ((d i).pow 2).div_const (I i)
  refine dE.congr_deriv ?_
  have z : ⟪angular I (M t), field I (M t)⟫ = 0 := inner_cross_right _ _
  rw [inner_eq] at z
  rw [Fin.sum_univ_three, ← z]
  simp only [angular]
  ring

lemma on_axis {P : E3} {i : Fin 3} (h : ∀ j : Fin 3, j = i ∨ P j = 0) : ∀ j ≠ i, P j = 0 :=
  fun j hj => (h j).resolve_left hj

/-- The right sides vanish if and only if two of the `M_i` are `0`. -/
lemma field_eq_zero (h : Moments I) (P : E3) : field I P = 0 ↔ ∃ i, ∀ j ≠ i, P j = 0 := by
  obtain ⟨a, b, c⟩ := h.diff
  obtain ⟨e0, e1, e2⟩ := field_apply I P
  constructor
  · intro z
    rw [z, PiLp.zero_apply] at e0 e1 e2
    have z0 : P 1 * P 2 = 0 := by
      have : (1 / I 1 - 1 / I 2) * (P 1 * P 2) = 0 := by linear_combination e0
      exact (mul_eq_zero.mp this).resolve_left b.ne'
    have z1 : P 0 * P 2 = 0 := by
      have : (1 / I 0 - 1 / I 2) * (P 0 * P 2) = 0 := by linear_combination -e1
      exact (mul_eq_zero.mp this).resolve_left c.ne'
    have z2 : P 0 * P 1 = 0 := by
      have : (1 / I 0 - 1 / I 1) * (P 0 * P 1) = 0 := by linear_combination e2
      exact (mul_eq_zero.mp this).resolve_left a.ne'
    by_cases h2 : P 2 = 0
    · rcases mul_eq_zero.mp z2 with h0 | h1
      · exact ⟨1, on_axis (by simp [Fin.forall_fin_succ, h0, h2])⟩
      · exact ⟨0, on_axis (by simp [Fin.forall_fin_succ, h1, h2])⟩
    · exact ⟨2, on_axis (by simp [Fin.forall_fin_succ, (mul_eq_zero.mp z1).resolve_right h2,
        (mul_eq_zero.mp z0).resolve_right h2])⟩
  · rintro ⟨i, hi⟩
    apply ext3
    · rw [e0]
      fin_cases i <;> simp [hi 1, hi 2]
    · rw [e1]
      fin_cases i <;> simp [hi 0, hi 2]
    · rw [e2]
      fin_cases i <;> simp [hi 0, hi 1]

/-- The constant solutions are the vectors on the axes. -/
lemma constant_solutions (h : Moments I) (P : E3) :
    Solves I univ (fun _ => P) ↔ ∃ i, ∀ j ≠ i, P j = 0 := by
  rw [← field_eq_zero h]
  constructor
  · intro s
    have := (s 0 (mem_univ 0)).hasDerivAt Filter.univ_mem
    exact this.unique (hasDerivAt_const 0 P)
  · intro z t _
    rw [z]
    exact hasDerivWithinAt_const t _ P

lemma field_contDiff (I : Fin 3 → ℝ) : ContDiff ℝ 1 (field I) := by
  rw [contDiff_euclidean]
  have c : ∀ i, ContDiff ℝ 1 fun M : E3 => M i := contDiff_euclidean.mp contDiff_id
  intro i
  fin_cases i
  · change ContDiff ℝ 1 fun M => field I M 0
    simp only [fun M => (field_apply I M).1]
    exact (contDiff_const.mul (c 1)).mul (c 2)
  · change ContDiff ℝ 1 fun M => field I M 1
    simp only [fun M => (field_apply I M).2.1]
    exact (contDiff_const.mul (c 0)).mul (c 2)
  · change ContDiff ℝ 1 fun M => field I M 2
    simp only [fun M => (field_apply I M).2.2]
    exact (contDiff_const.mul (c 0)).mul (c 1)

/-- As `|M|` is constant, solutions exist for all times. -/
lemma exists_solution (I : Fin 3 → ℝ) (P : E3) :
    ∃ M : ℝ → E3, M 0 = P ∧ ∀ t, HasDerivAt M (field I (M t)) t := by
  refine exists_global (field_contDiff I) fun T => ⟨‖P‖, fun τ hτ z z0 hz => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.1⟩
  have hτ' : τ ∈ Icc 0 τ := ⟨hτ.1, le_rfl⟩
  have : ‖z τ‖ ^ 2 = ‖z 0‖ ^ 2 := by
    rcases hz with hz | hz
    · exact norm_const (σ := 1) (I := I) ordConnected_Icc
        (fun s hs => by simpa using (hz s hs).2) τ hτ' 0 h0
    · exact norm_const (σ := -1) (I := I) ordConnected_Icc
        (fun s hs => by simpa using (hz s hs).2) τ hτ' 0 h0
  rw [z0] at this
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this).le

end Arche.Lessons.Mechanics.Rigid
