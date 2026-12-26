import Arche.Lessons.Next.C4Numeric.Rounds

/-!
`lin.numeric.dominant`: Jacobi and Gauss–Seidel for a matrix with a dominant diagonal.
-/

set_option autoImplicit false

open Matrix Finset
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.Dominant

open Arche.Lessons.Next.C4Numeric.Iteration Arche.Lessons.Next.C4Numeric.Rounds

variable {n : ℕ}

/-- `q`, the greatest of the numbers `(1/|a_ii|) ∑_{j ≠ i} |a_ij|`. The norm of `Fin n → ℂ` is
the greatest absolute value of an entry. -/
def ratio (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨆ i, ‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖

variable {A : Matrix (Fin n) (Fin n) ℂ}

lemma row_le (i : Fin n) : ‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖ ≤ ratio A :=
  le_ciSup (f := fun i => ‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖)
    (Set.finite_range _).bddAbove i

lemma ratio_nonneg : 0 ≤ ratio A :=
  Real.iSup_nonneg fun _ => by positivity

/-- A row whose other unknowns are at most `d` gives a value at most `q d`. -/
lemma row_bound (i : Fin n) (y : Fin n → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hy : ∀ j ∈ univ.erase i, ‖y j‖ ≤ d) :
    ‖-(A i i)⁻¹ * ∑ j ∈ univ.erase i, A i j * y j‖ ≤ ratio A * d := by
  rw [norm_mul, norm_neg, norm_inv]
  calc ‖A i i‖⁻¹ * ‖∑ j ∈ univ.erase i, A i j * y j‖
      ≤ ‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖ * d := by
        gcongr
        refine norm_sum_le_of_le _ fun j hj => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy j hj) (norm_nonneg _)
    _ = (‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖) * d := by rw [← sum_mul, mul_assoc]
    _ ≤ ratio A * d := mul_le_mul_of_nonneg_right (row_le i) hd

/-- Step 1: Jacobi's method. -/
lemma jacobi_le (hA : ∀ i, A i i ≠ 0) (x : Fin n → ℂ) : ‖jacobiG A *ᵥ x‖ ≤ ratio A * ‖x‖ := by
  have hz : IsJacobi A 0 x (jacobiG A *ᵥ x) := (isJacobi_iff hA _ _ _).mpr (by simp)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ratio_nonneg (norm_nonneg x))).mpr fun i => ?_
  have := row_bound (A := A) i x (norm_nonneg x) fun j _ => norm_le_pi_norm x j
  have e : (jacobiG A *ᵥ x) i = -(A i i)⁻¹ * ∑ j ∈ univ.erase i, A i j * x j := by
    rw [hz i, Pi.zero_apply]
    ring
  rwa [e]

/-- Step 2: the method of Gauss and Seidel, by induction on the place `i`. -/
lemma seidel_le (hA : ∀ i, A i i ≠ 0) (hq : ratio A < 1) (x : Fin n → ℂ) :
    ‖seidelG A *ᵥ x‖ ≤ ratio A * ‖x‖ := by
  set z := seidelG A *ᵥ x with hzdef
  have hz : IsSeidel A 0 x z := (isSeidel_iff hA _ _ _).mpr (by simp [hzdef])
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ratio_nonneg (norm_nonneg x))).mpr fun i => ?_
  induction i using WellFoundedLT.induction with
  | _ i ih => ?_
  -- the numbers in the `i`th row: new before `i`, old after `i`
  let y : Fin n → ℂ := fun j => if j < i then z j else x j
  have hy : ∀ j ∈ univ.erase i, ‖y j‖ ≤ ‖x‖ := by
    intro j _
    by_cases h : j < i
    · simp only [y, h, ite_true]
      exact (ih j h).trans (mul_le_of_le_one_left (norm_nonneg x) hq.le)
    · simp only [y, h, ite_false]
      exact norm_le_pi_norm x j
  have e : z i = -(A i i)⁻¹ * ∑ j ∈ univ.erase i, A i j * y j := by
    have s := sum_split i fun j => A i j * y j
    rw [← add_sum_erase univ _ (mem_univ i)] at s
    have s1 : ∑ j ∈ univ.filter (· < i), A i j * y j = ∑ j ∈ univ.filter (· < i), A i j * z j :=
      sum_congr rfl fun j hj => by simp [y, (mem_filter.mp hj).2]
    have s2 : ∑ j ∈ univ.filter (i < ·), A i j * y j = ∑ j ∈ univ.filter (i < ·), A i j * x j :=
      sum_congr rfl fun j hj => by simp [y, (mem_filter.mp hj).2.not_gt]
    rw [s1, s2] at s
    rw [hz i, Pi.zero_apply]
    linear_combination (A i i)⁻¹ * s
  rw [e]
  exact row_bound i y (norm_nonneg x) hy

/-- Step 3, first half: a step that shrinks distances has exactly one fixed point. -/
lemma unique_fixed (G : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) {q : ℝ} (h0 : 0 ≤ q)
    (hq : q < 1) (hG : ∀ x, ‖G *ᵥ x‖ ≤ q * ‖x‖) : ∃! x, x = G *ᵥ x + c := by
  have contr : ContractingWith ⟨q, h0⟩ (fun x => G *ᵥ x + c) := by
    refine ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mulVec_sub]
    exact hG _
  exact ⟨_, contr.fixedPoint_isFixedPt.symm, fun y hy => contr.fixedPoint_unique hy.symm⟩

/-- Step 3, second half: the inequality applied `k` times. -/
lemma speed {G : Matrix (Fin n) (Fin n) ℂ} {c : Fin n → ℂ} {q : ℝ} (h0 : 0 ≤ q)
    (hG : ∀ x, ‖G *ᵥ x‖ ≤ q * ‖x‖) {x : Fin n → ℂ} (hx : x = G *ᵥ x + c)
    {y : ℕ → Fin n → ℂ} (hy : IsRep G c y) (k : ℕ) : ‖y k - x‖ ≤ q ^ k * ‖y 0 - x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y (k + 1) - x = G *ᵥ (y k - x) := by
      conv_lhs => rw [hy k, hx]
      rw [add_sub_add_right_eq_sub, ← mulVec_sub]
    rw [e, pow_succ', mul_assoc]
    exact (hG _).trans (mul_le_mul_of_nonneg_left ih h0)

/-- lin.numeric.dominant.proof. The first four parts say that both methods are repetitions
`x' = G x + c` with `G = M⁻¹ H`, `c = M⁻¹ b`, `A = M - H`; the others are the theorem. -/
theorem dominant (hn : 1 ≤ n) (hA : ∀ i, A i i ≠ 0) (b : Fin n → ℂ) :
    IsUnit (jacobiM A) ∧ IsUnit (seidelM A) ∧
    (∀ x x', IsJacobi A b x x' ↔ x' = jacobiG A *ᵥ x + (jacobiM A)⁻¹ *ᵥ b) ∧
    (∀ x x', IsSeidel A b x x' ↔ x' = seidelG A *ᵥ x + (seidelM A)⁻¹ *ᵥ b) ∧
    ((∀ i, ‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖ ≤ ratio A) ∧
      ∃ i, ‖A i i‖⁻¹ * ∑ j ∈ univ.erase i, ‖A i j‖ = ratio A) ∧
    (ratio A < 1 →
      (∀ x, ‖jacobiG A *ᵥ x‖ ≤ ratio A * ‖x‖) ∧ (∀ x, ‖seidelG A *ᵥ x‖ ≤ ratio A * ‖x‖) ∧
      ∃ x, A *ᵥ x = b ∧ (∀ x', A *ᵥ x' = b → x' = x) ∧
        (∀ y : ℕ → Fin n → ℂ, (∀ k, IsJacobi A b (y k) (y (k + 1))) →
          ∀ k, ‖y k - x‖ ≤ ratio A ^ k * ‖y 0 - x‖) ∧
        (∀ y : ℕ → Fin n → ℂ, (∀ k, IsSeidel A b (y k) (y (k + 1))) →
          ∀ k, ‖y k - x‖ ≤ ratio A ^ k * ‖y 0 - x‖)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨isUnit_jacobiM hA, isUnit_seidelM hA, isJacobi_iff hA b, isSeidel_iff hA b,
    ⟨row_le, exists_eq_ciSup_of_finite⟩, fun hq => ⟨jacobi_le hA, seidel_le hA hq, ?_⟩⟩
  obtain ⟨x, hx, ux⟩ := unique_fixed _ ((jacobiM A)⁻¹ *ᵥ b) ratio_nonneg hq (jacobi_le hA)
  have sol := (jacobi_fixed_iff hA b x).mp ((isJacobi_iff hA _ _ _).mpr hx)
  refine ⟨x, sol, fun x' h' => ux x' ((isJacobi_iff hA _ _ _).mp ((jacobi_fixed_iff hA b x').mpr h')),
    fun y hy => ?_, fun y hy => ?_⟩
  · exact speed ratio_nonneg (jacobi_le hA) hx fun k => (isJacobi_iff hA _ _ _).mp (hy k)
  · exact speed ratio_nonneg (seidel_le hA hq)
      ((isSeidel_iff hA _ _ _).mp ((seidel_fixed_iff hA b x).mpr sol))
      fun k => (isSeidel_iff hA _ _ _).mp (hy k)

end Arche.Lessons.Next.C4Numeric.Dominant
