import Arche.Lessons.Control.Shared
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Steering with the least energy (`ana.control.gramian.proof`) -/
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Gramian
open Shared
variable {n m : ℕ} {T : ℝ}

/-- The matrix `W_T`, the integral of `e^{sA} B Bᵀ e^{sAᵀ}`, entry by entry. -/
def W (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ s in (0:ℝ)..T, (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) i j

/-- The map `Λ` from controls to final states. -/
def L (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (u : ℝ → V m) : V n :=
  ∫ s in (0:ℝ)..T, exp ((T - s) • A) *ᵥ (B *ᵥ u s)

/-- The control `v_y`. -/
def v (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (y : V n) (s : ℝ) : V m :=
  Bᵀ *ᵥ exp ((T - s) • Aᵀ) *ᵥ y

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- A vector that is orthogonal to everything orthogonal to the columns lies in the column space. -/
lemma mem_range_of_perp {κ : Type*} [Fintype κ] (M : Matrix (Fin n) κ ℝ) (b : V n)
    (h : ∀ y : V n, (∀ c, y ⬝ᵥ M *ᵥ c = 0) → y ⬝ᵥ b = 0) : ∃ c, M *ᵥ c = b := by
  by_contra hb
  have hb' : b ∉ LinearMap.range M.mulVecLin := fun ⟨c, hc⟩ => hb ⟨c, hc⟩
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hb'
  let y : V n := fun i => f (Pi.single i 1)
  have rep : ∀ x : V n, f x = y ⬝ᵥ x := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    simp only [map_sum, y, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (x i) : V n) = x i • Pi.single i 1 by simp [← Pi.single_smul], map_smul,
      smul_eq_mul, mul_comm]
  apply hf
  rw [rep]
  exact h y fun c => by
    rw [← rep]; exact hf' ⟨c, rfl⟩

lemma steers_iff {u : ℝ → V m} {x₀ x₁ : V n} :
    Steers A B T u x₀ x₁ ↔ IsControl T u ∧ L A B T u = x₁ - exp (T • A) *ᵥ x₀ := by
  unfold Steers state L
  rw [eq_sub_iff_add_eq']

lemma expT (t : ℝ) : (exp (t • A))ᵀ = exp (t • Aᵀ) := by
  rw [← Matrix.exp_transpose, transpose_smul]

lemma v_continuous (y : V n) : Continuous (v A B T y) := by
  have h : Continuous fun s : ℝ => exp ((T - s) • Aᵀ) :=
    (exp_continuous Aᵀ).comp (continuous_const.sub continuous_id)
  exact continuous_const.matrix_mulVec (h.matrix_mulVec continuous_const)

lemma v_control (y : V n) : IsControl T (v A B T y) :=
  IsControl.of_continuousOn (v_continuous A B y).continuousOn

lemma int_L (hT : 0 ≤ T) {u : ℝ → V m} (hu : IsControl T u) :
    IntervalIntegrable (fun s => exp ((T - s) • A) *ᵥ (B *ᵥ u s)) volume 0 T :=
  int_mulVec hT (fun i j => ((exp_entry_continuous A i j).comp
    (continuous_const.sub continuous_id)).continuousOn) ((hu.mulVec B).int hT)

/-- `Λ` is linear in the control. -/
lemma L_sub (hT : 0 ≤ T) {u w : ℝ → V m} (hu : IsControl T u) (hw : IsControl T w) :
    L A B T (fun t => u t - w t) = L A B T u - L A B T w := by
  unfold L
  rw [← intervalIntegral.integral_sub (int_L A B hT hu) (int_L A B hT hw)]
  simp only [mulVec_sub]

/-- The adjoint of `Λ`. -/
lemma dot_L (hT : 0 ≤ T) {u : ℝ → V m} (hu : IsControl T u) (y : V n) :
    y ⬝ᵥ L A B T u = ∫ s in (0:ℝ)..T, v A B T y s ⬝ᵥ u s := by
  have h := (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ y)).intervalIntegral_comp_comm
    (int_L A B hT hu)
  change _ = y ⬝ᵥ L A B T u at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change y ⬝ᵥ exp ((T - s) • A) *ᵥ B *ᵥ u s = (Bᵀ *ᵥ exp ((T - s) • Aᵀ) *ᵥ y) ⬝ᵥ u s
  rw [← expT, dotProduct_mulVec, dotProduct_mulVec, mulVec_transpose, mulVec_transpose]

lemma G_continuous (i j : Fin n) :
    Continuous fun s : ℝ => (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) i j :=
  (((exp_continuous A).matrix_mul continuous_const).matrix_mul continuous_const |>.matrix_mul
    (exp_continuous Aᵀ)).matrix_elem i j

/-- `Λ v_y = W_T y`. -/
lemma L_v (hT : 0 ≤ T) (y : V n) : L A B T (v A B T y) = W A B T *ᵥ y := by
  have e : L A B T (v A B T y) =
      ∫ s in (0:ℝ)..T, (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) *ᵥ y := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
      (fun s : ℝ => (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) *ᵥ y) T
    simp only [sub_self, sub_zero] at this
    rw [← this]
    simp only [L, v, mulVec_mulVec, Matrix.mul_assoc]
  have i : IntervalIntegrable (fun s : ℝ => (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) *ᵥ y) volume 0 T :=
    int_mulVec hT (fun i j => (G_continuous A B i j).continuousOn) intervalIntegrable_const
  rw [e]
  funext k
  rw [integral_apply i]
  simp only [mulVec, dotProduct, W, of_apply]
  simp only [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_finsetSum fun j _ =>
    ((G_continuous A B k j).mul continuous_const).intervalIntegrable _ _

/-- `yᵀ W_T y` is the energy of `v_y`. -/
lemma quad (hT : 0 ≤ T) (y : V n) :
    y ⬝ᵥ W A B T *ᵥ y = ∫ s in (0:ℝ)..T, v A B T y s ⬝ᵥ v A B T y s := by
  rw [← L_v A B hT, dot_L A B hT (v_control A B y)]

lemma dot_self_nonneg' {d : ℕ} (x : V d) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

lemma quad_nonneg (hT : 0 ≤ T) (y : V n) : 0 ≤ y ⬝ᵥ W A B T *ᵥ y := by
  rw [quad A B hT]
  exact intervalIntegral.integral_nonneg hT fun s _ => dot_self_nonneg' _

lemma W_symm : (W A B T)ᵀ = W A B T := by
  ext i j
  refine intervalIntegral.integral_congr fun s _ => ?_
  change (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) j i = _
  rw [← transpose_apply (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) i j]
  simp only [← expT, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- If `yᵀ W_T y = 0`, the function `v_y` is zero on `[0,T]`. -/
lemma v_zero (hT : 0 < T) {y : V n} (h : y ⬝ᵥ W A B T *ᵥ y = 0) : ∀ s ∈ Icc 0 T, v A B T y s = 0 := by
  rw [quad A B hT.le] at h
  have c : Continuous fun s => v A B T y s ⬝ᵥ v A B T y s :=
    (v_continuous A B y).dotProduct (v_continuous A B y)
  intro s hs
  by_contra ne
  have pos : 0 < v A B T y s ⬝ᵥ v A B T y s :=
    lt_of_le_of_ne (dot_self_nonneg' _) fun e => ne (dotProduct_self_eq_zero.mp e.symm)
  exact (intervalIntegral.integral_pos hT c.continuousOn (fun s _ => dot_self_nonneg' _)
    ⟨s, hs, pos⟩).ne' h

/-- Step 1: the set of all `Λ u` is the set of all `W_T y`. -/
lemma range_L (hT : 0 < T) (b : V n) :
    (∃ u, IsControl T u ∧ L A B T u = b) ↔ ∃ y, W A B T *ᵥ y = b := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine mem_range_of_perp _ _ fun y hy => ?_
    have z := v_zero A B hT (hy y)
    rw [dot_L A B hT.le hu, intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le hT.le] at hs
      simp [z s hs]
  · rintro ⟨y, rfl⟩
    exact ⟨_, v_control A B y, L_v A B hT.le y⟩

lemma reach_iff (hT : 0 < T) (b : V n) :
    (∃ u, Steers A B T u 0 b) ↔ ∃ y, W A B T *ᵥ y = b := by
  rw [← range_L A B hT]
  simp [steers_iff]

lemma controllable_iff_range (hT : 0 < T) :
    ControllableIn A B T ↔ ∀ b, ∃ y, W A B T *ᵥ y = b := by
  constructor
  · exact fun h b => (reach_iff A B hT b).mp (h 0 b)
  · intro h x₀ x₁
    obtain ⟨u, hu, e⟩ := (range_L A B hT _).mpr (h (x₁ - exp (T • A) *ᵥ x₀))
    exact ⟨u, (steers_iff A B).mpr ⟨hu, e⟩⟩

lemma controllable_iff (hT : 0 < T) : ControllableIn A B T ↔ IsUnit (W A B T) := by
  rw [controllable_iff_range A B hT, ← Matrix.mulVec_surjective_iff_isUnit]; rfl

/-- `ana.control.gramian.proof`: the matrix `W_T` is symmetric and positive semidefinite, its image
is the set of the states that can be reached from `0`, and the control with the least energy. -/
theorem gramian (hT : 0 < T) :
    (W A B T)ᵀ = W A B T ∧ (∀ y, 0 ≤ y ⬝ᵥ W A B T *ᵥ y) ∧
    (∀ x₁, (∃ u, Steers A B T u 0 x₁) ↔ ∃ y, W A B T *ᵥ y = x₁) ∧
    (ControllableIn A B T ↔ IsUnit (W A B T)) ∧
    (IsUnit (W A B T) → ∀ x₀ x₁ : V n,
      let z := x₁ - exp (T • A) *ᵥ x₀
      let us : ℝ → V m := fun t => Bᵀ *ᵥ exp ((T - t) • Aᵀ) *ᵥ (W A B T)⁻¹ *ᵥ z
      Steers A B T us x₀ x₁ ∧
      (∫ t in (0:ℝ)..T, us t ⬝ᵥ us t) = z ⬝ᵥ (W A B T)⁻¹ *ᵥ z ∧
      ∀ u, Steers A B T u x₀ x₁ → (∫ t in (0:ℝ)..T, u t ⬝ᵥ u t) =
        z ⬝ᵥ (W A B T)⁻¹ *ᵥ z + ∫ t in (0:ℝ)..T, (u t - us t) ⬝ᵥ (u t - us t)) := by
  refine ⟨W_symm A B, quad_nonneg A B hT.le, reach_iff A B hT, controllable_iff A B hT, ?_⟩
  intro hW x₀ x₁ z us
  -- Step 2: with `y = W⁻¹ z` the control is `v_y`
  let y := (W A B T)⁻¹ *ᵥ z
  have hy : W A B T *ᵥ y = z := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec]
  have cus : IsControl T us := v_control A B y
  have Lus : L A B T us = z := (L_v A B hT.le y).trans hy
  have energy : (∫ t in (0:ℝ)..T, us t ⬝ᵥ us t) = z ⬝ᵥ (W A B T)⁻¹ *ᵥ z := by
    have := quad A B hT.le y
    rw [hy, dotProduct_comm] at this
    exact this.symm
  refine ⟨(steers_iff A B).mpr ⟨cus, Lus⟩, energy, fun u hu => ?_⟩
  obtain ⟨cu, Lu⟩ := (steers_iff A B).mp hu
  have cd := cu.sub cus
  have orth : (∫ t in (0:ℝ)..T, us t ⬝ᵥ (u t - us t)) = 0 := by
    refine (dot_L A B hT.le cd y).symm.trans ?_
    rw [L_sub A B hT.le cu cus, Lu, Lus]; simp [z]
  rw [← energy, ← intervalIntegral.integral_add (cus.dot hT.le cus) (cd.dot hT.le cd)]
  have := intervalIntegral.integral_add ((cus.dot hT.le cus).add (cd.dot hT.le cd))
    ((cus.dot hT.le cd).const_mul 2)
  rw [intervalIntegral.integral_const_mul, orth, mul_zero, add_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (u t) (us t)]
  ring

end Arche.Lessons.Control.Gramian
