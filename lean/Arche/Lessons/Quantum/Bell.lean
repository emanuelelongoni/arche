import Arche.Lessons.Quantum.Shared
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! ana.quantum.bell.proof and ana.quantum.tsirelson.proof. -/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Bell

universe w

/-! ### Bell's inequality -/

/-- Step 1 for numbers: one of the terms `|b₀ + b₁|`, `|b₀ - b₁|` is small if the other is large. -/
theorem numbers {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1)
    (hb₁ : |b₁| ≤ 1) : |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 :=
  calc |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁|
      = |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| := by congr 1; ring
    _ ≤ |a₀| * |b₀ + b₁| + |a₁| * |b₀ - b₁| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |b₀ + b₁| + |b₀ - b₁| :=
        add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha₀)
          (mul_le_of_le_one_left (abs_nonneg _) ha₁)
    _ = 2 * max |b₀| |b₁| := by
        rcases abs_cases (b₀ + b₁) with h | h <;> rcases abs_cases (b₀ - b₁) with k | k <;>
        rcases abs_cases b₀ with l | l <;> rcases abs_cases b₁ with m | m <;>
        rcases max_cases |b₀| |b₁| with n | n <;> linarith
    _ ≤ 2 := by linarith [max_le hb₀ hb₁]

/-- Step 1, part (a): take the mean. -/
theorem partA {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Fin 2 → Ω → ℝ) (ma : ∀ i, Measurable (a i)) (mb : ∀ j, Measurable (b j))
    (ha : ∀ i ω, a i ω ∈ Set.Icc (-1 : ℝ) 1) (hb : ∀ j ω, b j ω ∈ Set.Icc (-1 : ℝ) 1) :
    |(∫ ω, a 0 ω * b 0 ω ∂μ) + (∫ ω, a 0 ω * b 1 ω ∂μ) + (∫ ω, a 1 ω * b 0 ω ∂μ)
      - ∫ ω, a 1 ω * b 1 ω ∂μ| ≤ 2 := by
  have int (i j : Fin 2) : Integrable (fun ω => a i ω * b j ω) μ := by
    refine Integrable.of_bound ((ma i).mul (mb j)).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_le.mpr (ha i ω)) (abs_le.mpr (hb j ω)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have e : (∫ ω, a 0 ω * b 0 ω + a 0 ω * b 1 ω + a 1 ω * b 0 ω - a 1 ω * b 1 ω ∂μ) =
      (∫ ω, a 0 ω * b 0 ω ∂μ) + (∫ ω, a 0 ω * b 1 ω ∂μ) + (∫ ω, a 1 ω * b 0 ω ∂μ)
      - ∫ ω, a 1 ω * b 1 ω ∂μ := by
    have h₂ : Integrable (fun ω => a 0 ω * b 0 ω + a 0 ω * b 1 ω) μ := (int 0 0).add (int 0 1)
    have h₃ : Integrable (fun ω => a 0 ω * b 0 ω + a 0 ω * b 1 ω + a 1 ω * b 0 ω) μ :=
      h₂.add (int 1 0)
    rw [integral_sub h₃ (int 1 1), integral_add h₂ (int 1 0), integral_add (int 0 0) (int 0 1)]
  rw [← e]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 2)
    (f := fun ω => a 0 ω * b 0 ω + a 0 ω * b 1 ω + a 1 ω * b 0 ω - a 1 ω * b 1 ω)
    (.of_forall fun ω => numbers (abs_le.mpr (ha 0 ω)) (abs_le.mpr (ha 1 ω))
      (abs_le.mpr (hb 0 ω)) (abs_le.mpr (hb 1 ω)))
  simpa using this

/-! Step 2: the four observables. -/

/-- `A₀ = Z`, `A₁ = X`. -/
def A : Fin 2 → Op (Fin 2) := ![Z, X]

/-- `B₀ = (Z + X) / √2`, `B₁ = (Z - X) / √2`. -/
def B : Fin 2 → Op (Fin 2) := ![rt⁻¹ • (Z + X), rt⁻¹ • (Z - X)]

theorem X_sq : X * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
theorem Z_sq : Z * Z = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
theorem anti : Z * X + X * Z = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z]
theorem X_herm : X.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, conjTranspose_apply]
theorem Z_herm : Z.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z, conjTranspose_apply]

theorem half : rt⁻¹ * rt⁻¹ = 2⁻¹ := by rw [← mul_inv, rt_mul]

/-- An operator that has the square 1 and is `1` or `-1` cannot anticommute with a square root of 1. -/
theorem two_of {P Q : Op (Fin 2)} (hP : P.IsHermitian) (sP : P * P = 1) (sQ : Q * Q = 1)
    (h : P * Q + Q * P = 0) : TwoValued P := by
  have no (c : ℂ) (hc : c ≠ 0) : P ≠ c • (1 : Op (Fin 2)) := by
    intro e
    rw [e, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← add_smul] at h
    have := congrArg (· * Q) h
    simp only [smul_mul_assoc, sQ, zero_mul] at this
    have := congrFun (congrFun this 0) 0
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at this
    exact hc (by linear_combination this / 2)
  refine (twoValued_iff P).mpr ⟨hP, sP, ?_, ?_⟩
  · simpa using no 1 one_ne_zero
  · simpa using no (-1) (by norm_num)

theorem B_sq (s : ℂ) (hs : s * s = 1) :
    (rt⁻¹ • (Z + s • X)) * (rt⁻¹ • (Z + s • X)) = 1 := by
  have : (Z + s • X) * (Z + s • X) = (2 : ℂ) • (1 : Op (Fin 2)) := by
    calc _ = Z * Z + (s * s) • (X * X) + s • (Z * X + X * Z) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
          abel
      _ = _ := by rw [X_sq, Z_sq, anti, hs, smul_zero, add_zero, one_smul, two_smul]
  rw [smul_mul_assoc, mul_smul_comm, this, smul_smul, smul_smul, half]
  norm_num

theorem A_two (i : Fin 2) : TwoValued (A i) := by
  fin_cases i
  · exact two_of Z_herm Z_sq X_sq anti
  · exact two_of X_herm X_sq Z_sq ((add_comm _ _).trans anti)

theorem B_two (j : Fin 2) : TwoValued (B j) := by
  have e₀ : B 0 = rt⁻¹ • (Z + (1 : ℂ) • X) := by simp [B]
  have e₁ : B 1 = rt⁻¹ • (Z + (-1 : ℂ) • X) := by simp [B, sub_eq_add_neg]
  have s₀ : B 0 * B 0 = 1 := by rw [e₀]; exact B_sq 1 (by norm_num)
  have s₁ : B 1 * B 1 = 1 := by rw [e₁]; exact B_sq (-1) (by norm_num)
  have hr : star rt⁻¹ = rt⁻¹ := by rw [star_inv₀, rt_star]
  have h₀ : (B 0).IsHermitian := by
    change (rt⁻¹ • (Z + X))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, Z_herm.eq, X_herm.eq, hr]; rfl
  have h₁ : (B 1).IsHermitian := by
    change (rt⁻¹ • (Z - X))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_sub, Z_herm.eq, X_herm.eq, hr]; rfl
  have an : B 0 * B 1 + B 1 * B 0 = 0 := by
    change (rt⁻¹ • (Z + X)) * (rt⁻¹ • (Z - X)) + (rt⁻¹ • (Z - X)) * (rt⁻¹ • (Z + X)) = 0
    have z : (Z + X) * (Z - X) + (Z - X) * (Z + X) = 0 := by
      rw [add_mul, sub_mul, mul_add, mul_add, mul_sub, mul_sub, Z_sq, X_sq]
      abel
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, z, smul_zero]
  fin_cases j
  · exact two_of h₀ s₀ s₁ an
  · exact two_of h₁ s₁ s₀ ((add_comm _ _).trans an)

theorem Z_mulVec : Z *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧ Z *ᵥ Pi.single 1 1 = -Pi.single 1 1 := by
  constructor <;> (ext i; fin_cases i <;> simp [Z])

theorem X_mulVec : X *ᵥ Pi.single 0 1 = Pi.single 1 1 ∧ X *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
  constructor <;> (ext i; fin_cases i <;> simp [X])

/-- `Z ⊗ Z` fixes the Bell state. -/
theorem ZZ : (Z ⊗ₖ Z) *ᵥ bell = bell := by
  rw [bell, mulVec_smul, mulVec_add, kronecker_mulVec_tmul, kronecker_mulVec_tmul, Z_mulVec.1,
    Z_mulVec.2]
  congr 2
  ext p
  simp [tmul]

/-- `X ⊗ X` fixes the Bell state. -/
theorem XX : (X ⊗ₖ X) *ᵥ bell = bell := by
  rw [bell, mulVec_smul, mulVec_add, kronecker_mulVec_tmul, kronecker_mulVec_tmul, X_mulVec.1,
    X_mulVec.2, add_comm]

/-- The expression is `√2 (Z ⊗ Z + X ⊗ X)`. -/
theorem expression : A 0 ⊗ₖ B 0 + A 0 ⊗ₖ B 1 + A 1 ⊗ₖ B 0 - A 1 ⊗ₖ B 1 =
    rt • (Z ⊗ₖ Z + X ⊗ₖ X) := by
  have r : rt⁻¹ + rt⁻¹ = rt := by
    have := rt_mul
    field_simp [rt_ne]
    linear_combination -this
  ext p q
  simp only [A, B, cons_val_zero, cons_val_one, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
  linear_combination (Z p.1 q.1 * Z p.2 q.2 + X p.1 q.1 * X p.2 q.2) * r

/-- Step 2, part (b). -/
theorem partB : mean (ketbra bell) (A 0 ⊗ₖ B 0) + mean (ketbra bell) (A 0 ⊗ₖ B 1)
    + mean (ketbra bell) (A 1 ⊗ₖ B 0) - mean (ketbra bell) (A 1 ⊗ₖ B 1) = ((2 * √2 : ℝ) : ℂ) := by
  have e : mean (ketbra bell) (A 0 ⊗ₖ B 0) + mean (ketbra bell) (A 0 ⊗ₖ B 1)
      + mean (ketbra bell) (A 1 ⊗ₖ B 0) - mean (ketbra bell) (A 1 ⊗ₖ B 1) =
      mean (ketbra bell) (A 0 ⊗ₖ B 0 + A 0 ⊗ₖ B 1 + A 1 ⊗ₖ B 0 - A 1 ⊗ₖ B 1) := by
    simp only [mean, mul_add, mul_sub, trace_add, trace_sub]
  have u : star bell ⬝ᵥ bell = 1 := bell_unit
  rw [e, expression, mean_ketbra, smul_mulVec, add_mulVec, ZZ, XX, dotProduct_smul,
    dotProduct_add, u, smul_eq_mul]
  push_cast
  ring

/-- ana.quantum.bell.proof. Part (a) on an arbitrary probability space, part (b), and the conclusion:
no random variables with values in `[-1, 1]` reproduce the means of the products of the outcomes. -/
theorem bell_theorem :
    (∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (a b : Fin 2 → Ω → ℝ), (∀ i, Measurable (a i)) → (∀ j, Measurable (b j)) →
      (∀ i ω, a i ω ∈ Set.Icc (-1 : ℝ) 1) → (∀ j ω, b j ω ∈ Set.Icc (-1 : ℝ) 1) →
      |(∫ ω, a 0 ω * b 0 ω ∂μ) + (∫ ω, a 0 ω * b 1 ω ∂μ) + (∫ ω, a 1 ω * b 0 ω ∂μ)
        - ∫ ω, a 1 ω * b 1 ω ∂μ| ≤ 2) ∧
    ∃ A B : Fin 2 → Op (Fin 2), (∀ i, TwoValued (A i)) ∧ (∀ j, TwoValued (B j)) ∧
      mean (ketbra bell) (A 0 ⊗ₖ B 0) + mean (ketbra bell) (A 0 ⊗ₖ B 1)
        + mean (ketbra bell) (A 1 ⊗ₖ B 0) - mean (ketbra bell) (A 1 ⊗ₖ B 1)
        = ((2 * √2 : ℝ) : ℂ) ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
        ¬ ∃ a b : Fin 2 → Ω → ℝ, (∀ i, Measurable (a i)) ∧ (∀ j, Measurable (b j)) ∧
          (∀ i ω, a i ω ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j ω, b j ω ∈ Set.Icc (-1 : ℝ) 1) ∧
          ∀ i j, ((∫ ω, a i ω * b j ω ∂μ : ℝ) : ℂ) = ∑ s : ℤˣ, ∑ t : ℤˣ,
            (((s : ℤ) : ℂ) * ((t : ℤ) : ℂ)) *
              mean (ketbra bell) (outcome (A i) s ⊗ₖ outcome (B j) t) := by
  refine ⟨fun Ω _ μ _ a b ma mb ha hb => partA μ a b ma mb ha hb, A, B, A_two, B_two, partB, ?_⟩
  rintro Ω _ μ _ ⟨a, b, ma, mb, ha, hb, h⟩
  have h' (i j : Fin 2) : mean (ketbra bell) (A i ⊗ₖ B j) = ((∫ ω, a i ω * b j ω ∂μ : ℝ) : ℂ) := by
    rw [h, mean_product (A_two i) (B_two j)]
  have q := partB
  simp only [h'] at q
  have le := partA μ a b ma mb ha hb
  rw [show _ + _ + _ - _ = 2 * √2 by exact_mod_cast q, abs_of_nonneg (by positivity)] at le
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ### Tsirelson's bound -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Step 1: the difference is a sum of squares. -/
theorem squares {A₀ A₁ B₀ B₁ : Op ι} (c₀₀ : Commute A₀ B₀) (c₀₁ : Commute A₀ B₁)
    (c₁₀ : Commute A₁ B₀) (c₁₁ : Commute A₁ B₁) :
    rt⁻¹ • (A₀ * A₀ + A₁ * A₁ + B₀ * B₀ + B₁ * B₁) - (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) =
      rt⁻¹ • ((A₀ - rt⁻¹ • (B₀ + B₁)) * (A₀ - rt⁻¹ • (B₀ + B₁))) +
      rt⁻¹ • ((A₁ - rt⁻¹ • (B₀ - B₁)) * (A₁ - rt⁻¹ • (B₀ - B₁))) := by
  have h := half
  generalize rt⁻¹ = r at h
  simp only [sub_mul, mul_sub, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← c₀₀.eq,
    ← c₀₁.eq, ← c₁₀.eq, ← c₁₁.eq]
  match_scalars <;> first
    | ring1
    | linear_combination (-2 * r) * h
    | linear_combination 2 * h
    | linear_combination -2 * h

/-- Step 2: `C ≤ 2√2`. -/
theorem upper {A₀ A₁ B₀ B₁ : Op ι} (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian) (lA₀ : (1 - A₀ * A₀).PosSemidef)
    (lA₁ : (1 - A₁ * A₁).PosSemidef) (lB₀ : (1 - B₀ * B₀).PosSemidef)
    (lB₁ : (1 - B₁ * B₁).PosSemidef) (c₀₀ : Commute A₀ B₀) (c₀₁ : Commute A₀ B₁)
    (c₁₀ : Commute A₁ B₀) (c₁₁ : Commute A₁ B₁) :
    (((2 * √2 : ℝ) : ℂ) • (1 : Op ι) - (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁))).PosSemidef := by
  have r0 : (0 : ℂ) ≤ rt⁻¹ := by
    rw [rt, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hr : star rt⁻¹ = rt⁻¹ := by rw [star_inv₀, rt_star]
  have sq {S : Op ι} (h : S.IsHermitian) : (S * S).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self S
    rwa [h.eq] at this
  have s₀ : (A₀ - rt⁻¹ • (B₀ + B₁)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_add, hA₀.eq, hB₀.eq,
      hB₁.eq, hr]
  have s₁ : (A₁ - rt⁻¹ • (B₀ - B₁)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_sub, hA₁.eq, hB₀.eq,
      hB₁.eq, hr]
  have right := ((sq s₀).smul r0).add ((sq s₁).smul r0)
  rw [← squares c₀₀ c₀₁ c₁₀ c₁₁] at right
  have left := (((lA₀.add lA₁).add lB₀).add lB₁).smul r0
  have t : ((2 * √2 : ℝ) : ℂ) = 4 * rt⁻¹ := by
    have := rt_mul
    have := rt_ne
    push_cast
    field_simp
    linear_combination 2 * rt_mul
  convert left.add right using 1
  rw [t]
  module

/-- ana.quantum.tsirelson.proof. -/
theorem tsirelson {A₀ A₁ B₀ B₁ : Op ι} (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian) (lA₀ : (1 - A₀ * A₀).PosSemidef)
    (lA₁ : (1 - A₁ * A₁).PosSemidef) (lB₀ : (1 - B₀ * B₀).PosSemidef)
    (lB₁ : (1 - B₁ * B₁).PosSemidef) (c₀₀ : Commute A₀ B₀) (c₀₁ : Commute A₀ B₁)
    (c₁₀ : Commute A₁ B₀) (c₁₁ : Commute A₁ B₁) {ρ : Op ι} (hρ : IsState ρ) :
    ‖(ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace‖ ≤ 2 * √2 := by
  set z := (ρ * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).trace with hz
  have one : 0 ≤ ((2 * √2 : ℝ) : ℂ) - z := by
    have := mean_nonneg hρ.pos (upper hA₀ hA₁ hB₀ hB₁ lA₀ lA₁ lB₀ lB₁ c₀₀ c₀₁ c₁₀ c₁₁)
    rwa [mean, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, hρ.tr, smul_eq_mul, mul_one,
      show A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁) = A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ by
        rw [mul_add, mul_sub]; abel] at this
  have other : 0 ≤ ((2 * √2 : ℝ) : ℂ) + z := by
    have := mean_nonneg hρ.pos (upper hA₀.neg hA₁.neg hB₀ hB₁ (by rwa [neg_mul_neg])
      (by rwa [neg_mul_neg]) lB₀ lB₁ c₀₀.neg_left c₀₁.neg_left c₁₀.neg_left c₁₁.neg_left)
    rwa [mean, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, hρ.tr, smul_eq_mul, mul_one,
      show -A₀ * (B₀ + B₁) + -A₁ * (B₀ - B₁) = -(A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) by
        rw [neg_mul, neg_mul, mul_add, mul_sub]; abel, mul_neg, trace_neg, sub_neg_eq_add] at this
  rw [Complex.le_def] at one other
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im] at one other
  have im : z.im = 0 := by linarith [one.2]
  rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using im), Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [other.1], by linarith [one.1]⟩

end Arche.Lessons.Quantum.Bell
