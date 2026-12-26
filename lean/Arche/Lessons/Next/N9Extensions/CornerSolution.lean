import Arche.Lessons.First.L2Tensors.Equation
import Arche.Lessons.Next.N9Extensions.Corner
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! `x.mod.glue.corner.solution`: corners of block matrices that can be cleared. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.CornerSolution

open Function Matrix Module
open Arche.Lessons.First.L2Tensors.Equation (IsEigenvalue S)

variable {K : Type*} [Field K]

/-- The matrix `N`. -/
def N (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/-- Step 1: `NY` has the entries `y₂` and `0`. -/
theorem one_column (s t : K) :
    ((∃ Y : Matrix (Fin 2) (Fin 1) K, N K * Y - Y * (0 : Matrix (Fin 1) (Fin 1) K) = !![s; t]) ↔
      t = 0) ∧
    (!![0, 1] : Matrix (Fin 1) (Fin 2) K) * N K = 0 ∧
      trace ((!![0, 1] : Matrix (Fin 1) (Fin 2) K) * !![s; t]) = t := by
  have shape (Y : Matrix (Fin 2) (Fin 1) K) :
      N K * Y - Y * (0 : Matrix (Fin 1) (Fin 1) K) = !![Y 1 0; 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, vecMul, dotProduct]
  refine ⟨⟨fun ⟨Y, h⟩ => ?_, ?_⟩, ?_, ?_⟩
  · rw [shape] at h
    exact (congrFun (congrFun h 1) 0).symm
  · rintro rfl
    exact ⟨!![0; s], by rw [shape]; rfl⟩
  · ext i j; fin_cases i; fin_cases j <;> simp [N]
  · simp [Matrix.trace]

/-- Step 2: the matrices that commute with `N` are the `p + q N`. -/
theorem commutes (Z : Matrix (Fin 2) (Fin 2) K) :
    N K * Z = Z * N K ↔ ∃ p q : K, Z = p • (1 : Matrix (Fin 2) (Fin 2) K) + q • N K := by
  constructor
  · intro h
    have h₀ : Z 1 0 = 0 := by
      simpa [N, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
    have h₁ : Z 1 1 = Z 0 0 := by
      simpa [N, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    refine ⟨Z 0 0, Z 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, h₀, h₁]
  · rintro ⟨p, q, rfl⟩
    simp [Matrix.mul_add, Matrix.add_mul]

theorem traces (a b c d : K) :
    trace (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) = a + d ∧
      trace (N K * !![a, b; c, d]) = c := by
  constructor <;> simp [N, Matrix.trace, Fin.sum_univ_two]

/-- Step 2: the corner can be cleared exactly for `a + d = 0` and `c = 0`. -/
theorem two_columns (a b c d : K) :
    (∃ Y : Matrix (Fin 2) (Fin 2) K, N K * Y - Y * N K = !![a, b; c, d]) ↔ a + d = 0 ∧ c = 0 := by
  obtain ⟨t₁, t₂⟩ := traces a b c d
  have key := Corner.trace_iff (N K) (N K) !![a, b; c, d]
  refine (exists_congr fun Y => eq_comm).trans (key.trans ⟨fun h => ⟨?_, ?_⟩, ?_⟩)
  · rw [← t₁]
    simpa using h 1 (by rw [Matrix.one_mul, Matrix.mul_one])
  · rw [← t₂]
    exact h (N K) rfl
  · rintro ⟨h₁, h₂⟩ Z hZ
    obtain ⟨p, q, rfl⟩ := (commutes Z).mp hZ.symm
    rw [Matrix.add_mul, trace_add, smul_mul, smul_mul, trace_smul, trace_smul, Matrix.one_mul, t₁,
      t₂, h₁, h₂, smul_zero, smul_zero, add_zero]

/-- Step 2: the classes form a space of dimension `2`. -/
theorem two_dimensions :
    finrank K (Matrix (Fin 2) (Fin 2) K ⧸ LinearMap.range (Corner.Φ (N K) (N K))) = 2 := by
  rw [Corner.dimension]
  have mem (Z) : Z ∈ LinearMap.ker (Corner.Φ (N K) (N K)) ↔ N K * Z = Z * N K :=
    LinearMap.mem_ker.trans sub_eq_zero
  let f : K × K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    (LinearMap.toSpanSingleton K _ 1).coprod (LinearMap.toSpanSingleton K _ (N K))
  have hf (p q : K) : f (p, q) = p • (1 : Matrix (Fin 2) (Fin 2) K) + q • N K := rfl
  have range : LinearMap.range f = LinearMap.ker (Corner.Φ (N K) (N K)) := by
    ext Z
    rw [mem, commutes]
    exact ⟨fun ⟨⟨p, q⟩, h⟩ => ⟨p, q, h.symm⟩, fun ⟨p, q, h⟩ => ⟨(p, q), h.symm⟩⟩
  have inj : Injective f := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ h
    rw [hf, hf] at h
    have h₀ := congrFun (congrFun h 0) 0
    have h₁ := congrFun (congrFun h 0) 1
    simp [N] at h₀ h₁
    rw [h₀, h₁]
  rw [← range, LinearMap.finrank_range_of_inj inj, finrank_prod, finrank_self]

/-- Step 3: `u' = Ax + Xy - YBy = Au`. -/
theorem decouple {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin m) (Fin n) ℂ) (hY : A * Y - Y * B = -X) (x : ℝ → Fin m → ℂ)
    (y : ℝ → Fin n → ℂ) (s : ℝ) (hx : HasDerivAt x (A *ᵥ x s + X *ᵥ y s) s)
    (hy : HasDerivAt y (B *ᵥ y s) s) :
    HasDerivAt (fun r => x r - Y *ᵥ y r) (A *ᵥ (x s - Y *ᵥ y s)) s := by
  have hYy : HasDerivAt (fun r => Y *ᵥ y r) (Y *ᵥ (B *ᵥ y s)) s :=
    ((Y.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt s hy
  have e : A *ᵥ (x s - Y *ᵥ y s) = A *ᵥ x s + X *ᵥ y s - Y *ᵥ (B *ᵥ y s) := by
    have hX : X = Y * B - A * Y := by rw [← neg_sub, hY, neg_neg]
    rw [hX, mulVec_sub, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
    abel
  rw [e]
  exact hx.sub hYy

/-- Step 3: every corner can be cleared exactly if there is no common eigenvalue. -/
theorem all_corners {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (∀ X : Matrix (Fin m) (Fin n) ℂ, ∃ Y : Matrix (Fin m) (Fin n) ℂ, A * Y - Y * B = -X) ↔
      ¬ ∃ l, IsEigenvalue A l ∧ IsEigenvalue B l := by
  -- `x.lin.bilinear.equation` (b)
  have unique := (First.L2Tensors.Equation.solution m n A B).2.2.1
  constructor
  · intro h
    -- A surjective map of a space of finite dimension to itself is injective.
    have sur : Surjective (S A B) := fun C => by
      obtain ⟨Y, hY⟩ := h (-C)
      exact ⟨Y, hY.trans (neg_neg C)⟩
    have inj : Injective (S A B) := LinearMap.injective_iff_surjective.mpr sur
    refine unique.mp fun C => ?_
    obtain ⟨Y, hY⟩ := sur C
    exact ⟨Y, hY, fun Y' h' => inj (Eq.trans h' hY.symm)⟩
  · intro h X
    obtain ⟨Y, hY, -⟩ := unique.mpr h (-X)
    exact ⟨Y, hY⟩

/-- `x.mod.glue.corner.solution`. (a) For `A = N`, `B = (0)` and the column `X` with the entries `s`
and `t` there is `Y` with `AY - YB = X` exactly for `t = 0`; the row `Z = (0,1)` satisfies
`ZN = 0 = BZ` and `tr(ZX) = t`. (b) For `A = B = N` this holds exactly for `a + d = 0` and `c = 0`;
the matrices that commute with `N` are the `p + qN`, and `tr X = a + d`, `tr(NX) = c`; the space of
all `X` modulo the `NY - YN` has two dimensions. (c) If `AY - YB = -X`, `x' = Ax + Xy` and
`y' = By`, then `u = x - Yy` satisfies `u' = Au`; there is such a `Y` for every `X` exactly if `A`
and `B` have no common eigenvalue. -/
theorem solution (K : Type*) [Field K] :
    N K = !![0, 1; 0, 0] ∧
    (∀ s t : K,
      ((∃ Y : Matrix (Fin 2) (Fin 1) K,
          N K * Y - Y * (!![0] : Matrix (Fin 1) (Fin 1) K) = !![s; t]) ↔ t = 0) ∧
      (!![0, 1] : Matrix (Fin 1) (Fin 2) K) * N K = 0 ∧
      (!![0] : Matrix (Fin 1) (Fin 1) K) * (!![0, 1] : Matrix (Fin 1) (Fin 2) K) = 0 ∧
      trace ((!![0, 1] : Matrix (Fin 1) (Fin 2) K) * !![s; t]) = t) ∧
    ((∀ a b c d : K,
        ((∃ Y : Matrix (Fin 2) (Fin 2) K, N K * Y - Y * N K = !![a, b; c, d]) ↔
          a + d = 0 ∧ c = 0) ∧
        trace (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) = a + d ∧
        trace (N K * !![a, b; c, d]) = c) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) K, N K * Z = Z * N K ↔
        ∃ p q : K, Z = p • (1 : Matrix (Fin 2) (Fin 2) K) + q • N K) ∧
      ∃ U : Submodule K (Matrix (Fin 2) (Fin 2) K),
        (∀ X, X ∈ U ↔ ∃ Y : Matrix (Fin 2) (Fin 2) K, N K * Y - Y * N K = X) ∧
          finrank K (Matrix (Fin 2) (Fin 2) K ⧸ U) = 2) ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
      (∀ (X Y : Matrix (Fin m) (Fin n) ℂ) (x : ℝ → Fin m → ℂ) (y : ℝ → Fin n → ℂ),
        A * Y - Y * B = -X → (∀ s, HasDerivAt x (A *ᵥ x s + X *ᵥ y s) s) →
        (∀ s, HasDerivAt y (B *ᵥ y s) s) →
        ∀ s, HasDerivAt (fun r => x r - Y *ᵥ y r) (A *ᵥ (x s - Y *ᵥ y s)) s) ∧
      ((∀ X : Matrix (Fin m) (Fin n) ℂ, ∃ Y : Matrix (Fin m) (Fin n) ℂ, A * Y - Y * B = -X) ↔
        ¬ ∃ l : ℂ, (∃ v : Fin m → ℂ, v ≠ 0 ∧ A *ᵥ v = l • v) ∧
          ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = l • v) := by
  have z : (!![0] : Matrix (Fin 1) (Fin 1) K) = 0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨rfl, fun s t => ?_, ⟨fun a b c d => ⟨two_columns a b c d, traces a b c d⟩, commutes,
    LinearMap.range (Corner.Φ (N K) (N K)), fun X => Iff.rfl, two_dimensions⟩, fun m n A B =>
    ⟨fun X Y x y hY hx hy s => decouple A B X Y hY x y s (hx s) (hy s), all_corners A B⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := one_column s t
  rw [z]
  exact ⟨h₁, h₂, Matrix.zero_mul _, h₃⟩

end Arche.Lessons.Next.N9Extensions.CornerSolution
