import Arche.Lessons.LinearOde.MatrixLogarithm
import Arche.Lessons.LinearOde.Shared
import Arche.Lessons.Mechanics.LinearEquation

/-!
A linear system with periodic coefficients: part (b) of ana.ode.logarithm, and the whole statement.
-/

open Matrix NormedSpace Set
open scoped Matrix.Norms.Operator NNReal
noncomputable section
namespace Arche.Lessons.LinearOde.Floquet
open Exponential Shared

section Fundamental
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

/-- Multiplication by `A(t)` from the left. -/
private def left (A : ℝ → R) (t : ℝ) : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R (A t)

omit [FiniteDimensional ℝ R] in
private lemma left_continuous {A : ℝ → R} (hA : Continuous A) : Continuous (left A) :=
  (ContinuousLinearMap.mul ℝ R).continuous.comp hA

/-- The equation `X' = A(t) X`, `X(0) = 1` has a solution on `[0, ∞)`. -/
private lemma exists_after {A : ℝ → R} (hA : Continuous A) : ∃ X : ℝ → R, X 0 = 1 ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (A t * X t) (Ici 0) t := by
  choose z hz using fun n : ℕ => Mechanics.LinearEquation.exists_linear (A := left A)
    (Nat.cast_nonneg (α := ℝ) n) (left_continuous hA).continuousOn
  have agree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, z n t = z m t := by
    intro m n mn
    have sub : Icc (0 : ℝ) m ⊆ Icc 0 n := Icc_subset_Icc le_rfl (Nat.cast_le.mpr mn)
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) m)
      (left_continuous hA).continuousOn
    exact Mechanics.LinearEquation.linear_unique (L := L.toNNReal)
      (fun s hs => (hL s hs).trans (Real.le_coe_toNNReal L)) (hz m)
      ⟨(hz n).1, fun t ht => ((hz n).2 t (sub ht)).mono sub⟩
  obtain ⟨x, eq, hx⟩ := half_line (F := fun t Y => (left A t).comp Y) (fun n => (hz n).2) agree
  refine ⟨fun t => x t 1, ?_, fun t ht => ?_⟩
  · exact congrArg (· 1) ((eq 0 ⟨le_rfl, Nat.cast_nonneg _⟩).trans (hz 0).1)
  · have d := (hx t ht).clm_apply (hasDerivWithinAt_const t (Ici 0) (1 : R))
    rw [map_zero, add_zero] at d
    exact d

/-- The equation `X' = A(t) X`, `X(0) = 1` has a solution on the whole line, because it is
linear. -/
theorem exists_fundamental {A : ℝ → R} (hA : Continuous A) :
    ∃ X : ℝ → R, X 0 = 1 ∧ ∀ t, HasDerivAt X (A t * X t) t := by
  obtain ⟨z, z0, hz⟩ := exists_after hA
  obtain ⟨y, y0, hy⟩ := exists_after (A := fun t => -A (-t)) (hA.comp continuous_neg).neg
  obtain ⟨x, x0, hx⟩ := whole_line (F := fun t Y => A t * Y) hz
    (fun t ht => by simpa only [neg_mul] using hy t ht) (y0.trans z0.symm)
  exact ⟨x, x0.trans z0, hx⟩

/-- Two solutions of `X' = A(t) X` that agree at the time `0` are equal, by
ana.contract.gronwall. -/
theorem unique {A : ℝ → R} (hA : Continuous A) {X Y : ℝ → R}
    (hX : ∀ t, HasDerivAt X (A t * X t) t) (hY : ∀ t, HasDerivAt Y (A t * Y t) t)
    (e : X 0 = Y 0) (t : ℝ) : X t = Y t := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  refine sub_eq_zero.mp (vanish (left_continuous hA) (u := fun t => X t - Y t) (fun s => ?_)
    (sub_eq_zero.mpr e) t)
  change HasDerivAt _ (A s * (X s - Y s)) s
  rw [mul_sub]
  exact (hX s).sub (hY s)

/-- `X(t + T) = X(t) X(T)` for coefficients with the period `T`. -/
theorem shift {A : ℝ → R} (hA : Continuous A) {T : ℝ} (per : ∀ t, A (t + T) = A t) {X : ℝ → R}
    (h0 : X 0 = 1) (hX : ∀ t, HasDerivAt X (A t * X t) t) (t : ℝ) : X (t + T) = X t * X T := by
  refine unique hA (X := fun t => X (t + T)) (Y := fun t => X t * X T) (fun s => ?_) (fun s => ?_)
    (by simp [h0]) t
  · have := (hX (s + T)).comp_add_const s T
    rwa [per] at this
  · rw [← mul_assoc]
    exact (hX s).mul_const (X T)

end Fundamental

variable {n : ℕ}

private def act : M n →L[ℝ] V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V n) (F' := V n)).toLinearMap.comp
      (mulVecBilin ℝ ℝ))

/-- The values of the solution are invertible: if `X(s) v = 0`, then `X(t) v` is a solution that is
zero at `s`, so `v = X(0) v = 0`. -/
theorem invertible {A : ℝ → M n} (hA : Continuous A) {X : ℝ → M n} (h0 : X 0 = 1)
    (hX : ∀ t, HasDerivAt X (A t * X t) t) (s : ℝ) : IsUnit (X s) := by
  rw [← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (mulVecLin (X s))).mpr fun v hv => ?_
  have z := vanish (a := fun t => act (A t)) (act.continuous.comp hA) (u := fun t => X t *ᵥ v)
    (fun t => by
      have d := (act.hasFDerivAt.comp_hasDerivAt t (hX t)).clm_apply (hasDerivAt_const t v)
      rw [map_zero, add_zero] at d
      change HasDerivAt _ (A t *ᵥ X t *ᵥ v) t
      rw [mulVec_mulVec]
      exact d) (s := s) hv 0
  simpa [h0] using z

/-- ana.ode.logarithm.proof, step 2. Part (b), the theorem of Floquet. -/
theorem floquet {A : ℝ → M n} (hA : Continuous A) {T : ℝ} (hT : 0 < T)
    (per : ∀ t, A (t + T) = A t) {X : ℝ → M n} (h0 : X 0 = 1)
    (hX : ∀ t, HasDerivAt X (A t * X t) t) :
    ∃ (B : M n) (Q : ℝ → M n), (∀ t, X t = Q t * exp (t • B)) ∧ (∀ t, IsUnit (Q t)) ∧
      ∀ t, Q (t + T) = Q t := by
  obtain ⟨B₀, hB₀⟩ := MatrixLogarithm.matrix_logarithm (invertible hA h0 hX T)
  let B := T⁻¹ • B₀
  have hB : exp (T • B) = X T := by
    rw [← hB₀, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have inv : ∀ t : ℝ, exp (-(t • B)) * exp (t • B) = 1 := fun t => (inversePair (t • B)).2
  have inv' : ∀ t : ℝ, exp (t • B) * exp (-(t • B)) = 1 := fun t => (inversePair (t • B)).1
  refine ⟨B, fun t => X t * exp (-(t • B)), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [mul_assoc, inv, mul_one]
  · exact (invertible hA h0 hX t).mul ⟨⟨_, _, inv t, inv' t⟩, rfl⟩
  · have split : exp (-((t + T) • B)) = exp (-(T • B)) * exp (-(t • B)) := by
      refine Eq.trans ?_ (addition (-(T • B)) (-(t • B))
        ((((Commute.refl B).smul_left T).smul_right t).neg_left.neg_right))
      rw [add_smul, neg_add_rev]
      rfl
    dsimp only
    rw [shift hA per h0 hX, split, ← hB, mul_assoc, ← mul_assoc (exp (T • B)), inv', one_mul]

/-- ana.ode.logarithm.proof. (a) Every invertible complex matrix is an exponential. (b) For
continuous coefficients with the period `T > 0` the solution `X` exists on the whole line, is unique,
and is a periodic function with invertible values times `exp (tB)`. -/
theorem logarithm (n : ℕ) :
    (∀ A : M n, IsUnit A → ∃ B : M n, exp B = A) ∧
    ∀ (A : ℝ → M n) (T : ℝ), Continuous A → 0 < T → (∀ t, A (t + T) = A t) →
      ∃ X : ℝ → M n, (X 0 = 1 ∧ ∀ t, HasDerivAt X (A t * X t) t) ∧
        (∀ Y : ℝ → M n, Y 0 = 1 → (∀ t, HasDerivAt Y (A t * Y t) t) → Y = X) ∧
        ∃ (B : M n) (Q : ℝ → M n), (∀ t, X t = Q t * exp (t • B)) ∧ (∀ t, IsUnit (Q t)) ∧
          ∀ t, Q (t + T) = Q t := by
  refine ⟨fun A hA => MatrixLogarithm.matrix_logarithm hA, fun A T hA hT per => ?_⟩
  obtain ⟨X, h0, hX⟩ := exists_fundamental hA
  exact ⟨X, ⟨h0, hX⟩, fun Y y0 hY => funext (unique hA hY hX (y0.trans h0.symm)),
    floquet hA hT per h0 hX⟩

end Arche.Lessons.LinearOde.Floquet
