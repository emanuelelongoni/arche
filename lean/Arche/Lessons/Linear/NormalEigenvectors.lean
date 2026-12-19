import Mathlib

/-! Roman I, Theorem 8.29, parts 3 and 6.
Mathlib's inner product is linear in the second slot, so the prose ⟨x, y⟩ is
`inner 𝕜 y x`. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.NormalEigenvectors

open Module.End
open scoped ComplexConjugate

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

-- The defining identity shared by step 1 of both proofs.
private theorem definingIdentity (A : Module.End 𝕜 E) (x y : E) :
    inner 𝕜 y (A x) = inner 𝕜 (A.adjoint y) x :=
  (LinearMap.adjoint_inner_left A x y).symm

/-- lin.channels.equal-norms by lin.channels.equal-norms.proof. -/
theorem equalNorms (T : Module.End 𝕜 E) (normal : T.adjoint * T = T * T.adjoint) :
    (∀ v w : E, inner 𝕜 (T w) (T v) = inner 𝕜 (T.adjoint w) (T.adjoint v)) ∧
    (∀ v : E, ‖T v‖ = ‖T.adjoint v‖) ∧
    LinearMap.ker T = LinearMap.ker T.adjoint := by
  -- Step 1, defining identity.
  have define : ∀ x y : E, inner 𝕜 y (T x) = inner 𝕜 (T.adjoint y) x :=
    definingIdentity T
  -- Step 1, exchange the slots twice.
  have move : ∀ x y : E, inner 𝕜 y (T.adjoint x) = inner 𝕜 (T y) x := by
    intro x y
    have h := congrArg (fun z : 𝕜 => conj z) (define y x).symm
    simpa only [inner_conj_symm] using h
  -- Step 2, pass through the two products.
  have pass : ∀ v w : E, inner 𝕜 (T w) (T v) = inner 𝕜 (T.adjoint w) (T.adjoint v) := by
    intro v w
    calc
      inner 𝕜 (T w) (T v) = inner 𝕜 w ((T.adjoint * T) v) := (move (T v) w).symm
      _ = inner 𝕜 w ((T * T.adjoint) v) := by rw [normal]
      _ = inner 𝕜 (T.adjoint w) (T.adjoint v) := define (T.adjoint v) w
  -- Step 3, nonnegative norms with equal squares.
  have norms : ∀ v : E, ‖T v‖ = ‖T.adjoint v‖ := by
    intro v
    have h := congrArg RCLike.re (pass v v)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  -- Step 4, test each vector for membership.
  have kernels : LinearMap.ker T = LinearMap.ker T.adjoint := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero, norms v, norm_eq_zero]
  exact ⟨pass, norms, kernels⟩

/-- lin.channels.conjugate by lin.channels.conjugate.proof. -/
theorem conjugate (T : Module.End 𝕜 E) (normal : T.adjoint * T = T * T.adjoint) :
    (∀ (lam : 𝕜) (v : E), T v = lam • v ↔ T.adjoint v = conj lam • v) ∧
    (∀ lam : 𝕜, LinearMap.ker (T - lam • (1 : Module.End 𝕜 E)) =
      LinearMap.ker (T.adjoint - conj lam • (1 : Module.End 𝕜 E))) ∧
    {mu : 𝕜 | ∃ v : E, v ≠ 0 ∧ T.adjoint v = mu • v} =
      (fun lam : 𝕜 => conj lam) '' {lam : 𝕜 | ∃ v : E, v ≠ 0 ∧ T v = lam • v} := by
  -- Step 1, identify the adjoint of the shift by its defining identity.
  have shift : ∀ lam : 𝕜, (T - lam • (1 : Module.End 𝕜 E)).adjoint =
      T.adjoint - conj lam • (1 : Module.End 𝕜 E) := by
    intro lam
    let S := T - lam • (1 : Module.End 𝕜 E)
    have identity (x y : E) : inner 𝕜 y (S x) =
        inner 𝕜 ((T.adjoint - conj lam • (1 : Module.End 𝕜 E)) y) x := by
      calc
        inner 𝕜 y (S x) = inner 𝕜 y (T x) - lam * inner 𝕜 y x := by
          change inner 𝕜 y (T x - lam • x) = _
          rw [inner_sub_right, inner_smul_right]
        _ = inner 𝕜 (T.adjoint y) x - inner 𝕜 (conj lam • y) x := by
          rw [definingIdentity T, inner_smul_left, starRingEnd_self_apply]
        _ = _ := (inner_sub_left _ _ _).symm
    have unique (A B : Module.End 𝕜 E)
        (h : ∀ x y : E, inner 𝕜 (A y) x = inner 𝕜 (B y) x) : A = B := by
      ext y
      apply sub_eq_zero.mp
      rw [← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_left, h (A y - B y) y, sub_self]
    exact unique S.adjoint _ fun x y => (definingIdentity S x y).symm.trans (identity x y)
  -- Step 2, expand both products before invoking normality.
  have shifted (lam : 𝕜) :
      let S := T - lam • (1 : Module.End 𝕜 E)
      S.adjoint * S = S * S.adjoint := by
    let S := T - lam • (1 : Module.End 𝕜 E)
    have left : S.adjoint * S = T.adjoint * T - lam • T.adjoint - conj lam • T +
        (conj lam * lam) • (1 : Module.End 𝕜 E) := by
      unfold S
      rw [shift, sub_mul, mul_sub, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc,
        one_mul, smul_mul_assoc, one_mul, smul_smul]
      abel
    have right : S * S.adjoint = T * T.adjoint - conj lam • T - lam • T.adjoint +
        (lam * conj lam) • (1 : Module.End 𝕜 E) := by
      unfold S
      rw [shift, sub_mul, mul_sub, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc,
        one_mul, smul_mul_assoc, one_mul, smul_smul]
      abel
    change S.adjoint * S = S * S.adjoint
    rw [left, right, normal, mul_comm (conj lam) lam, sub_right_comm]
  -- Step 3, apply the kernel conclusion of lin.channels.equal-norms.
  have kernels (lam : 𝕜) : LinearMap.ker (T - lam • (1 : Module.End 𝕜 E)) =
      LinearMap.ker (T.adjoint - conj lam • (1 : Module.End 𝕜 E)) := by
    have h := (equalNorms (T - lam • 1) (shifted lam)).2.2
    rw [shift] at h
    exact h
  -- Step 4, read both equations from the same membership test.
  have equations (lam : 𝕜) (v : E) : T v = lam • v ↔ T.adjoint v = conj lam • v := by
    have h := SetLike.ext_iff.mp (kernels lam) v
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] using h
  -- Step 5, conjugate the scalar and retain the same nonzero witness.
  have spectra : {mu : 𝕜 | ∃ v : E, v ≠ 0 ∧ T.adjoint v = mu • v} =
      (fun lam : 𝕜 => conj lam) '' {lam : 𝕜 | ∃ v : E, v ≠ 0 ∧ T v = lam • v} := by
    ext mu
    constructor
    · rintro ⟨v, hv, he⟩
      refine ⟨conj mu, ⟨v, hv, (equations (conj mu) v).mpr ?_⟩, starRingEnd_self_apply mu⟩
      rwa [starRingEnd_self_apply]
    · rintro ⟨lam, ⟨v, hv, he⟩, rfl⟩
      exact ⟨v, hv, (equations lam v).mp he⟩
  exact ⟨equations, kernels, spectra⟩

end Arche.Lessons.Linear.NormalEigenvectors
