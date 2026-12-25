import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.StepThatVanished

/-!
Certificates for the drills of
`library/drills/dev.ana.linearise.derivative.step-that-vanished.yaml`.

Derivatives are Mathlib's `HasFDerivAt f L a`: `L` is a continuous linear map, and the error
`f (a + h) - f a - L h` is small in comparison with `h`.

The drills do not say how the length of a matrix is measured, so the certificates speak of every
norm: a normed space `E` with a linear bijection `e` onto the matrices is the space of matrices with
some norm, and every norm arises in this way. The entries are real or complex numbers (`𝕜`). The plane
is `ℝ × ℝ` with Mathlib's norm, the larger of the two lengths; every other norm on the plane gives
the same derivatives.
-/

open Filter Topology

/-! ### Derivatives of maps between matrices -/

section Matrices

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The map `D` is the derivative at `A` of the map `f` from matrices to matrices, if matrices are
measured by the norm of `E`. -/
def IsDerivative (e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜)
    (f : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜)
    (D : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∃ L : E →L[𝕜] E, HasFDerivAt (fun X => e.symm (f (e X))) L (e.symm A) ∧
    ∀ H, e (L (e.symm H)) = D H

/-- There is at most one derivative. -/
theorem IsDerivative.unique {e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜}
    {f : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜} {A : Matrix (Fin n) (Fin n) 𝕜}
    {D D' : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (h : IsDerivative e f A D) (h' : IsDerivative e f A D') : D = D' := by
  obtain ⟨L, hL, hD⟩ := h
  obtain ⟨L', hL', hD'⟩ := h'
  funext H
  rw [← hD, ← hD', hL.unique hL']

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- It is enough to find the derivative for one norm, here the largest sum of the lengths in a row. -/
theorem isDerivative_of_hasFDerivAt (e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜)
    {f : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜} {A : Matrix (Fin n) (Fin n) 𝕜}
    {D : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] Matrix (Fin n) (Fin n) 𝕜} (h : HasFDerivAt f D A) :
    IsDerivative e f A D := by
  have : FiniteDimensional 𝕜 E := Module.Finite.equiv e.symm
  let c : E ≃L[𝕜] Matrix (Fin n) (Fin n) 𝕜 := e.toContinuousLinearEquiv
  have h' : HasFDerivAt f D (c (e.symm A)) := by
    rwa [show c (e.symm A) = A from e.apply_symm_apply A]
  have h'' : HasFDerivAt (fun X => e.symm (f (e X)))
      ((c.symm : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] E) ∘L D ∘L (c : E →L[𝕜] _)) (e.symm A) :=
    c.symm.hasFDerivAt.comp (e.symm A) (h'.comp (e.symm A) c.hasFDerivAt)
  refine ⟨_, h'', fun H => ?_⟩
  change e (e.symm (D (e (e.symm H)))) = D H
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- The derivative of the square. -/
theorem isDerivative_square (e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsDerivative e (fun X => X ^ 2) A (fun H => A * H + H * A) := by
  have h := (hasFDerivAt_id (𝕜 := 𝕜) A).mul' (hasFDerivAt_id (𝕜 := 𝕜) A)
  obtain ⟨L, hL, hD⟩ := isDerivative_of_hasFDerivAt e h
  refine ⟨L, ?_, fun H => (hD H).trans rfl⟩
  simp only [pow_two]
  exact hL

/-- The derivative of the cube. -/
theorem isDerivative_cube (e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsDerivative e (fun X => X ^ 3) A (fun H => A ^ 2 * H + A * H * A + H * A ^ 2) := by
  have i := hasFDerivAt_id (𝕜 := 𝕜) A
  have h := (i.mul' i).mul' i
  obtain ⟨L, hL, hD⟩ := isDerivative_of_hasFDerivAt e h
  refine ⟨L, ?_, fun H => (hD H).trans ?_⟩
  · simp only [pow_succ, pow_zero, one_mul]
    exact hL
  change A * A * H + (A * H + H * A) * A = _
  noncomm_ring

/-- The derivative of the inverse. Mathlib's `X⁻¹` is `0` where there is no inverse; this does not
matter, because all matrices near an invertible one are invertible. -/
theorem isDerivative_inverse (e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    IsDerivative e (fun X => X⁻¹) A (fun H => -(A⁻¹ * H * A⁻¹)) := by
  obtain ⟨u, rfl⟩ := hA
  have : CompleteSpace (Matrix (Fin n) (Fin n) 𝕜) := FiniteDimensional.completeSpace 𝕜 _
  have h := hasFDerivAt_ringInverse (𝕜 := 𝕜) u
  obtain ⟨L, hL, hD⟩ := isDerivative_of_hasFDerivAt e h
  refine ⟨L, by simpa only [Matrix.nonsing_inv_eq_ringInverse] using hL,
    fun H => (hD H).trans ?_⟩
  rw [← Matrix.coe_units_inv]
  rfl

end Matrices

/-! ### What happens to a step? -/

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/square-a-matrix`. For every norm: the
derivative of `X ↦ X²` at every `A` takes `H` to `AH + HA`, and any derivative at the given `A` takes
the given `H` to the matrix with the rows `(2, 0)` and `(4, 2)`. Then the products in the explanation,
the expansion of `(A + H)²`, and that the answer is neither `2AH` nor `2HA`. -/
theorem square_a_matrix {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 2; 0, 3]
    let H : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 0; 1, 0]
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      (e : E ≃ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜),
      (∀ B, IsDerivative e (fun X => X ^ 2) B (fun K => B * K + K * B)) ∧
      ∀ D, IsDerivative e (fun X => X ^ 2) A D → D H = !![2, 0; 4, 2]) ∧
    (∀ B K : Matrix (Fin 2) (Fin 2) 𝕜, (B + K) ^ 2 = B ^ 2 + (B * K + K * B) + K ^ 2) ∧
    A * H = !![2, 0; 3, 0] ∧ H * A = !![0, 0; 1, 2] ∧
    (!![2, 0; 4, 2] : Matrix (Fin 2) (Fin 2) 𝕜) ≠ (2 : 𝕜) • (A * H) ∧
    (!![2, 0; 4, 2] : Matrix (Fin 2) (Fin 2) 𝕜) ≠ (2 : 𝕜) • (H * A) := by
  intro A H
  have h1 : A * H = !![2, 0; 3, 0] := by simp [A, H]
  have h2 : H * A = !![0, 0; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, H]
  refine ⟨fun E _ _ e => ⟨isDerivative_square e, fun D hD => ?_⟩, fun B K => by noncomm_ring,
    h1, h2, fun h => ?_, fun h => ?_⟩
  · rw [hD.unique (isDerivative_square e A)]
    change A * H + H * A = _
    rw [h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [h1] at h
    simpa using congrFun (congrFun h 1) 1
  · rw [h2] at h
    simpa using congrFun (congrFun h 0) 0

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/an-area`. A linear map is the derivative of
`xy` at `(2, 5)` exactly if it takes `(h, k)` to `5h + 2k` (option 1), and there is such a map. The
number `10` is the value, and no number, taken for all steps, is the derivative (option 0). No derivative
takes `(h, k)` to `2h + 5k` (option 2), and no linear map at all takes `(h, k)` to `hk` (option 3).
Then the expansion, and that `hk` is small in comparison with the step. -/
theorem an_area :
    let f : ℝ × ℝ → ℝ := fun p => p.1 * p.2
    (∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f L (2, 5) ↔ ∀ h k, L (h, k) = 5 * h + 2 * k) ∧
    (∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f L (2, 5)) ∧
    (f (2, 5) = 10 ∧ ∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f L (2, 5) →
      ¬ ∃ c : ℝ, ∀ h k, L (h, k) = c) ∧
    (∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f L (2, 5) → ¬ ∀ h k, L (h, k) = 2 * h + 5 * k) ∧
    (¬ ∃ L : ℝ × ℝ →ₗ[ℝ] ℝ, ∀ h k, L (h, k) = h * k) ∧
    (∀ h k : ℝ, f (2 + h, 5 + k) = 10 + 5 * h + 2 * k + h * k) ∧
    (fun s : ℝ × ℝ => s.1 * s.2) =o[𝓝 0] fun s => s := by
  intro f
  let M : ℝ × ℝ →L[ℝ] ℝ :=
    (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + (5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hM : HasFDerivAt f M (2, 5) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((2, 5) : ℝ × ℝ))).mul hasFDerivAt_snd
  have eM (h k : ℝ) : M (h, k) = 5 * h + 2 * k := by simp [M]; ring
  have key (L : ℝ × ℝ →L[ℝ] ℝ) :
      HasFDerivAt f L (2, 5) ↔ ∀ h k, L (h, k) = 5 * h + 2 * k := by
    refine ⟨fun h => h.unique hM ▸ eM, fun h => ?_⟩
    rwa [show L = M from ContinuousLinearMap.ext fun p => (h p.1 p.2).trans (eM p.1 p.2).symm]
  refine ⟨key, ⟨M, hM⟩, ⟨by norm_num [f], ?_⟩, ?_, ?_, fun h k => by simp only [f]; ring, ?_⟩
  · rintro L hL ⟨c, hc⟩
    have h0 := (key L).1 hL 0 0
    have h1 := (key L).1 hL 1 0
    rw [hc] at h0 h1
    linarith
  · intro L hL h
    have h1 := (key L).1 hL 1 0
    rw [h] at h1
    norm_num at h1
  · rintro ⟨L, hL⟩
    have h1 := L.map_smul 2 (1, 1)
    rw [Prod.smul_mk, hL, hL] at h1
    norm_num at h1
  · have h := hasFDerivAt_iff_isLittleO_nhds_zero.1 hM
    refine h.congr_left fun s => ?_
    rw [show s = (s.1, s.2) from rfl, eM]
    simp only [f, Prod.mk_add_mk]
    ring

/-! ### Along lines -/

/-- The function `f` on the plane has at `a` the slope `s` along the direction `v`: the quotient
`(f (a + tv) - f a) / t` tends to `s` as `t ≠ 0` tends to `0`. -/
def HasSlope (f : ℝ × ℝ → ℝ) (a v : ℝ × ℝ) (s : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (f (a + t • v) - f a) / t) (𝓝[≠] 0) (𝓝 s)

/-- There is at most one slope along a direction. -/
theorem HasSlope.unique {f : ℝ × ℝ → ℝ} {a v : ℝ × ℝ} {s s' : ℝ} (h : HasSlope f a v s)
    (h' : HasSlope f a v s') : s = s' := tendsto_nhds_unique h h'

/-- The slope along `v` is the value of the derivative at `v`. -/
theorem hasSlope_of_hasFDerivAt {f : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (h : HasFDerivAt f L a) (v : ℝ × ℝ) : HasSlope f a v (L v) := by
  have := (h.hasLineDerivAt v).tendsto_slope_zero
  simpa only [HasSlope, smul_eq_mul, div_eq_inv_mul] using this

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/from-two-slopes`. For every function that is
differentiable at `a` with the two given slopes: the slope along `(2, 5)` is `1` and along `(-1, 0)` it
is `-3`, and these are the only numbers that are slopes there. In general the slope along `(p, q)` is
`3p - q`. For every `a` there is a function with the two given slopes. -/
theorem from_two_slopes (a : ℝ × ℝ) :
    (∀ f : ℝ × ℝ → ℝ, DifferentiableAt ℝ f a → HasSlope f a (1, 0) 3 → HasSlope f a (0, 1) (-1) →
      (∀ s, HasSlope f a (2, 5) s ↔ s = 1) ∧ (∀ s, HasSlope f a (-1, 0) s ↔ s = -3) ∧
      ∀ p q : ℝ, HasSlope f a (p, q) (3 * p - q)) ∧
    ((2, 5) : ℝ × ℝ) = (2 : ℝ) • (1, 0) + (5 : ℝ) • (0, 1) ∧
    (∃ f : ℝ × ℝ → ℝ, DifferentiableAt ℝ f a ∧ HasSlope f a (1, 0) 3 ∧
      HasSlope f a (0, 1) (-1)) := by
  refine ⟨fun f ⟨L, hL⟩ h1 h2 => ?_, by simp, ?_⟩
  · have e1 : L (1, 0) = 3 := (hasSlope_of_hasFDerivAt hL _).unique h1
    have e2 : L (0, 1) = -1 := (hasSlope_of_hasFDerivAt hL _).unique h2
    have all (p q : ℝ) : HasSlope f a (p, q) (3 * p - q) := by
      have : L (p, q) = 3 * p - q := by
        rw [show ((p, q) : ℝ × ℝ) = p • (1, 0) + q • (0, 1) by simp, map_add, map_smul, map_smul,
          e1, e2, smul_eq_mul, smul_eq_mul]
        ring
      exact this ▸ hasSlope_of_hasFDerivAt hL _
    refine ⟨fun s => ⟨fun h => ?_, ?_⟩, fun s => ⟨fun h => ?_, ?_⟩, all⟩
    · rw [h.unique (all 2 5)]; norm_num
    · rintro rfl
      convert all 2 5 using 1; norm_num
    · rw [h.unique (all (-1) 0)]; norm_num
    · rintro rfl
      convert all (-1) 0 using 1; norm_num
  · let L : ℝ × ℝ →L[ℝ] ℝ :=
      (3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨L, L.differentiableAt, ?_, ?_⟩
    · convert hasSlope_of_hasFDerivAt (a := a) L.hasFDerivAt (1, 0) using 1
      simp [L]
    · convert hasSlope_of_hasFDerivAt (a := a) L.hasFDerivAt (0, 1) using 1
      simp [L]

open Classical in
/-- The function `2x²y / (x² + y²)` with the value `0` at `0`. -/
noncomputable def ridge (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else 2 * p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

/-- Along every line through `0` the function `ridge` is linear. -/
theorem ridge_smul (t : ℝ) (v : ℝ × ℝ) : ridge (t • v) = t * ridge v := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ridge]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ridge]
  have hd : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := fun h => hv (Prod.ext
    (by simpa using (by nlinarith [sq_nonneg v.1, sq_nonneg v.2] : v.1 ^ 2 = 0))
    (by simpa using (by nlinarith [sq_nonneg v.1, sq_nonneg v.2] : v.2 ^ 2 = 0)))
  rw [ridge, ridge, ite_eq_right (smul_ne_zero ht hv), ite_eq_right hv]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring]
  field_simp

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/slopes-that-do-not-fit`. No function with the
slopes `0`, `0` and `1` along `(1, 0)`, `(0, 1)` and `(1, 1)` at `0` is differentiable at `0`. If a
function is differentiable at `0`, the third slope is the sum of the other two. The function in the
explanation has the three slopes, it has a slope in every direction, and it is not differentiable
at `0`. -/
theorem slopes_that_do_not_fit :
    (∀ f : ℝ × ℝ → ℝ, HasSlope f 0 (1, 0) 0 → HasSlope f 0 (0, 1) 0 → HasSlope f 0 (1, 1) 1 →
      ¬ DifferentiableAt ℝ f 0) ∧
    (∀ (f : ℝ × ℝ → ℝ) (r s u : ℝ), DifferentiableAt ℝ f 0 → HasSlope f 0 (1, 0) r →
      HasSlope f 0 (0, 1) s → HasSlope f 0 (1, 1) u → u = r + s) ∧
    (ridge 0 = 0 ∧ ∀ x y : ℝ, (x, y) ≠ (0, 0) → ridge (x, y) = 2 * x ^ 2 * y / (x ^ 2 + y ^ 2)) ∧
    HasSlope ridge 0 (1, 0) 0 ∧ HasSlope ridge 0 (0, 1) 0 ∧ HasSlope ridge 0 (1, 1) 1 ∧
    (∀ v, ∃ s, HasSlope ridge 0 v s) ∧ ¬ DifferentiableAt ℝ ridge 0 := by
  have sum (f : ℝ × ℝ → ℝ) (r s u : ℝ) (hf : DifferentiableAt ℝ f 0) (h1 : HasSlope f 0 (1, 0) r)
      (h2 : HasSlope f 0 (0, 1) s) (h3 : HasSlope f 0 (1, 1) u) : u = r + s := by
    obtain ⟨L, hL⟩ := hf
    rw [h1.unique (hasSlope_of_hasFDerivAt hL _), h2.unique (hasSlope_of_hasFDerivAt hL _),
      h3.unique (hasSlope_of_hasFDerivAt hL _), ← map_add]
    simp
  have no (f : ℝ × ℝ → ℝ) (h1 : HasSlope f 0 (1, 0) 0) (h2 : HasSlope f 0 (0, 1) 0)
      (h3 : HasSlope f 0 (1, 1) 1) : ¬ DifferentiableAt ℝ f 0 := fun hf => by
    simpa using sum f 0 0 1 hf h1 h2 h3
  have r0 : ridge 0 = 0 := by simp [ridge]
  have slope (v : ℝ × ℝ) : HasSlope ridge 0 v (ridge v) := by
    refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have ht : t ≠ 0 := ht
    beta_reduce
    rw [zero_add, r0, sub_zero, ridge_smul]
    field_simp
  have s1 : HasSlope ridge 0 (1, 0) 0 := by
    convert slope (1, 0) using 1; simp [ridge]
  have s2 : HasSlope ridge 0 (0, 1) 0 := by
    convert slope (0, 1) using 1; simp [ridge]
  have s3 : HasSlope ridge 0 (1, 1) 1 := by
    convert slope (1, 1) using 1; norm_num [ridge]
  exact ⟨no, sum, ⟨r0, fun x y h => ite_eq_right h⟩, s1, s2, s3, fun v => ⟨_, slope v⟩,
    no ridge s1 s2 s3⟩

/-! ### Chains and products -/

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/through-two-machines`. The point
`(t², t³)` is at `(1, 1)` at the time `1`. Its velocity is `(2t, 3t²)`, at the time `1` it is `(2, 3)`.
For every temperature `T` whose derivative at `(1, 1)` takes `(h, k)` to `4h - k`, the temperature at
the moving point changes at the time `1` at the rate `5`. There is such a `T`. -/
theorem through_two_machines :
    let γ : ℝ → ℝ × ℝ := fun t => (t ^ 2, t ^ 3)
    γ 1 = (1, 1) ∧ (∀ t, HasDerivAt γ (2 * t, 3 * t ^ 2) t) ∧ deriv γ 1 = (2, 3) ∧
    (∀ (T : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ), HasFDerivAt T L (1, 1) →
      (∀ h k, L (h, k) = 4 * h - k) → HasDerivAt (fun t => T (γ t)) 5 1) ∧
    (4 * 2 - 3 : ℝ) = 5 ∧
    ∃ (T : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ), HasFDerivAt T L (1, 1) ∧
      ∀ h k, L (h, k) = 4 * h - k := by
  intro γ
  have hγ (t : ℝ) : HasDerivAt γ (2 * t, 3 * t ^ 2) t := by
    simpa using (hasDerivAt_pow 2 t).prodMk (hasDerivAt_pow 3 t)
  have h1 : HasDerivAt γ (2, 3) 1 := by simpa using hγ 1
  have g1 : γ 1 = (1, 1) := by simp [γ]
  refine ⟨g1, hγ, h1.deriv, fun T L hT hL => ?_, by norm_num, ?_⟩
  · have h := (g1.symm ▸ hT : HasFDerivAt T L (γ 1)).comp_hasDerivAt 1 h1
    rw [hL] at h
    norm_num at h
    exact h
  · let L : ℝ × ℝ →L[ℝ] ℝ :=
      (4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
    exact ⟨L, L, L.hasFDerivAt, fun h k => by simp [L]⟩

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/the-cube`, for every size `n ≥ 2` and every
norm. The map `H ↦ A²H + AHA + HA²` is the derivative of the cube at every `A` (option 2), and each of
the other three maps fails to be the derivative at some `A`. Then the expansion of `(A + H)³`, sorted
by the number of factors `H`; the case that `A` and `H` commute; and the example of the explanation,
with two rows and filled up with zeros. -/
theorem the_cube {𝕜 : Type*} [RCLike 𝕜] :
    (∀ (n : ℕ), 2 ≤ n → ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      (e : E ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜),
      (¬ ∀ A, IsDerivative e (fun X => X ^ 3) A (fun H => (3 : 𝕜) • (A ^ 2 * H))) ∧
      (¬ ∀ A, IsDerivative e (fun X => X ^ 3) A (fun H => (3 : 𝕜) • (H * A ^ 2))) ∧
      (∀ A, IsDerivative e (fun X => X ^ 3) A (fun H => A ^ 2 * H + A * H * A + H * A ^ 2)) ∧
      (¬ ∀ A, IsDerivative e (fun X => X ^ 3) A (fun H => A ^ 2 * H + H * A ^ 2))) ∧
    (∀ (n : ℕ) (A H : Matrix (Fin n) (Fin n) 𝕜),
      (A + H) ^ 3 = A ^ 3 + (H * A * A + A * H * A + A * A * H) +
        (H * H * A + H * A * H + A * H * H) + H ^ 3 ∧
      (A * H = H * A → A ^ 2 * H + A * H * A + H * A ^ 2 = (3 : 𝕜) • (A ^ 2 * H))) ∧
    (let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 0; 0, 0]
     let H : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 1; 0, 0]
     A ^ 2 * H + A * H * A + H * A ^ 2 = H ∧ (3 : 𝕜) • (A ^ 2 * H) = (3 : 𝕜) • H ∧
       (3 : 𝕜) • (H * A ^ 2) = 0 ∧ (3 : 𝕜) • H ≠ H ∧ H ≠ 0) ∧
    (∀ (n : ℕ) (i j : Fin n), i ≠ j →
      let A : Matrix (Fin n) (Fin n) 𝕜 := Matrix.single i i 1
      let H : Matrix (Fin n) (Fin n) 𝕜 := Matrix.single i j 1
      A ^ 2 * H + A * H * A + H * A ^ 2 = H ∧ (3 : 𝕜) • (A ^ 2 * H) = (3 : 𝕜) • H ∧
        (3 : 𝕜) • (H * A ^ 2) = 0 ∧ (3 : 𝕜) • H ≠ H ∧ H ≠ 0) := by
  have big (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
      let A : Matrix (Fin n) (Fin n) 𝕜 := Matrix.single i i 1
      let H : Matrix (Fin n) (Fin n) 𝕜 := Matrix.single i j 1
      A ^ 2 * H + A * H * A + H * A ^ 2 = H ∧ (3 : 𝕜) • (A ^ 2 * H) = (3 : 𝕜) • H ∧
        (3 : 𝕜) • (H * A ^ 2) = 0 ∧ (3 : 𝕜) • H ≠ H ∧ H ≠ 0 := by
    intro A H
    have hA : A ^ 2 = A := by simp [A, pow_two]
    have hAH : A * H = H := by simp [A, H]
    have hHA : H * A = 0 := by simp [A, H, hij.symm]
    refine ⟨by rw [hA, hAH, hHA]; simp, by rw [hA, hAH], by rw [hA, hHA, smul_zero],
      fun h => ?_, fun h => ?_⟩
    · simpa [H] using congrFun (congrFun h i) j
    · simpa [H] using congrFun (congrFun h i) j
  have two : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) 𝕜) = Matrix.single 0 0 1 ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) 𝕜) = Matrix.single 0 1 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun n hn E _ _ e => ?_, fun n A H => ⟨by noncomm_ring, fun h => ?_⟩, ?_, big⟩
  · have cube := isDerivative_cube e
    obtain ⟨h1, h2, h3, h4, h5⟩ := big n ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    refine ⟨fun h => ?_, fun h => ?_, cube, fun h => ?_⟩
    · exact h4 (h2.symm.trans ((congrFun ((h _).unique (cube _)) _).trans h1))
    · exact h5 (h1.symm.trans ((congrFun ((cube _).unique (h _)) _).trans h3))
    · have := congrFun (congrFun (congrFun ((h 1).unique (cube 1)) 1) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [one_pow, mul_one, Matrix.add_apply, Matrix.one_apply_eq] at this
      norm_num at this
  · have h1 : A * H * A = A ^ 2 * H := by rw [mul_assoc, ← h, pow_two, mul_assoc]
    have h2 : H * A ^ 2 = A ^ 2 * H := by rw [pow_two, ← mul_assoc, ← h, h1, pow_two]
    rw [h1, h2]
    module
  · rw [two.1, two.2]
    exact big 2 0 1 (by simp)

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/the-inverse`. For every norm: at every
invertible `B` the derivative of the inverse takes `K` to `-B⁻¹KB⁻¹`, and any derivative at the given
`A` takes the given `H` to the matrix with the rows `(-1, -2)` and `(0, -3)`. Then `A` is invertible,
its inverse is the one in the explanation, and multiplying by it on the left halves the first row, on
the right the first column. -/
theorem the_inverse {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![2, 0; 0, 1]
    let H : Matrix (Fin 2) (Fin 2) 𝕜 := !![4, 4; 0, 3]
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      (e : E ≃ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜),
      (∀ B, IsUnit B → IsDerivative e (fun X => X⁻¹) B (fun K => -(B⁻¹ * K * B⁻¹))) ∧
      ∀ D, IsDerivative e (fun X => X⁻¹) A D → D H = !![-1, -2; 0, -3]) ∧
    IsUnit A ∧ A⁻¹ = !![1 / 2, 0; 0, 1] ∧
    (∀ p q r s : 𝕜, A⁻¹ * !![p, q; r, s] = !![p / 2, q / 2; r, s] ∧
      !![p, q; r, s] * A⁻¹ = !![p / 2, q; r / 2, s]) := by
  intro A H
  have mul : A * !![1 / 2, 0; 0, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have inv : A⁻¹ = !![1 / 2, 0; 0, 1] := Matrix.inv_eq_right_inv mul
  have unit : IsUnit A := IsUnit.of_mul_eq_one _ mul
  have sides (p q r s : 𝕜) : A⁻¹ * !![p, q; r, s] = !![p / 2, q / 2; r, s] ∧
      !![p, q; r, s] * A⁻¹ = !![p / 2, q; r / 2, s] := by
    rw [inv]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨fun E _ _ e => ⟨fun B => isDerivative_inverse e, fun D hD => ?_⟩, unit, inv, sides⟩
  rw [hD.unique (isDerivative_inverse e unit)]
  change -(A⁻¹ * !![4, 4; 0, 3] * A⁻¹) = _
  rw [(sides _ _ _ _).1, (sides _ _ _ _).2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Drill `dev.ana.linearise.derivative.step-that-vanished/when-twice`. `AH + HA = 2AH` holds for every
`H` in options 0 and 1 and not in options 2 and 3, where it fails for the `H` in the notes. For each
`A` it says that `HA = AH` for every `H`, and this is so exactly for the multiples of the identity. -/
theorem when_twice {𝕜 : Type*} [RCLike 𝕜] :
    let Twice : Matrix (Fin 2) (Fin 2) 𝕜 → Prop :=
      fun A => ∀ H : Matrix (Fin 2) (Fin 2) 𝕜, A * H + H * A = (2 : 𝕜) • (A * H)
    let N : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 1; 0, 0]
    (Twice !![1, 0; 0, 1] ∧ Twice !![5, 0; 0, 5] ∧ ¬ Twice !![1, 0; 0, 2] ∧
      ¬ Twice !![0, 1; 1, 0]) ∧
    (∀ A H : Matrix (Fin 2) (Fin 2) 𝕜, A * H + H * A = (2 : 𝕜) • (A * H) ↔ H * A = A * H) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) 𝕜, Twice A ↔ ∃ c : 𝕜, A = c • 1) ∧
    !![1, 0; 0, 2] * N ≠ N * !![1, 0; 0, 2] ∧ !![0, 1; 1, 0] * N ≠ N * !![0, 1; 1, 0] := by
  intro Twice N
  have comm (A H : Matrix (Fin 2) (Fin 2) 𝕜) :
      A * H + H * A = (2 : 𝕜) • (A * H) ↔ H * A = A * H := by
    rw [two_smul, add_right_inj]
  have scalar (c : 𝕜) : Twice (c • 1) := fun H => (comm _ _).2 (by simp)
  have n2 : !![1, 0; 0, 2] * N ≠ N * !![1, 0; 0, 2] := fun h => by
    simpa [N] using congrFun (congrFun h 0) 1
  have n3 : !![0, 1; 1, 0] * N ≠ N * !![0, 1; 1, 0] := fun h => by
    simpa [N] using congrFun (congrFun h 0) 0
  refine ⟨⟨?_, ?_, fun h => n2 ((comm _ _).1 (h N)).symm, fun h => n3 ((comm _ _).1 (h N)).symm⟩,
    comm, fun A => ⟨fun h => ⟨A 0 0, ?_⟩, ?_⟩, n2, n3⟩
  · convert scalar 1 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · convert scalar 5 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have h1 := (comm _ _).1 (h !![0, 1; 0, 0])
    have a := congrFun (congrFun h1 0) 0
    have b := congrFun (congrFun h1 0) 1
    have c := congrFun (congrFun ((comm _ _).1 (h !![0, 0; 1, 0])) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, ← c]
  · rintro ⟨c, rfl⟩
    exact scalar c

end Arche.Drills.Items.StepThatVanished
