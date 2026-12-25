import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The derivative of the inverse

Certificate for `ana.linearise.eg-inverse`. `G` is the set of the bounded linear maps with a bounded
inverse, and `f A = A⁻¹` on `G` (Mathlib's `Ring.inverse`, which has the value `0` outside `G`).
That `G` is open and `f` is continuous on `G` is cited from Mathlib, as the prose cites
`ana.contract.perturbation`. Mathlib's derivatives of `Ring.inverse` and of `x⁻¹` are not used.
-/

namespace Arche.Lessons.First.W5Linearise.Inverse

open Filter Topology Asymptotics

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The bounded linear maps that have a bounded inverse. -/
def G (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] : Set (V →L[𝕜] V) :=
  {A | ∃ B : V →L[𝕜] V, A * B = 1 ∧ B * A = 1}

/-- The inverse. -/
noncomputable def f (A : V →L[𝕜] V) : V →L[𝕜] V := Ring.inverse A

theorem mem_G {A : V →L[𝕜] V} : A ∈ G 𝕜 V ↔ IsUnit A :=
  ⟨fun ⟨B, h, h'⟩ => ⟨⟨A, B, h, h'⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ ⟨_, u.mul_inv, u.inv_mul⟩⟩

theorem mul_f {A : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) : A * f A = 1 :=
  Ring.mul_inverse_cancel A (mem_G.1 hA)

theorem f_mul {A : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) : f A * A = 1 :=
  Ring.inverse_mul_cancel A (mem_G.1 hA)

/-- The linear map `H ↦ -A⁻¹HA⁻¹`, bounded. -/
noncomputable def D (A : V →L[𝕜] V) : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V) :=
  -ContinuousLinearMap.mulLeftRight 𝕜 (V →L[𝕜] V) (f A) (f A)

theorem D_apply (A H : V →L[𝕜] V) : D A H = -(f A * H * f A) := rfl

/-! ### The calculation -/

/-- Multiply `A - (A+H) = -H` by `(A+H)⁻¹` on the left and by `A⁻¹` on the right. -/
theorem change {A H : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) (hH : A + H ∈ G 𝕜 V) :
    f (A + H) - f A = -(f (A + H) * H * f A) := by
  have start : A - (A + H) = -H := by abel
  calc f (A + H) - f A = f (A + H) * (A * f A) - f (A + H) * (A + H) * f A := by
        rw [mul_f hA, f_mul hH, mul_one, one_mul]
    _ = f (A + H) * (A - (A + H)) * f A := by noncomm_ring
    _ = _ := by rw [start]; noncomm_ring

/-- The error. -/
theorem error {A H : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) (hH : A + H ∈ G 𝕜 V) :
    f (A + H) - f A + f A * H * f A = (f A - f (A + H)) * H * f A := by
  rw [change hA hH]
  noncomm_ring

/-- The bound for the error. -/
theorem error_le {A H : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) (hH : A + H ∈ G 𝕜 V) :
    ‖f (A + H) - f A + f A * H * f A‖ ≤ ‖f A - f (A + H)‖ * ‖f A‖ * ‖H‖ := by
  rw [error hA hH, mul_right_comm]
  exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)

section Complete
variable [CompleteSpace V]

/-- The cited `ana.contract.perturbation`: `G` is open. -/
theorem isOpen_G : IsOpen (G 𝕜 V) := by
  have : G 𝕜 V = {A | IsUnit A} := Set.ext fun _ => mem_G
  rw [this]
  exact Units.isOpen

/-- The cited `ana.contract.perturbation`: the inverse is continuous on `G`. -/
theorem continuousAt_f {A : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) : ContinuousAt f A := by
  obtain ⟨u, rfl⟩ := mem_G.1 hA
  exact NormedRing.inverse_continuousAt u

/-- The first factor of the bound tends to `0`, so `f` is differentiable at `A`. -/
theorem hasFDerivAt_f {A : V →L[𝕜] V} (hA : A ∈ G 𝕜 V) : HasFDerivAt f (D A) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have shift : Tendsto (fun H : V →L[𝕜] V => A + H) (𝓝 0) (𝓝 A) := by
    simpa using (continuous_const_add A).tendsto 0
  have small : Tendsto (fun H => ‖f A - f (A + H)‖ * ‖f A‖) (𝓝 0) (𝓝 0) := by
    have := ((tendsto_const_nhds (x := f A)).sub ((continuousAt_f hA).tendsto.comp shift)).norm
    simpa using this.mul_const ‖f A‖
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [shift (isOpen_G.mem_nhds hA), small.eventually (gt_mem_nhds hε)] with H hH hs
  rw [D_apply, sub_neg_eq_add]
  exact (error_le hA hH).trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg H))

end Complete

/-! ### For numbers -/

/-- The rule for `1/x`, from the case `V = ℝ`: the number `x` is the map `y ↦ xy`. -/
theorem numbers {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x : ℝ => x⁻¹) (-(1 / x ^ 2)) x := by
  let S : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.mul ℝ ℝ
  have mem {y : ℝ} (hy : y ≠ 0) : S y ∈ G ℝ ℝ :=
    ⟨S y⁻¹, by ext; simp [S, hy], by ext; simp [S, hy]⟩
  have value {y : ℝ} (hy : y ≠ 0) : f (S y) = S y⁻¹ := by
    calc f (S y) = f (S y) * (S y * S y⁻¹) := by
          rw [show S y * S y⁻¹ = 1 by ext; simp [S, hy], mul_one]
      _ = _ := by rw [← mul_assoc, f_mul (mem hy), one_mul]
  have h := ((hasFDerivAt_f (mem hx)).comp_hasDerivAt x S.hasDerivAt).clm_apply
    (hasDerivAt_const x (1 : ℝ))
  have h' : HasDerivAt (fun y : ℝ => f (S y) 1) (-(1 / x ^ 2)) x := by
    have slope : D (S x) (S 1) 1 + f (S x) 0 = -(1 / x ^ 2) := by
      rw [D_apply, value hx]
      simp [S]
      ring
    rw [← slope]
    exact h
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  rw [value hy]
  simp [S]

/-! ### Without knowing that it is differentiable -/

/-- If `f` has a derivative `L` at `A`, the product rule for `A f(A) = 1` gives the formula. -/
theorem formula [CompleteSpace V] {A : V →L[𝕜] V} (hA : A ∈ G 𝕜 V)
    {L : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V)} (h : HasFDerivAt f L A) (H : V →L[𝕜] V) :
    H * f A + A * L H = 0 ∧ L H = -(f A * H * f A) := by
  have product := (hasFDerivAt_id (𝕜 := 𝕜) A).mul' h
  have const : HasFDerivAt (fun X : V →L[𝕜] V => id X * f X)
      (0 : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V)) A := by
    refine (hasFDerivAt_const (1 : V →L[𝕜] V) A).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_G.mem_nhds hA] with X hX
    exact mul_f hX
  have zero : H * f A + A * L H = 0 :=
    (add_comm _ _).trans (DFunLike.congr_fun (product.unique const) H)
  refine ⟨zero, ?_⟩
  calc L H = f A * (H * f A + A * L H) - f A * H * f A + (1 - f A * A) * L H := by noncomm_ring
    _ = _ := by rw [zero, f_mul hA]; simp

/-- `ana.linearise.eg-inverse`. The Banach space `V` may be `{0}`. In this order: what `f` is; the
cited facts; the change, the error and its bound; the derivative; the rule for numbers; and the
formula by the product rule, if a derivative is given. -/
theorem inverse (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [CompleteSpace V] :
    (∀ A ∈ G 𝕜 V, A * f A = 1 ∧ f A * A = 1) ∧
    (IsOpen (G 𝕜 V) ∧ ContinuousOn f (G 𝕜 V)) ∧
    (∀ A H : V →L[𝕜] V, A ∈ G 𝕜 V → A + H ∈ G 𝕜 V →
      f (A + H) - f A = -(f (A + H) * H * f A) ∧
      f (A + H) - f A + f A * H * f A = (f A - f (A + H)) * H * f A ∧
      ‖f (A + H) - f A + f A * H * f A‖ ≤ ‖f A - f (A + H)‖ * ‖f A‖ * ‖H‖) ∧
    (∀ A ∈ G 𝕜 V, ∃ L : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V),
      HasFDerivAt f L A ∧ ∀ H, L H = -(f A * H * f A)) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => x⁻¹) (-(1 / x ^ 2)) x) ∧
    (∀ A ∈ G 𝕜 V, ∀ L : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V), HasFDerivAt f L A →
      ∀ H, H * f A + A * L H = 0 ∧ L H = -(f A * H * f A)) :=
  ⟨fun _ hA => ⟨mul_f hA, f_mul hA⟩,
    ⟨isOpen_G, fun _ hA => (continuousAt_f hA).continuousWithinAt⟩,
    fun _ _ hA hH => ⟨change hA hH, error hA hH, error_le hA hH⟩,
    fun A hA => ⟨D A, hasFDerivAt_f hA, D_apply A⟩, fun _ => numbers, fun _ hA _ => formula hA⟩

end Arche.Lessons.First.W5Linearise.Inverse
