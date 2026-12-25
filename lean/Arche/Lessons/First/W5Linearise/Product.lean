import Arche.Lessons.First.W5Linearise.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit false

/-!
The derivative of a product, for any bounded bilinear map, from the definition in ε and δ.

A bilinear map is `β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W`: it is linear in each argument. That it is bounded is a
hypothesis with a constant `C`, as in the prose.
-/

namespace Arche.Lessons.First.W5Linearise.Product

open Basic

section
variable {𝕜 V V₁ V₂ W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- `β` is bounded: `‖β(x, y)‖ ≤ C ‖x‖ ‖y‖` with a fixed number `C`. -/
def IsBounded (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W) : Prop := ∃ C : ℝ, ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖

/-- The constant may be taken nonnegative. -/
theorem IsBounded.nonneg {β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W} (hβ : IsBounded β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C, hC⟩ := hβ
  refine ⟨|C|, abs_nonneg C, fun x y => (hC x y).trans ?_⟩
  gcongr
  exact le_abs_self C

/-- Step 1. Expand `β(x + k, y + l)`. -/
theorem multiply_out (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W) (x k : V₁) (y l : V₂) :
    β (x + k) (y + l) - β x y = β k y + β x l + β k l := by
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Step 2, the stated map `h ↦ β(A h, y) + β(x, B h)`: it is linear and bounded by
`C (‖A‖ ‖y‖ + ‖x‖ ‖B‖) ‖h‖`. -/
theorem stated_map {β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) (A : V →L[𝕜] V₁) (B : V →L[𝕜] V₂) (x : V₁) (y : V₂) :
    ∃ D : V →L[𝕜] W, ∀ h, D h = β (A h) y + β x (B h) := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun h => β (A h) y + β x (B h)
      map_add' := fun h h' => by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun t h => by
        simp only [map_smul, LinearMap.smul_apply, smul_add, RingHom.id_apply] }
    (C * (‖A‖ * ‖y‖ + ‖x‖ * ‖B‖)) fun h => ?_, fun h => rfl⟩
  calc ‖β (A h) y + β x (B h)‖ ≤ C * ‖A h‖ * ‖y‖ + C * ‖x‖ * ‖B h‖ :=
        (norm_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))
    _ ≤ C * (‖A‖ * ‖h‖) * ‖y‖ + C * ‖x‖ * (‖B‖ * ‖h‖) := by
        gcongr
        · exact A.le_opNorm h
        · exact B.le_opNorm h
    _ = C * (‖A‖ * ‖y‖ + ‖x‖ * ‖B‖) * ‖h‖ := by ring

/-- Certifies `ana.linearise.product.proof`: `p(x) = β(f(x), g(x))` has a derivative `D` at `a`, and
`D h = β(A h, g(a)) + β(f(a), B h)`. That `U` is open is not used: it only makes `D` unique. -/
theorem product {β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W} (hβ : IsBounded β) {U : Set V} {f : V → V₁}
    {g : V → V₂} {a : V} {A : V →L[𝕜] V₁} {B : V →L[𝕜] V₂} (hf : IsDerivOn 𝕜 U f a A)
    (hg : IsDerivOn 𝕜 U g a B) :
    ∃ D : V →L[𝕜] W, (∀ h, D h = β (A h) (g a) + β (f a) (B h)) ∧
      IsDerivOn 𝕜 U (fun x => β (f x) (g x)) a D := by
  obtain ⟨C, hC0, hC⟩ := hβ.nonneg
  obtain ⟨D, hD⟩ := stated_map hC0 hC A B (f a) (g a)
  refine ⟨D, hD, fun η hη => ?_⟩
  -- For small `h` the lengths of `k` and `l` are at most `M ‖h‖`.
  obtain ⟨δ₁, hδ₁, bk⟩ := step_bound hf
  obtain ⟨δ₂, hδ₂, bl⟩ := step_bound hg
  obtain ⟨M, hM0, hMA, hMB⟩ : ∃ M : ℝ, 0 ≤ M ∧ ‖A‖ + 1 ≤ M ∧ ‖B‖ + 1 ≤ M :=
    ⟨max (‖A‖ + 1) (‖B‖ + 1), by positivity, le_max_left _ _, le_max_right _ _⟩
  -- With `‖r(h)‖, ‖s(h)‖ ≤ ε ‖h‖` and `‖h‖ < ε` the error is at most `ε C (‖g a‖ + ‖f a‖ + M²) ‖h‖`.
  obtain ⟨ε, hε, e⟩ : ∃ ε > 0, ε * (C * (‖g a‖ + ‖f a‖ + M ^ 2)) ≤ η := by
    have hK : 0 ≤ C * (‖g a‖ + ‖f a‖ + M ^ 2) := by positivity
    refine ⟨η / (C * (‖g a‖ + ‖f a‖ + M ^ 2) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ₃, hδ₃, hr⟩ := hf ε hε
  obtain ⟨δ₄, hδ₄, hs⟩ := hg ε hε
  refine ⟨min (min (min δ₁ δ₂) (min δ₃ δ₄)) ε, by positivity, fun h hh hu => ?_⟩
  simp only [lt_min_iff] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hh
  have hk : ‖f (a + h) - f a‖ ≤ M * ‖h‖ := (bk h h1 hu).trans (by gcongr)
  have hl : ‖g (a + h) - g a‖ ≤ M * ‖h‖ := (bl h h2 hu).trans (by gcongr)
  have hr := hr h h3 hu
  have hs := hs h h4 hu
  -- The error is `β(r(h), g(a)) + β(f(a), s(h)) + β(k, l)`.
  have err : β (f (a + h)) (g (a + h)) - β (f a) (g a) - D h =
      β (f (a + h) - f a - A h) (g a) + β (f a) (g (a + h) - g a - B h) +
        β (f (a + h) - f a) (g (a + h) - g a) := by
    have := multiply_out β (f a) (f (a + h) - f a) (g a) (g (a + h) - g a)
    rw [add_sub_cancel, add_sub_cancel] at this
    rw [this, hD, map_sub β (f (a + h) - f a) (A h), LinearMap.sub_apply,
      map_sub (β (f a)) (g (a + h) - g a) (B h)]
    abel
  change ‖β (f (a + h)) (g (a + h)) - β (f a) (g a) - D h‖ ≤ η * ‖h‖
  rw [err]
  have t1 : ‖β (f (a + h) - f a - A h) (g a)‖ ≤ C * (ε * ‖h‖) * ‖g a‖ :=
    (hC _ _).trans (by gcongr)
  have t2 : ‖β (f a) (g (a + h) - g a - B h)‖ ≤ C * ‖f a‖ * (ε * ‖h‖) :=
    (hC _ _).trans (by gcongr)
  have t3 : ‖β (f (a + h) - f a) (g (a + h) - g a)‖ ≤ C * M ^ 2 * ‖h‖ ^ 2 :=
    calc _ ≤ C * ‖f (a + h) - f a‖ * ‖g (a + h) - g a‖ := hC _ _
      _ ≤ C * (M * ‖h‖) * (M * ‖h‖) := by gcongr
      _ = C * M ^ 2 * ‖h‖ ^ 2 := by ring
  have t3' : C * M ^ 2 * ‖h‖ ^ 2 ≤ C * M ^ 2 * (ε * ‖h‖) := by
    rw [pow_two ‖h‖]; gcongr
  calc _ ≤ C * (ε * ‖h‖) * ‖g a‖ + C * ‖f a‖ * (ε * ‖h‖) + C * M ^ 2 * (ε * ‖h‖) :=
        (norm_add₃_le).trans (add_le_add (add_le_add t1 t2) (t3.trans t3'))
    _ = ε * (C * (‖g a‖ + ‖f a‖ + M ^ 2)) * ‖h‖ := by ring
    _ ≤ η * ‖h‖ := by gcongr

end

/-! ### The examples of the statement -/

section Examples
variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The product of numbers. -/
theorem numbers : IsBounded (LinearMap.mul 𝕜 𝕜) := ⟨1, fun x y => by simp⟩

/-- An inner product on a real space. Over `ℂ` an inner product is linear in one argument only. -/
theorem inner_product {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ β : H →ₗ[ℝ] H →ₗ[ℝ] ℝ, (∀ x y, β x y = inner ℝ x y) ∧ IsBounded β :=
  ⟨LinearMap.mk₂ ℝ (fun x y => inner ℝ x y) (fun _ _ _ => inner_add_left _ _ _)
      (fun _ _ _ => real_inner_smul_left _ _ _) (fun _ _ _ => inner_add_right _ _ _)
      fun _ _ _ => real_inner_smul_right _ _ _,
    fun _ _ => rfl, 1, fun x y => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y⟩

/-- Over `ℂ` the inner product is not bilinear: on `ℂ` no bilinear map has its values. -/
theorem complex_inner_not_bilinear :
    ¬ ∃ β : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ, ∀ x y, β x y = inner ℂ x y := by
  rintro ⟨β, h⟩
  have h1 : β Complex.I 1 = Complex.I * β 1 1 := by
    have := congrArg (fun φ => φ 1) (β.map_smul Complex.I 1)
    simpa using this
  rw [h, h] at h1
  have := congrArg Complex.im h1
  norm_num at this

/-- The composition of bounded linear maps. -/
theorem composition : ∃ β : (F →L[𝕜] G) →ₗ[𝕜] (E →L[𝕜] F) →ₗ[𝕜] (E →L[𝕜] G),
    (∀ S T, β S T = S.comp T) ∧ IsBounded β :=
  ⟨LinearMap.mk₂ 𝕜 (fun S T => S.comp T) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp),
    fun _ _ => rfl, 1, fun S T => by simpa using S.opNorm_comp_le T⟩

/-- The map `(T, x) ↦ T x`. -/
theorem evaluation : ∃ β : (E →L[𝕜] F) →ₗ[𝕜] E →ₗ[𝕜] F, (∀ T x, β T x = T x) ∧ IsBounded β :=
  ⟨LinearMap.mk₂ 𝕜 (fun T x => T x) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp),
    fun _ _ => rfl, 1, fun T x => by simpa using T.le_opNorm x⟩

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace in
open W5Near.NormMetric (IsNorm) in
/-- The product of matrices, for any norms on the three spaces of matrices. For the largest row sum
`C = 1` will do, and all norms are equivalent. -/
theorem matrices {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {N₁ : Matrix l m 𝕜 → ℝ} {N₂ : Matrix m n 𝕜 → ℝ} {N₃ : Matrix l n 𝕜 → ℝ}
    (h₁ : IsNorm 𝕜 N₁) (h₂ : IsNorm 𝕜 N₂) (h₃ : IsNorm 𝕜 N₃) :
    ∃ C : ℝ, ∀ (S : Matrix l m 𝕜) (T : Matrix m n 𝕜), N₃ (S * T) ≤ C * N₁ S * N₂ T := by
  obtain ⟨_, C₁, _, hC₁, e₁⟩ := equivalent_of_finite h₁ (isNorm_norm (𝕜 := 𝕜))
  obtain ⟨_, C₂, _, hC₂, e₂⟩ := equivalent_of_finite h₂ (isNorm_norm (𝕜 := 𝕜))
  obtain ⟨_, C₃, _, hC₃, e₃⟩ := equivalent_of_finite (isNorm_norm (𝕜 := 𝕜)) h₃
  refine ⟨C₃ * C₁ * C₂, fun S T => ?_⟩
  have h1 := h₁.nonneg S
  calc N₃ (S * T) ≤ C₃ * ‖S * T‖ := (e₃ _).2
    _ ≤ C₃ * (‖S‖ * ‖T‖) := by gcongr; exact Matrix.linfty_opNorm_mul S T
    _ ≤ C₃ * ((C₁ * N₁ S) * (C₂ * N₂ T)) := by
        gcongr
        · exact (e₁ S).2
        · exact (e₂ T).2
    _ = C₃ * C₁ * C₂ * N₁ S * N₂ T := by ring

end Examples

end Arche.Lessons.First.W5Linearise.Product
