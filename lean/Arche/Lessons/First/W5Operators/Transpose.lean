import Arche.Lessons.First.W5Operators.DualNorm

/-!
# The transpose of a bounded linear map

Certificate for `ana.operators.transpose.proof`. The transpose `T*` is constructed as the bounded
linear map `g ↦ g ∘ T` from `W*` to `V*`. The functional that shows the full length of `T x` and the
map `J` into the second dual come from the certificate of `ana.operators.dual-norm`.
-/

namespace Arche.Lessons.First.W5Operators.Transpose

open DualNorm

variable {𝕜 : Type*} [RCLike 𝕜]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-! ## Step 1: the norm does not grow -/

/-- `g ↦ g ∘ T` is linear in `g`. -/
def transposeLinear (T : V →L[𝕜] W) : StrongDual 𝕜 W →ₗ[𝕜] StrongDual 𝕜 V where
  toFun g := g.comp T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The composite `g ∘ T` has at most the norm `‖T‖ ‖g‖`. -/
theorem norm_transposeLinear_le (T : V →L[𝕜] W) (g : StrongDual 𝕜 W) :
    ‖transposeLinear T g‖ ≤ ‖T‖ * ‖g‖ :=
  (g.opNorm_comp_le T).trans_eq (mul_comm _ _)

/-- The transpose `T* : W* → V*`, a bounded linear map. -/
noncomputable def transpose (T : V →L[𝕜] W) : StrongDual 𝕜 W →L[𝕜] StrongDual 𝕜 V :=
  (transposeLinear T).mkContinuous ‖T‖ (norm_transposeLinear_le T)

theorem transpose_apply (T : V →L[𝕜] W) (g : StrongDual 𝕜 W) : transpose T g = g.comp T := rfl

theorem norm_transpose_le (T : V →L[𝕜] W) : ‖transpose T‖ ≤ ‖T‖ :=
  (transposeLinear T).mkContinuous_norm_le (norm_nonneg T) (norm_transposeLinear_le T)

/-! ## Step 2: the norm does not shrink -/

theorem le_norm_transpose (T : V →L[𝕜] W) : ‖T‖ ≤ ‖transpose T‖ := by
  refine T.opNorm_le_bound (transpose T).opNorm_nonneg fun x => ?_
  by_cases hx : T x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (transpose T).opNorm_nonneg (norm_nonneg x)
  -- a functional `g` of norm `1` with `g (T x) = ‖T x‖`
  obtain ⟨g, ng, hg⟩ := exists_functional (𝕜 := 𝕜) hx
  calc ‖T x‖ = ‖transpose T g x‖ := by
        rw [transpose_apply, ContinuousLinearMap.comp_apply, hg, RCLike.norm_ofReal, abs_norm]
    _ ≤ ‖transpose T g‖ * ‖x‖ := (transpose T g).le_opNorm x
    _ ≤ ‖transpose T‖ * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        simpa [ng] using (transpose T).le_opNorm g

/-! ## Step 3: compositions and the second dual -/

/-- `(T ∘ S)* g = g ∘ T ∘ S = S* (T* g)`. -/
theorem transpose_comp (T : V →L[𝕜] W) (S : U →L[𝕜] V) :
    transpose (T.comp S) = (transpose S).comp (transpose T) :=
  ContinuousLinearMap.ext fun g => ContinuousLinearMap.ext fun x =>
    show g (T (S x)) = (transpose T g) (S x) from rfl

theorem transpose_id :
    transpose (ContinuousLinearMap.id 𝕜 V) = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 V) :=
  ContinuousLinearMap.ext fun g => ContinuousLinearMap.ext fun x => show g x = g x from rfl

/-- `g ∘ T` depends linearly on `T`, because `g` is linear. -/
theorem transpose_add (S T : V →L[𝕜] W) : transpose (S + T) = transpose S + transpose T :=
  ContinuousLinearMap.ext fun g => ContinuousLinearMap.ext fun x => map_add g (S x) (T x)

theorem transpose_smul (t : 𝕜) (T : V →L[𝕜] W) : transpose (t • T) = t • transpose T :=
  ContinuousLinearMap.ext fun g => ContinuousLinearMap.ext fun x => map_smul g t (T x)

/-- `(T** (J x)) g = (J x) (T* g) = (T* g) x = g (T x) = (J (T x)) g`. -/
theorem bitranspose_J (T : V →L[𝕜] W) (x : V) :
    transpose (transpose T) (J 𝕜 V x) = J 𝕜 W (T x) :=
  ContinuousLinearMap.ext fun g =>
    calc transpose (transpose T) (J 𝕜 V x) g = J 𝕜 V x (transpose T g) := rfl
      _ = transpose T g x := J_apply x _
      _ = g (T x) := rfl
      _ = J 𝕜 W (T x) g := (J_apply (T x) g).symm

variable (𝕜 U V W) in
/-- `ana.operators.transpose.proof`. (a) `T*`, with `T* g = g ∘ T`, is a bounded linear map with
`‖T*‖ = ‖T‖`. (b) The transpose of `T ∘ S` is `S* ∘ T*`, that of the identity is the identity, and
`T ↦ T*` is linear. (c) `T** ∘ J = J ∘ T`. -/
theorem transpose_theorem :
    (∀ T : V →L[𝕜] W, (∀ g, transpose T g = g.comp T) ∧ ‖transpose T‖ = ‖T‖) ∧
    (∀ (T : V →L[𝕜] W) (S : U →L[𝕜] V),
      transpose (T.comp S) = (transpose S).comp (transpose T)) ∧
    transpose (ContinuousLinearMap.id 𝕜 V) = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 V) ∧
    (∀ S T : V →L[𝕜] W, transpose (S + T) = transpose S + transpose T) ∧
    (∀ (t : 𝕜) (T : V →L[𝕜] W), transpose (t • T) = t • transpose T) ∧
    (∀ T : V →L[𝕜] W, ⇑(transpose (transpose T)) ∘ ⇑(J 𝕜 V) = ⇑(J 𝕜 W) ∘ ⇑T) :=
  ⟨fun T => ⟨transpose_apply T, (norm_transpose_le T).antisymm (le_norm_transpose T)⟩,
    transpose_comp, transpose_id, transpose_add, transpose_smul,
    fun T => funext (bitranspose_J T)⟩

end Arche.Lessons.First.W5Operators.Transpose
