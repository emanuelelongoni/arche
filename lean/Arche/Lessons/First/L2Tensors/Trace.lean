import Arche.Lessons.First.L2Tensors.Exists
import Arche.Lessons.MissingAlgebra.Forms.TensorBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-! The trace of an operator, defined on `V* ⊗ V` by `tr (f ⊗ w) = f w`. -/

namespace Arche.Lessons.First.L2Tensors.Trace
open Module Arche.Lessons.Linear.Tensor Arche.Lessons.MissingAlgebra.Forms

noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The operator `v ↦ f v • w`, for which the prose writes `f ⊗ w`. -/
def product (f : Dual K V) (w : W) : V →ₗ[K] W := f.smulRight w

lemma product_apply (f : Dual K V) (w : W) (v : V) : product f w v = f v • w := rfl

section Definition
variable (K V)

/-- Step 1. The value `f w` is linear in `f` and in `w`, so exactly one linear map has it. -/
lemma on_tensors : ∃! τ : Tensor K (Dual K V) V →ₗ[K] K, ∀ f w, τ (tmul K f w) = f w :=
  (Exists.linearization K (Dual K V) V).1 K (fun f w => f w)
    ⟨fun a b f f' w => by simp, fun a b f w w' => by simp⟩

/-- The map of part (a). -/
def tr : Tensor K (Dual K V) V →ₗ[K] K := (on_tensors K V).choose

lemma tr_tmul (f : Dual K V) (w : V) : tr K V (tmul K f w) = f w :=
  (on_tensors K V).choose_spec.1 f w

/-- lin.multilinear.tensor-basis: `V* ⊗ V` is the space of all operators on `V`. -/
lemma operators [FiniteDimensional K V] :
    ∃ Φ : Tensor K (Dual K V) V ≃ₗ[K] (V →ₗ[K] V), ∀ f w, Φ (tmul K f w) = product f w := by
  obtain ⟨Φ, h, _⟩ := TensorBasis.phi_exists (K := K) (V := V) (W := V)
  exact ⟨LinearEquiv.ofBijective Φ
    ⟨TensorBasis.phi_injective h, (TensorBasis.phi_surjective h).mpr (.inl inferInstance)⟩,
    fun f w => LinearMap.ext fun v => h f w v⟩

/-- The identification of `V* ⊗ V` with the operators on `V`. -/
def Φ [FiniteDimensional K V] : Tensor K (Dual K V) V ≃ₗ[K] (V →ₗ[K] V) := (operators K V).choose

lemma Φ_tmul [FiniteDimensional K V] (f : Dual K V) (w : V) : Φ K V (tmul K f w) = product f w :=
  (operators K V).choose_spec f w

/-- The trace of an operator: `tr` of the tensor that the operator is. -/
def trace [FiniteDimensional K V] : (V →ₗ[K] V) →ₗ[K] K := tr K V ∘ₗ (Φ K V).symm.toLinearMap

end Definition

lemma trace_product [FiniteDimensional K V] (f : Dual K V) (w : V) :
    trace K V (product f w) = f w := by
  rw [← Φ_tmul, trace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, tr_tmul]

section Diagonal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Step 2. `T = ∑ a i j • e_j* ⊗ e_i`, because both sides agree on every basis vector. -/
lemma expansion (e : Basis ι K V) (T : V →ₗ[K] V) :
    T = ∑ i, ∑ j, LinearMap.toMatrix e e T i j • product (e.coord j) (e i) := by
  refine e.ext fun l => ?_
  have right : (∑ i, ∑ j, LinearMap.toMatrix e e T i j • product (e.coord j) (e i)) (e l) =
      ∑ i, LinearMap.toMatrix e e T i l • e i := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, product_apply, Basis.coord_apply,
      Basis.repr_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single l (fun j _ hj => by simp [Ne.symm hj])
      (fun h => (h (Finset.mem_univ l)).elim)]
    simp
  rw [right]
  simp only [LinearMap.toMatrix_apply]
  exact (e.sum_repr (T (e l))).symm

/-- Step 2. The trace is the sum of the diagonal entries. -/
lemma diagonal [FiniteDimensional K V] (e : Basis ι K V) (T : V →ₗ[K] V) :
    trace K V T = ∑ i, LinearMap.toMatrix e e T i i := by
  conv_lhs => rw [expansion e T]
  simp only [map_sum, map_smul, trace_product, Basis.coord_apply, Basis.repr_self, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun h => (h (Finset.mem_univ i)).elim)]
  simp

end Diagonal

/-- Step 3. Every linear map from a space of finite dimension is a sum of products. -/
lemma sum_of_products [FiniteDimensional K V] (T : V →ₗ[K] W) :
    ∃ (n : ℕ) (f : Fin n → Dual K V) (w : Fin n → W), T = ∑ m, product (f m) (w m) := by
  obtain ⟨Φ, h, _⟩ := TensorBasis.phi_exists (K := K) (V := V) (W := W)
  obtain ⟨t, rfl⟩ := (TensorBasis.phi_surjective h).mpr (.inl inferInstance) T
  obtain ⟨n, r, f, w, rfl⟩ := (spans K (Dual K V) W).1 t
  refine ⟨n, fun m => r m • f m, w, LinearMap.ext fun v => ?_⟩
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h _ _ _, product_apply,
    smul_eq_mul, mul_smul]

/-- Step 3. The composite of two products is a multiple of a product. -/
lemma product_comp {X : Type*} [AddCommGroup X] [Module K X] (g : Dual K W) (x : X) (f : Dual K V)
    (w : W) : product g x ∘ₗ product f w = g w • product f x :=
  LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, product_apply, map_smul, smul_smul,
      mul_comm]

/-- Step 3. Both sides are linear in `S` and in `T`, so it is enough to compare them on products. -/
lemma exchange [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] W) (S : W →ₗ[K] V) :
    trace K V (S ∘ₗ T) = trace K W (T ∘ₗ S) := by
  have products (f : Dual K V) (w : W) (g : Dual K W) (x : V) :
      trace K V (product g x ∘ₗ product f w) = trace K W (product f w ∘ₗ product g x) := by
    rw [product_comp, product_comp, map_smul, map_smul, trace_product, trace_product, smul_eq_mul,
      smul_eq_mul, mul_comm]
  obtain ⟨n, f, w, rfl⟩ := sum_of_products T
  obtain ⟨m, g, x, rfl⟩ := sum_of_products S
  have left : (∑ b, product (g b) (x b)) ∘ₗ (∑ a, product (f a) (w a)) =
      ∑ a, ∑ b, product (g b) (x b) ∘ₗ product (f a) (w a) :=
    LinearMap.ext fun v => by simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  have right : (∑ a, product (f a) (w a)) ∘ₗ (∑ b, product (g b) (x b)) =
      ∑ b, ∑ a, product (f a) (w a) ∘ₗ product (g b) (x b) :=
    LinearMap.ext fun y => by simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [left, right]
  simp only [map_sum, products]
  exact Finset.sum_comm

/-- Step 4. The image and the kernel of a projection are complementary. -/
lemma image_kernel {P : V →ₗ[K] V} (hP : P ∘ₗ P = P) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  have twice (v : V) : P (P v) = P v := LinearMap.congr_fun hP v
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ zero
    rwa [LinearMap.mem_ker, twice] at zero
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨P v, ⟨v, rfl⟩, v - P v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, twice, sub_self]

/-- Step 4. In a basis of the image followed by a basis of the kernel the matrix is diagonal, with
ones for the image and zeros for the kernel. -/
lemma projection [FiniteDimensional K V] {P : V →ₗ[K] V} (hP : P ∘ₗ P = P) :
    trace K V P = (finrank K (LinearMap.range P) : K) := by
  let e := ((finBasis K (LinearMap.range P)).prod (finBasis K (LinearMap.ker P))).map
    (Submodule.prodEquivOfIsCompl _ _ (image_kernel hP))
  have image (i) : P (e (.inl i)) = e (.inl i) := by
    have he : e (.inl i) = (finBasis K (LinearMap.range P) i : V) := by simp [e]
    obtain ⟨v, hv⟩ := (finBasis K (LinearMap.range P) i).2
    rw [he, ← hv]
    exact LinearMap.congr_fun hP v
  have kernel (i) : P (e (.inr i)) = 0 := by
    have he : e (.inr i) = (finBasis K (LinearMap.ker P) i : V) := by simp [e]
    rw [he]
    exact (finBasis K (LinearMap.ker P) i).2
  have matrix : LinearMap.toMatrix e e P = Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => 0) := by
    ext a b
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    rcases b with b | b
    · rw [image, Basis.repr_self, Finsupp.single_apply]
      rcases a with a | a <;> simp [eq_comm]
    · rw [kernel]
      rcases a with a | a <;> simp
  rw [diagonal e, matrix]
  simp

/-- **lin.bilinear.trace.proof.** `V` has finite dimension. The tensors `V* ⊗ V` are the operators
on `V`, with `f ⊗ w` as `v ↦ f v • w`, and `trace` is `tr` read on operators.
(a) `tr` is the only linear map with `tr (f ⊗ w) = f w`. (b) The trace is the sum of the diagonal
entries of the matrix in every basis. (c) `tr (ST) = tr (TS)`. (d) A projection has the trace
`dim (im P) · 1`. -/
theorem traces (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ((∀ f w v, Φ K V (tmul K f w) v = f v • w) ∧ ∀ t, trace K V (Φ K V t) = tr K V t) ∧
    ((∀ f w, tr K V (tmul K f w) = f w) ∧
      ∃! τ : Tensor K (Dual K V) V →ₗ[K] K, ∀ f w, τ (tmul K f w) = f w) ∧
    (∀ (T : V →ₗ[K] V) (ι : Type*) [Fintype ι] [DecidableEq ι] (e : Basis ι K V),
      trace K V T = ∑ i, LinearMap.toMatrix e e T i i) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W] (T : V →ₗ[K] W)
      (S : W →ₗ[K] V), trace K V (S ∘ₗ T) = trace K W (T ∘ₗ S)) ∧
    ∀ P : V →ₗ[K] V, P ∘ₗ P = P → trace K V P = (finrank K (LinearMap.range P) : K) :=
  ⟨⟨fun f w v => by rw [Φ_tmul, product_apply], fun t => by simp [trace]⟩,
    ⟨tr_tmul K V, on_tensors K V⟩, fun T _ _ _ e => diagonal e T,
    fun _ _ _ _ T S => exchange T S, fun _ hP => projection hP⟩

end
end Arche.Lessons.First.L2Tensors.Trace
