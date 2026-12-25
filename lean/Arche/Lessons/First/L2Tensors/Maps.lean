import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! The tensor product of two linear maps. `U ⊗[K] V` is Mathlib's `TensorProduct`, and `f ⊗ g` is
Mathlib's `TensorProduct.map f g`, which is characterised in `exists_unique`. -/

namespace Arche.Lessons.First.L2Tensors.Maps
open Module TensorProduct

noncomputable section
variable {K U V U' V' U'' V'' : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
  [AddCommGroup U''] [Module K U''] [AddCommGroup V''] [Module K V'']

/-- Linear maps with the same values on all products are equal. -/
lemma eq_of_products {W : Type*} [AddCommGroup W] [Module K W] {s t : U ⊗[K] V →ₗ[K] W}
    (h : ∀ u v, s (u ⊗ₜ v) = t (u ⊗ₜ v)) : s = t := by
  refine LinearMap.ext fun x => ?_
  induction x with
  | tmul u v => exact h u v
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Step 1. The map `(u, v) ↦ f u ⊗ g v` is bilinear. -/
def products (f : U →ₗ[K] U') (g : V →ₗ[K] V') : U →ₗ[K] V →ₗ[K] U' ⊗[K] V' :=
  LinearMap.mk₂ K (fun u v => f u ⊗ₜ g v)
    (fun u u' v => by rw [map_add, add_tmul]) (fun c u v => by rw [map_smul, smul_tmul'])
    (fun u v v' => by rw [map_add, tmul_add]) (fun c u v => by rw [map_smul, tmul_smul])

/-- Step 1. There is exactly one map with the values `f u ⊗ g v`. -/
lemma exists_unique (f : U →ₗ[K] U') (g : V →ₗ[K] V') :
    ∃! h : U ⊗[K] V →ₗ[K] U' ⊗[K] V', ∀ u v, h (u ⊗ₜ v) = f u ⊗ₜ g v :=
  ⟨lift (products f g), fun u v => by simp [products], fun h hh => eq_of_products fun u v => by
    rw [hh]; simp [products]⟩

/-- Step 1, part (a). -/
lemma identity : map (LinearMap.id : U →ₗ[K] U) (LinearMap.id : V →ₗ[K] V) = LinearMap.id :=
  eq_of_products fun u v => by simp

/-- Step 1, part (a). -/
lemma composite (f : U →ₗ[K] U') (g : V →ₗ[K] V') (f' : U' →ₗ[K] U'') (g' : V' →ₗ[K] V'') :
    map f' g' ∘ₗ map f g = map (f' ∘ₗ f) (g' ∘ₗ g) :=
  eq_of_products fun u v => by simp

/-- A linear map that sends a basis to independent vectors is injective. -/
lemma injective_of_basis {ι : Type*} (b : Basis ι K U) (f : U →ₗ[K] U')
    (h : LinearIndependent K (f ∘ b)) : Function.Injective f := by
  intro x y e
  have val (z : U) : f z = Finsupp.linearCombination K (f ∘ b) (b.repr z) := by
    conv_lhs => rw [← b.linearCombination_repr z]
    rw [Finsupp.apply_linearCombination]
  rw [val, val] at e
  exact b.repr.injective (h e)

/-- The images of a basis under an injective map are part of a basis. -/
lemma part_of_basis {ι : Type*} (b : Basis ι K U) (f : U →ₗ[K] U') (hf : Function.Injective f) :
    ∃ (s : Set U') (B : Basis s K U') (φ : ι → s), Function.Injective φ ∧ ∀ i, B (φ i) = f (b i) := by
  have ind : LinearIndependent K (f ∘ b) := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have on := ind.linearIndepOn_id
  refine ⟨_, Basis.extend on, fun i => ⟨f (b i), Basis.subset_extend on ⟨i, rfl⟩⟩,
    fun i j e => ind.injective (congrArg Subtype.val e), fun i => by simp⟩

/-- Step 2, injective: a basis goes to different members of a basis. -/
lemma injective {f : U →ₗ[K] U'} {g : V →ₗ[K] V'} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (map f g) := by
  let b := Basis.ofVectorSpace K U
  let c := Basis.ofVectorSpace K V
  obtain ⟨s, B, φ, hφ, eB⟩ := part_of_basis b f hf
  obtain ⟨t, C, ψ, hψ, eC⟩ := part_of_basis c g hg
  refine injective_of_basis (b.tensorProduct c) _ ?_
  have e : map f g ∘ b.tensorProduct c = B.tensorProduct C ∘ Prod.map φ ψ := by
    funext ⟨i, j⟩
    simp [Basis.tensorProduct_apply, eB, eC]
  rw [e]
  exact (B.tensorProduct C).linearIndependent.comp _ (hφ.prodMap hψ)

/-- Step 2, surjective: every product is in the image, and the products span. -/
lemma surjective {f : U →ₗ[K] U'} {g : V →ₗ[K] V'} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (map f g) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨u', v', rfl⟩
  obtain ⟨u, rfl⟩ := hf u'
  obtain ⟨v, rfl⟩ := hg v'
  exact ⟨u ⊗ₜ v, by simp⟩

/-- Step 3. `f ⊗ g` factors through `im f ⊗ im g`, by a surjective and an injective map. -/
lemma rank (f : U →ₗ[K] U') (g : V →ₗ[K] V') [FiniteDimensional K (LinearMap.range f)]
    [FiniteDimensional K (LinearMap.range g)] :
    FiniteDimensional K (LinearMap.range (map f g)) ∧
    finrank K (LinearMap.range (map f g)) =
      finrank K (LinearMap.range f) * finrank K (LinearMap.range g) := by
  have factor : map f g = map (LinearMap.range f).subtype (LinearMap.range g).subtype ∘ₗ
      map f.rangeRestrict g.rangeRestrict := by
    rw [composite]; rfl
  have onto := surjective f.surjective_rangeRestrict g.surjective_rangeRestrict
  have inj := injective (LinearMap.range f).injective_subtype (LinearMap.range g).injective_subtype
  have im : LinearMap.range (map f g) =
      LinearMap.range (map (LinearMap.range f).subtype (LinearMap.range g).subtype) := by
    rw [factor, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto)]
  let e := LinearEquiv.ofInjective _ inj
  rw [im]
  refine ⟨e.finiteDimensional, ?_⟩
  rw [← e.finrank_eq, finrank_eq_card_basis
    ((finBasis K (LinearMap.range f)).tensorProduct (finBasis K (LinearMap.range g)))]
  simp

section matrices
variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ]

/-- Step 4, part (c): expand `f u_i ⊗ g v_j`. -/
lemma expansion (b : Basis ι K U) (c : Basis κ K V) (b' : Basis ι' K U') (c' : Basis κ' K V')
    (f : U →ₗ[K] U') (g : V →ₗ[K] V') (i : ι) (j : κ) :
    map f g (b i ⊗ₜ c j) = ∑ p : ι' × κ',
      (LinearMap.toMatrix b b' f p.1 i * LinearMap.toMatrix c c' g p.2 j) • (b' p.1 ⊗ₜ[K] c' p.2) := by
  rw [map_tmul]
  conv_lhs => rw [← b'.sum_repr (f (b i)), ← c'.sum_repr (g (c j)), sum_tmul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_tmul_smul, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]

/-- Step 4, part (c): the coefficients. -/
lemma coefficients (b : Basis ι K U) (c : Basis κ K V) (b' : Basis ι' K U') (c' : Basis κ' K V')
    (f : U →ₗ[K] U') (g : V →ₗ[K] V') (i : ι) (j : κ) (k : ι') (l : κ') :
    (b'.tensorProduct c').repr (map f g (b i ⊗ₜ c j)) (k, l) =
      LinearMap.toMatrix b b' f k i * LinearMap.toMatrix c c' g l j := by
  classical
  have e := expansion b c b' c' f g i j
  simp_rw [← Basis.tensorProduct_apply'] at e
  rw [e, Basis.repr_sum_self]

lemma matrix (b : Basis ι K U) (c : Basis κ K V) (b' : Basis ι' K U') (c' : Basis κ' K V')
    (f : U →ₗ[K] U') (g : V →ₗ[K] V') (k : ι') (l : κ') (i : ι) (j : κ) :
    LinearMap.toMatrix (b.tensorProduct c) (b'.tensorProduct c') (map f g) (k, l) (i, j) =
      LinearMap.toMatrix b b' f k i * LinearMap.toMatrix c c' g l j := by
  rw [LinearMap.toMatrix_apply, Basis.tensorProduct_apply, coefficients]

/-- Step 4: the sum of the diagonal entries. -/
lemma trace_basis (b : Basis ι K U) (c : Basis κ K V) (f : U →ₗ[K] U) (g : V →ₗ[K] V) :
    LinearMap.trace K _ (map f g) = LinearMap.trace K U f * LinearMap.trace K V g := by
  rw [LinearMap.trace_eq_matrix_trace K (b.tensorProduct c), LinearMap.trace_eq_matrix_trace K b,
    LinearMap.trace_eq_matrix_trace K c]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => matrix b c b c f g i j i j

/-- Step 5: `f ⊗ 1` has one block `A` for each vector of the basis of `V`. -/
lemma det_left (b : Basis ι K U) (c : Basis κ K V) (f : U →ₗ[K] U) :
    LinearMap.det (map f (LinearMap.id : V →ₗ[K] V)) = LinearMap.det f ^ Fintype.card κ := by
  have blocks : LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) (map f LinearMap.id) =
      Matrix.blockDiagonal fun _ : κ => LinearMap.toMatrix b b f := by
    ext ⟨k, l⟩ ⟨i, j⟩
    rw [matrix, LinearMap.toMatrix_id, Matrix.blockDiagonal_apply, Matrix.one_apply]
    simp
  rw [← LinearMap.det_toMatrix (b.tensorProduct c), blocks, Matrix.det_blockDiagonal]
  simp

/-- Step 5: `1 ⊗ g` has one block `B` for each vector of the basis of `U`, when the basis is
listed in the other order. -/
lemma det_right (b : Basis ι K U) (c : Basis κ K V) (g : V →ₗ[K] V) :
    LinearMap.det (map (LinearMap.id : U →ₗ[K] U) g) = LinearMap.det g ^ Fintype.card ι := by
  let r := (b.tensorProduct c).reindex (Equiv.prodComm ι κ)
  have blocks : LinearMap.toMatrix r r (map LinearMap.id g) =
      Matrix.blockDiagonal fun _ : ι => LinearMap.toMatrix c c g := by
    ext ⟨l, k⟩ ⟨j, i⟩
    have e : LinearMap.toMatrix r r (map LinearMap.id g) (l, k) (j, i) =
        LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) (map LinearMap.id g)
          (k, l) (i, j) := by
      simp [r, LinearMap.toMatrix_apply]
    rw [e, matrix, LinearMap.toMatrix_id, Matrix.blockDiagonal_apply, Matrix.one_apply]
    simp
  rw [← LinearMap.det_toMatrix r, blocks, Matrix.det_blockDiagonal]
  simp

/-- Step 5: `f ⊗ g = (f ⊗ 1)(1 ⊗ g)`. -/
lemma det_basis (b : Basis ι K U) (c : Basis κ K V) (f : U →ₗ[K] U) (g : V →ₗ[K] V) :
    LinearMap.det (map f g) =
      LinearMap.det f ^ Fintype.card κ * LinearMap.det g ^ Fintype.card ι := by
  have split : map f g = map f LinearMap.id ∘ₗ map LinearMap.id g := by
    rw [composite, LinearMap.comp_id, LinearMap.id_comp]
  rw [split, LinearMap.det_comp, det_left b c, det_right b c]

end matrices

/-- lin.bilinear.maps.proof. The map `f ⊗ g` exists and is unique, and it is `TensorProduct.map f g`;
then parts (a), (b), (c), (d). The spaces may have any dimension in (a) and (b). -/
theorem maps (f : U →ₗ[K] U') (g : V →ₗ[K] V') :
    ((∃! h : U ⊗[K] V →ₗ[K] U' ⊗[K] V', ∀ u v, h (u ⊗ₜ v) = f u ⊗ₜ g v) ∧
      ∀ u v, map f g (u ⊗ₜ v) = f u ⊗ₜ g v) ∧
    -- (a)
    (map (LinearMap.id : U →ₗ[K] U) (LinearMap.id : V →ₗ[K] V) = LinearMap.id ∧
      ∀ (f' : U' →ₗ[K] U'') (g' : V' →ₗ[K] V''),
        map f' g' ∘ₗ map f g = map (f' ∘ₗ f) (g' ∘ₗ g)) ∧
    -- (b)
    ((Function.Injective f → Function.Injective g → Function.Injective (map f g)) ∧
      (Function.Surjective f → Function.Surjective g → Function.Surjective (map f g)) ∧
      (FiniteDimensional K (LinearMap.range f) → FiniteDimensional K (LinearMap.range g) →
        FiniteDimensional K (LinearMap.range (map f g)) ∧
        finrank K (LinearMap.range (map f g)) =
          finrank K (LinearMap.range f) * finrank K (LinearMap.range g))) ∧
    -- (c)
    (∀ {m n m' n' : ℕ} (b : Basis (Fin m) K U) (c : Basis (Fin n) K V)
      (b' : Basis (Fin m') K U') (c' : Basis (Fin n') K V'),
      (∀ i j k l, (b'.tensorProduct c').repr (map f g (b i ⊗ₜ c j)) (k, l) =
        LinearMap.toMatrix b b' f k i * LinearMap.toMatrix c c' g l j) ∧
      LinearMap.toMatrix (b.tensorProduct c) (b'.tensorProduct c') (map f g) =
        Matrix.kronecker (LinearMap.toMatrix b b' f) (LinearMap.toMatrix c c' g)) ∧
    -- (d)
    ∀ (p : U →ₗ[K] U) (q : V →ₗ[K] V), FiniteDimensional K U → FiniteDimensional K V →
      LinearMap.trace K _ (map p q) = LinearMap.trace K U p * LinearMap.trace K V q ∧
      LinearMap.det (map p q) = LinearMap.det p ^ finrank K V * LinearMap.det q ^ finrank K U := by
  refine ⟨⟨exists_unique f g, map_tmul f g⟩, ⟨identity, composite f g⟩,
    ⟨injective, surjective, fun _ _ => rank f g⟩, fun b c b' c' => ⟨coefficients b c b' c' f g, ?_⟩,
    fun p q _ _ => ⟨trace_basis (finBasis K U) (finBasis K V) p q, ?_⟩⟩
  · ext ⟨k, l⟩ ⟨i, j⟩
    exact matrix b c b' c' f g k l i j
  · simpa using det_basis (finBasis K U) (finBasis K V) p q

end
end Arche.Lessons.First.L2Tensors.Maps
