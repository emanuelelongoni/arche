import Arche.Lessons.MissingAlgebra.Descent.VectorSpaces
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.IsTensorProduct

/-! Tensor powers of a space, extension of the scalars, and semilinear maps. Auxiliary facts for
`Forms.lean`: the tensor power of a space obtained by extending the scalars is obtained in the same
way, by a comparison of bases, and a semilinear map acts on the tensor powers. -/

open scoped TensorProduct
open Module PiTensorProduct

namespace Arche.Lessons.MissingAlgebra.Descent.TensorPowers

open VectorSpaces

/-- The tensor power `V^{⊗n}` over `F`. -/
abbrev TP (F : Type*) [Field F] (n : ℕ) (V : Type*) [AddCommGroup V] [Module F V] :=
  PiTensorProduct F fun _ : Fin n => V

theorem tp_induction {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    {P : TP F n V → Prop} (x : TP F n V) (h : ∀ (r : F) (v : Fin n → V), P (r • tprod F v))
    (ha : ∀ x y, P x → P y → P (x + y)) : P x :=
  PiTensorProduct.induction_on x h ha

section Extension
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module L U] [Module K U]
  [IsScalarTower K L U]

/-- The map `V^{⊗n} → U^{⊗n}` given by a linear map `V → U` over `K`. -/
noncomputable def emb (f : V →ₗ[K] U) (n : ℕ) : TP K n V →ₗ[K] TP L n U :=
  PiTensorProduct.lift
    { toFun := fun v => tprod L fun i => f (v i)
      map_update_add' := fun v i x y => by
        have h : ∀ z, (fun j => f (Function.update v i z j)) =
            Function.update (fun j => f (v j)) i (f z) := fun z => funext fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h, h, h, map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun v i c x => by
        have h : ∀ z, (fun j => f (Function.update v i z j)) =
            Function.update (fun j => f (v j)) i (f z) := fun z => funext fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h, h, map_smul, ← algebraMap_smul L c (f x), MultilinearMap.map_update_smul]
        exact algebraMap_smul L c _ }

@[simp] theorem emb_tprod (f : V →ₗ[K] U) (n : ℕ) (v : Fin n → V) :
    emb (L := L) f n (tprod K v) = tprod L fun i => f (v i) := by
  rw [emb, PiTensorProduct.lift.tprod]; rfl

/-- A linear map that sends a basis over `K` to a basis over `L` extends the scalars. -/
theorem baseChange_of_basis {f : V →ₗ[K] U} {ι : Type*} (b : Basis ι K V) (B : Basis ι L U)
    (h : ∀ i, f (b i) = B i) : IsBaseChange L f :=
  IsBaseChange.of_equiv ((b.baseChange L).equiv B (Equiv.refl ι)) fun x => by
    have : ((((b.baseChange L).equiv B (Equiv.refl ι)).toLinearMap.restrictScalars K) ∘ₗ
        TensorProduct.mk K L V 1) = f := b.ext fun i => by
      have h1 := (b.baseChange L).equiv_apply i B (Equiv.refl ι)
      rw [Basis.baseChange_apply] at h1
      exact h1.trans (h i).symm
    exact LinearMap.congr_fun this x

/-- The basis of `U` that comes from one of `V`. -/
noncomputable def upBasis {f : V →ₗ[K] U} (hf : IsBaseChange L f) {ι : Type*} (b : Basis ι K V) :
    Basis ι L U := (b.baseChange L).map hf.equiv

theorem upBasis_apply {f : V →ₗ[K] U} (hf : IsBaseChange L f) {ι : Type*} (b : Basis ι K V) (i : ι) :
    upBasis hf b i = f (b i) := by
  rw [upBasis, Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]

/-- The comparison of bases: `L ⊗ V^{⊗n} ≅ U^{⊗n}` if `L ⊗ V ≅ U`. -/
theorem baseChange_emb {f : V →ₗ[K] U} (hf : IsBaseChange L f) (n : ℕ) :
    IsBaseChange L (emb (L := L) f n) := by
  let b := Basis.ofVectorSpace K V
  refine baseChange_of_basis (Basis.piTensorProduct fun _ : Fin n => b)
    (Basis.piTensorProduct fun _ : Fin n => upBasis hf b) fun p => ?_
  rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, emb_tprod]
  simp only [upBasis_apply]

/-- The extension of a map `V^{⊗m} → V^{⊗n}`. -/
noncomputable def extPow {f : V →ₗ[K] U} (hf : IsBaseChange L f) {m n : ℕ}
    (g : TP K m V →ₗ[K] TP K n V) : TP L m U →ₗ[L] TP L n U :=
  IsBaseChange.lift (baseChange_emb hf m) ((emb (L := L) f n).comp g)

theorem extPow_emb {f : V →ₗ[K] U} (hf : IsBaseChange L f) {m n : ℕ}
    (g : TP K m V →ₗ[K] TP K n V) (x : TP K m V) :
    extPow hf g (emb (L := L) f m x) = emb (L := L) f n (g x) :=
  IsBaseChange.lift_eq (baseChange_emb hf m) ((emb (L := L) f n).comp g) x

theorem upBasis_repr {f : V →ₗ[K] U} (hf : IsBaseChange L f) {ι : Type*} (b : Basis ι K V) (x : V)
    (i : ι) : (upBasis hf b).repr (f x) i = algebraMap K L (b.repr x i) := by
  have : ((upBasis hf b).repr.toLinearMap.restrictScalars K) ∘ₗ f =
      Finsupp.mapRange.linearMap (Algebra.linearMap K L) ∘ₗ b.repr.toLinearMap := b.ext fun j => by
    simp [← upBasis_apply hf b]
  exact DFunLike.congr_fun (LinearMap.congr_fun this x) i

theorem baseChange_injective {f : V →ₗ[K] U} (hf : IsBaseChange L f) : Function.Injective f := by
  let b := Basis.ofVectorSpace K V
  intro x y h
  refine b.ext_elem fun i => (algebraMap K L).injective ?_
  rw [← upBasis_repr hf, ← upBasis_repr hf, h]

theorem emb_injective {f : V →ₗ[K] U} (hf : IsBaseChange L f) (n : ℕ) :
    Function.Injective (emb (L := L) f n) := baseChange_injective (baseChange_emb hf n)

variable [FiniteDimensional K L] [IsGalois K L]

/-- The fixed elements of a semilinear action that fixes a form `V` of `U` are the elements of `V`. -/
theorem fixed_of_baseChange {f : V →ₗ[K] U} (hf : IsBaseChange L f)
    {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) (hfix : ∀ σ v, ρ σ (f v) = f v) (x : U) :
    (∀ σ, ρ σ x = x) ↔ ∃ v, f v = x := by
  constructor
  · intro hx
    let b := Basis.ofVectorSpace K V
    let B := upBasis hf b
    have hB : ∀ σ : L ≃ₐ[K] L, ∀ y, ρ σ y = ∑ i ∈ (B.repr y).support, σ (B.repr y i) • B i := by
      intro σ y
      conv_lhs => rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h, show B i = f (b i) from upBasis_apply hf b i, hfix]
    have hK : ∀ i, ∃ k : K, algebraMap K L k = B.repr x i := fun i =>
      IsGalois.mem_range_algebraMap_iff_fixed (F := K) _ |>.2 fun σ => by
        have h1 := congrArg (fun z => B.repr z i) ((hB σ x).symm.trans (hx σ))
        have h2 : B.repr (∑ j ∈ (B.repr x).support, σ (B.repr x j) • B j) =
            (B.repr x).mapRange σ (map_zero σ) := by
          rw [map_sum]
          ext j
          simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.mapRange_apply]
          rw [← FunLike.evalAddMonoidHom_apply, map_sum]
          simp only [FunLike.evalAddMonoidHom_apply]
          by_cases hj : j ∈ (B.repr x).support
          · rw [Finset.sum_eq_single j (fun i _ hi => Finsupp.single_eq_of_ne hi.symm)
              (fun h => absurd hj h), Finsupp.single_eq_same]
          · rw [Finsupp.notMem_support_iff.1 hj, map_zero]
            exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (by
              rintro rfl; exact hj hi)
        change B.repr (∑ j ∈ (B.repr x).support, σ (B.repr x j) • B j) i = _ at h1
        rwa [h2] at h1
    choose k hk using hK
    refine ⟨∑ i ∈ (B.repr x).support, k i • b i, ?_⟩
    conv_rhs => rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hk, map_smul, algebraMap_smul]
    exact congrArg _ (upBasis_apply hf b i).symm
  · rintro ⟨v, rfl⟩ σ
    exact hfix σ v

end Extension

/-! ### Semilinear maps -/

section Semilinear
variable {L U : Type*} [Field L] [AddCommGroup U] [Module L U]

theorem update_comp {ι X Y : Type*} [DecidableEq ι] (s : X → Y) (v : ι → X) (i : ι) (z : X) :
    (fun j => s (Function.update v i z j)) = Function.update (fun j => s (v j)) i (s z) :=
  funext fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

/-- The map `(v₁, …, v_n) ↦ s(v₁) ⊗ ⋯ ⊗ s(v_n)` for a semilinear map `s`. -/
noncomputable def powMulti (σ : L →+* L) (s : AddMonoid.End U)
    (hs : ∀ (a : L) v, s (a • v) = σ a • s v) (n : ℕ) :
    MultilinearMap σ (fun _ : Fin n => U) (TP L n U) where
  toFun v := tprod L fun i => s (v i)
  map_update_add' v i x y := by
    rw [update_comp, update_comp, update_comp, map_add, MultilinearMap.map_update_add]
  map_update_smul' v i c x := by
    rw [update_comp, update_comp, hs, MultilinearMap.map_update_smul]; rfl

/-- The map `v₁ ⊗ ⋯ ⊗ v_n ↦ s(v₁) ⊗ ⋯ ⊗ s(v_n)` for a semilinear map `s`. -/
noncomputable def pow (σ : L →+* L) (s : AddMonoid.End U)
    (hs : ∀ (a : L) v, s (a • v) = σ a • s v) (n : ℕ) : AddMonoid.End (TP L n U) :=
  (PiTensorProduct.lift (powMulti σ s hs n)).toAddMonoidHom

theorem pow_tprod (σ : L →+* L) (s : AddMonoid.End U) (hs : ∀ (a : L) v, s (a • v) = σ a • s v) (n : ℕ)
    (v : Fin n → U) : pow σ s hs n (tprod L v) = tprod L fun i => s (v i) :=
  PiTensorProduct.lift.tprod (φ := powMulti σ s hs n) v

theorem pow_smul (σ : L →+* L) (s : AddMonoid.End U) (hs : ∀ (a : L) v, s (a • v) = σ a • s v) (n : ℕ)
    (a : L) (x : TP L n U) : pow σ s hs n (a • x) = σ a • pow σ s hs n x :=
  LinearMap.map_smulₛₗ (PiTensorProduct.lift (powMulti σ s hs n)) a x

end Semilinear

section Inverse
variable {G M : Type*} [Group G] [AddCommGroup M] (ρ : G →* AddMonoid.End M)

theorem act_mul (σ τ : G) (x : M) : ρ (σ * τ) x = ρ σ (ρ τ x) := by rw [map_mul]; rfl
theorem act_inv (σ : G) (x : M) : ρ σ⁻¹ (ρ σ x) = x := by
  rw [← act_mul, inv_mul_cancel, map_one]; rfl
theorem act_inv' (σ : G) (x : M) : ρ σ (ρ σ⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, map_one]; rfl

end Inverse

section Action
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {U : Type*} [AddCommGroup U] [Module L U]

theorem _root_.Arche.Lessons.MissingAlgebra.Descent.VectorSpaces.Semi.at
    {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) (σ : L ≃ₐ[K] L) (a : L) (v : U) :
    ρ σ (a • v) = (σ : L →+* L) a • ρ σ v := h σ a v

/-- The action on the tensor powers. -/
noncomputable def powAct {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) (n : ℕ) :
    (L ≃ₐ[K] L) →* AddMonoid.End (TP L n U) where
  toFun σ := pow (σ : L →+* L) (ρ σ) (h.at σ) n
  map_one' := by
    have : ∀ x, pow ((1 : L ≃ₐ[K] L) : L →+* L) (ρ 1) (h.at 1) n x = x := fun x => by
      induction x using tp_induction with
      | h r v => rw [pow_smul, pow_tprod, map_one]; rfl
      | ha x y hx hy => rw [map_add, hx, hy]
    exact AddMonoidHom.ext this
  map_mul' σ τ := by
    have : ∀ x, pow ((σ * τ : L ≃ₐ[K] L) : L →+* L) (ρ (σ * τ)) (h.at (σ * τ)) n x =
        pow (σ : L →+* L) (ρ σ) (h.at σ) n (pow (τ : L →+* L) (ρ τ) (h.at τ) n x) := fun x => by
      induction x using tp_induction with
      | h r v =>
        rw [pow_smul, pow_tprod, pow_smul, pow_tprod, pow_smul, pow_tprod, map_mul]; rfl
      | ha x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    exact AddMonoidHom.ext this

theorem powAct_tprod {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) (n : ℕ) (σ : L ≃ₐ[K] L)
    (v : Fin n → U) : powAct h n σ (tprod L v) = tprod L fun i => ρ σ (v i) :=
  pow_tprod (σ : L →+* L) (ρ σ) (h.at σ) n v

theorem semi_powAct {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) (n : ℕ) : Semi (powAct h n) :=
  fun σ a x => pow_smul (σ : L →+* L) (ρ σ) (h.at σ) n a x

/-- The action fixes the tensor powers of fixed vectors. -/
theorem powAct_emb [Module K U] [IsScalarTower K L U] {V : Type*} [AddCommGroup V] [Module K V]
    {f : V →ₗ[K] U} {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ)
    (hfix : ∀ σ v, ρ σ (f v) = f v) (n : ℕ) (σ : L ≃ₐ[K] L) (x : TP K n V) :
    powAct h n σ (emb (L := L) f n x) = emb (L := L) f n x := by
  induction x using tp_induction with
  | h r v =>
    rw [map_smul, (semi_powAct h n).base, emb_tprod, powAct_tprod]
    simp only [hfix]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]

/-- A map of tensor powers that commutes with the action maps fixed elements to fixed elements, and so
it comes from a map of the tensor powers of the space `V` of the fixed vectors. -/
theorem descend_map [Module K U] [IsScalarTower K L U] [FiniteDimensional K L] [IsGalois K L]
    {V : Type*} [AddCommGroup V] [Module K V] {f : V →ₗ[K] U} (hf : IsBaseChange L f)
    {ρ : (L ≃ₐ[K] L) →* AddMonoid.End U} (h : Semi ρ) (hfix : ∀ σ v, ρ σ (f v) = f v) {m n : ℕ}
    (T : TP L m U →ₗ[L] TP L n U) (hT : ∀ σ x, powAct h n σ (T x) = T (powAct h m σ x)) :
    ∃ r : TP K m V →ₗ[K] TP K n V, ∀ x, emb (L := L) f n (r x) = T (emb (L := L) f m x) := by
  have hW : ∀ x, ∃ y, emb (L := L) f n y = T (emb (L := L) f m x) := fun x =>
    (fixed_of_baseChange (baseChange_emb hf n) (semi_powAct h n) (powAct_emb h hfix n) _).1
      fun σ => by rw [hT, powAct_emb h hfix]
  choose r hr using hW
  exact ⟨{ toFun := r
           map_add' := fun x y => emb_injective hf n (by rw [hr]; simp only [map_add, hr])
           map_smul' := fun c x => emb_injective hf n (by
             rw [hr, RingHom.id_apply]
             simp only [map_smul, hr]
             exact LinearMap.map_smul_of_tower T c _) }, hr⟩

end Action
end Arche.Lessons.MissingAlgebra.Descent.TensorPowers
