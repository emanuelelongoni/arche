import Arche.Lessons.First.L2Tensors.Exists

/-! Linear maps on `U ⊗ V` are the linear maps on `U` whose values are linear maps on `V`. -/

namespace Arche.Lessons.First.L2Tensors.Curry
open Module Arche.Lessons.Linear.Tensor

noncomputable section
variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Step 1. `σ (u ⊗ v)` is linear in `v` and in `u`, as `u ⊗ v` is, and it is linear in `σ`,
as maps are added and multiplied by scalars value by value. -/
def Ψ : (Tensor K U V →ₗ[K] W) →ₗ[K] U →ₗ[K] V →ₗ[K] W where
  toFun σ :=
    { toFun := fun u =>
        { toFun := fun v => σ (tmul K u v)
          map_add' := fun v v' => by
            have h := (tmul_bilinear K U V).2 1 1 u v v'
            simp only [one_smul] at h
            rw [h, map_add]
          map_smul' := fun a v => by
            have h := (tmul_bilinear K U V).2 a 0 u v 0
            simp only [zero_smul, add_zero] at h
            rw [h, map_smul, RingHom.id_apply] }
      map_add' := fun u u' => LinearMap.ext fun v => by
        have h := (tmul_bilinear K U V).1 1 1 u u' v
        simp only [one_smul] at h
        exact (congrArg σ h).trans (map_add σ _ _)
      map_smul' := fun a u => LinearMap.ext fun v => by
        have h := (tmul_bilinear K U V).1 a 0 u 0 v
        simp only [zero_smul, add_zero] at h
        exact (congrArg σ h).trans (map_smul σ _ _) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Ψ_apply (σ : Tensor K U V →ₗ[K] W) (u : U) (v : V) : Ψ σ u v = σ (tmul K u v) := rfl

/-- A linear map into linear maps gives a bilinear map. -/
lemma bilinear_of (θ : U →ₗ[K] V →ₗ[K] W) : IsBilinear K fun u v => θ u v :=
  ⟨fun a b u u' v => by simp, fun a b u v v' => by simp⟩

/-- Step 2. Every value is reached. -/
lemma surjective : Function.Surjective (Ψ : (Tensor K U V →ₗ[K] W) →ₗ[K] U →ₗ[K] V →ₗ[K] W) := by
  intro θ
  obtain ⟨σ, hσ, _⟩ := (Exists.linearization K U V).1 W _ (bilinear_of θ)
  exact ⟨σ, LinearMap.ext fun u => LinearMap.ext fun v => hσ u v⟩

/-- Step 3. Only zero goes to zero. -/
lemma injective : Function.Injective (Ψ : (Tensor K U V →ₗ[K] W) →ₗ[K] U →ₗ[K] V →ₗ[K] W) := by
  refine (injective_iff_map_eq_zero Ψ).mpr fun σ h => ?_
  have values (u : U) (v : V) : σ (tmul K u v) = 0 := by rw [← Ψ_apply, h]; rfl
  exact ((Exists.linearization K U V).1 W (fun _ _ => 0) ⟨by simp, by simp⟩).unique values
    fun _ _ => rfl

variable (K U V) in
/-- The bilinear maps `U × V → K`, as a space of functions. -/
def bilinearForms : Submodule K (U → V → K) where
  carrier := {f | IsBilinear K f}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {f g} hf hg :=
    ⟨fun a b u u' v => by simp only [Pi.add_apply, hf.1, hg.1, smul_eq_mul]; ring,
      fun a b u v v' => by simp only [Pi.add_apply, hf.2, hg.2, smul_eq_mul]; ring⟩
  smul_mem' c f hf :=
    ⟨fun a b u u' v => by simp only [Pi.smul_apply, hf.1, smul_eq_mul]; ring,
      fun a b u v v' => by simp only [Pi.smul_apply, hf.2, smul_eq_mul]; ring⟩

/-- A linear map from `U` to the dual of `V`, read as a bilinear map. -/
def toForm : (U →ₗ[K] Dual K V) →ₗ[K] bilinearForms K U V where
  toFun θ := ⟨fun u v => θ u v, bilinear_of θ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toForm_bijective : Function.Bijective (toForm : (U →ₗ[K] Dual K V) →ₗ[K] _) := by
  constructor
  · intro θ θ' h
    exact LinearMap.ext fun u => LinearMap.ext fun v =>
      congrFun (congrFun (congrArg Subtype.val h) u) v
  · rintro ⟨f, hf⟩
    obtain ⟨σ, hσ, _⟩ := (Exists.linearization K U V).1 K f hf
    exact ⟨Ψ σ, Subtype.ext (funext fun u => funext fun v => hσ u v)⟩

/-- **lin.bilinear.curry.proof.** `Ψ σ u v = σ (u ⊗ v)` defines an isomorphism of vector spaces.
For `W = K` the linear maps `U ⊗ V → K`, the bilinear maps `U × V → K` and the linear maps from `U`
to the dual of `V` are the same: there are isomorphisms `A` and `B` between the three spaces that
keep the values, and `B` after `A` is `Ψ`. -/
theorem curry (K U V W : Type*) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] :
    (∃ Ψ : (Tensor K U V →ₗ[K] W) ≃ₗ[K] (U →ₗ[K] V →ₗ[K] W),
      ∀ σ u v, Ψ σ u v = σ (tmul K u v)) ∧
    ∃ (A : (Tensor K U V →ₗ[K] K) ≃ₗ[K] bilinearForms K U V)
      (B : bilinearForms K U V ≃ₗ[K] (U →ₗ[K] Dual K V)),
      (∀ σ u v, (A σ).1 u v = σ (tmul K u v)) ∧ (∀ f u v, B f u v = f.1 u v) ∧
      ∀ σ u v, B (A σ) u v = σ (tmul K u v) := by
  refine ⟨⟨LinearEquiv.ofBijective Ψ ⟨injective, surjective⟩, fun _ _ _ => rfl⟩, ?_⟩
  let P : (Tensor K U V →ₗ[K] K) ≃ₗ[K] (U →ₗ[K] Dual K V) :=
    LinearEquiv.ofBijective Ψ ⟨injective, surjective⟩
  let C : (U →ₗ[K] Dual K V) ≃ₗ[K] bilinearForms K U V :=
    LinearEquiv.ofBijective toForm toForm_bijective
  have back (f : bilinearForms K U V) (u : U) (v : V) : C.symm f u v = f.1 u v :=
    congrFun (congrFun (congrArg Subtype.val (C.apply_symm_apply f)) u) v
  exact ⟨P.trans C, C.symm, fun _ _ _ => rfl, back, fun σ u v => back _ u v⟩

end
end Arche.Lessons.First.L2Tensors.Curry
