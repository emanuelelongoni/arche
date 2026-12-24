import Arche.Lessons.HopfAlgebras.Shared

/-! # The convolution algebra and the uniqueness of the antipode -/

namespace Arche.Lessons.HopfAlgebras.Convolution

open TensorProduct Coalgebra Shared

variable {k : Type*} [Field k]

/-- Step 3. `f ∘ S_H` is a left inverse of `f`. -/
lemma comp_antipode_conv {H K : Type*} [Ring H] [Ring K] [HopfAlgebra k H] [HopfAlgebra k K]
    (f : H →ₐc[k] K) :
    conv ((f : H →ₗ[k] K) ∘ₗ HopfAlgebra.antipode k) (f : H →ₗ[k] K) = unit k H K := by
  ext h
  have hS := LinearMap.congr_fun (antipode_conv_id (k := k) (H := H)) h
  rw [conv_repr _ _ (ℛ k h)] at hS
  rw [conv_repr _ _ (ℛ k h)]
  simpa [AlgHomClass.commutes] using congrArg f hS

/-- Step 3. `S_K ∘ f` is a right inverse of `f`, since `∑ f(h₁) ⊗ f(h₂) = Δ(f(h))`. -/
lemma conv_antipode_comp {H K : Type*} [Ring H] [Ring K] [HopfAlgebra k H] [HopfAlgebra k K]
    (f : H →ₐc[k] K) :
    conv (f : H →ₗ[k] K) (HopfAlgebra.antipode k ∘ₗ (f : H →ₗ[k] K)) = unit k H K := by
  ext h
  have hS := LinearMap.congr_fun (id_conv_antipode (k := k) (H := K)) (f h)
  have hf : TensorProduct.map (f : H →ₗ[k] K) (f : H →ₗ[k] K) (comul h) = comul (f h) :=
    CoalgHomClass.map_comp_comul_apply f h
  have hε : counit (R := k) (f h) = counit h := CoalgHomClass.counit_comp_apply f h
  rw [conv_apply, ← hf, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp, unit_apply, hε] at hS
  simpa [conv_apply] using hS

/-- **ring.hopf.bialgebra.proof.** (a) The convolution is bilinear (it is given as a bilinear map),
associative, and has the unit `c ↦ ε(c) 1`. (b) A bialgebra has at most one antipode.
(c) Homomorphisms of bialgebras between Hopf algebras respect the antipodes. -/
theorem bialgebra :
    (∀ (C A : Type*) [AddCommGroup C] [Module k C] [Coalgebra k C] [Ring A] [Algebra k A],
      ∃ m : (C →ₗ[k] A) →ₗ[k] (C →ₗ[k] A) →ₗ[k] (C →ₗ[k] A),
        (∀ (f g : C →ₗ[k] A) (c : C) (ι : Type) (r : Coalgebra.Repr k c ι),
          m f g c = ∑ i ∈ r.index, f (r.left i) * g (r.right i)) ∧
        (∀ (f g : C →ₗ[k] A) (c : C),
          m f g c = ∑ i ∈ (ℛ k c).index, f ((ℛ k c).left i) * g ((ℛ k c).right i)) ∧
        (∀ f g h, m (m f g) h = m f (m g h)) ∧
        ∃ e : C →ₗ[k] A, (∀ c, e c = counit (R := k) c • (1 : A)) ∧
          ∀ f, m e f = f ∧ m f e = f) ∧
    (∀ (H : Type*) [Ring H] [Bialgebra k H] (S T : H →ₗ[k] H),
      (∀ h, ∑ i ∈ (ℛ k h).index, S ((ℛ k h).left i) * (ℛ k h).right i
          = counit (R := k) h • (1 : H)) →
      (∀ h, ∑ i ∈ (ℛ k h).index, (ℛ k h).left i * S ((ℛ k h).right i)
          = counit (R := k) h • (1 : H)) →
      (∀ h, ∑ i ∈ (ℛ k h).index, T ((ℛ k h).left i) * (ℛ k h).right i
          = counit (R := k) h • (1 : H)) →
      (∀ h, ∑ i ∈ (ℛ k h).index, (ℛ k h).left i * T ((ℛ k h).right i)
          = counit (R := k) h • (1 : H)) → S = T) ∧
    (∀ (H K : Type*) [Ring H] [Ring K] [HopfAlgebra k H] [HopfAlgebra k K] (f : H →ₐc[k] K)
      (h : H), f (HopfAlgebra.antipode k h) = HopfAlgebra.antipode k (f h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C A _ _ _ _ _
    exact ⟨conv, fun f g c ι r => conv_repr f g r, fun f g c => conv_repr f g _, conv_assoc,
      unit k C A, fun c => by simp [Algebra.smul_def], fun f => ⟨unit_conv f, conv_unit f⟩⟩
  · intro H _ _ S T hS _ _ hT
    -- `S = S * (id * T) = (S * id) * T = T`
    refine inverse_unique (m := LinearMap.id) ?_ ?_
    · ext h; simp [conv_repr _ _ (ℛ k h), hS, Algebra.smul_def]
    · ext h; simp [conv_repr _ _ (ℛ k h), hT, Algebra.smul_def]
  · intro H K _ _ _ _ f h
    exact LinearMap.congr_fun
      (inverse_unique (comp_antipode_conv f) (conv_antipode_comp f)) h

end Arche.Lessons.HopfAlgebras.Convolution
