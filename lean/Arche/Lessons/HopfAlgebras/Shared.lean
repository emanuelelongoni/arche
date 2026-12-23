import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.Tactic

/-!
# The convolution of linear maps from a coalgebra to an algebra

Auxiliary definitions for the certificates on Hopf algebras. The ring structure that Mathlib puts on
`WithConv (C →ₗ[k] A)` is not used.
-/

namespace Arche.Lessons.HopfAlgebras.Shared

open TensorProduct Coalgebra

variable {k C A B : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The convolution `c ↦ ∑ f(c₁) g(c₂)`, linear in `f` and in `g`. -/
noncomputable def conv : (C →ₗ[k] A) →ₗ[k] (C →ₗ[k] A) →ₗ[k] (C →ₗ[k] A) :=
  LinearMap.mk₂ k (fun f g => LinearMap.mul' k A ∘ₗ TensorProduct.map f g ∘ₗ comul)
    (fun f f' g => by ext c; simp [TensorProduct.map_add_left])
    (fun r f g => by ext c; simp [TensorProduct.map_smul_left])
    (fun f g g' => by ext c; simp [TensorProduct.map_add_right])
    (fun r f g => by ext c; simp [TensorProduct.map_smul_right])

/-- The unit `c ↦ ε(c) 1` of the convolution. -/
noncomputable def unit (k C A : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring A] [Algebra k A] : C →ₗ[k] A := Algebra.linearMap k A ∘ₗ counit

@[simp] lemma unit_apply (c : C) : unit k C A c = algebraMap k A (counit (R := k) c) := rfl

lemma conv_apply (f g : C →ₗ[k] A) (c : C) :
    conv f g c = LinearMap.mul' k A (TensorProduct.map f g (comul c)) := rfl

/-- The notation with sums, for every way to write `Δ(c)`. -/
lemma conv_repr {ι : Type*} (f g : C →ₗ[k] A) {c : C} (r : Coalgebra.Repr k c ι) :
    conv f g c = ∑ i ∈ r.index, f (r.left i) * g (r.right i) := by
  simp [conv_apply, ← r.eq]

/-- `a ⊗ (b ⊗ c) ↦ f(a) g(b) h(c)`. -/
noncomputable def triple (f g h : C →ₗ[k] A) : C ⊗[k] (C ⊗[k] C) →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map f (LinearMap.mul' k A ∘ₗ TensorProduct.map g h)

/-- Both products have the value `∑ f(c₁) g(c₂) h(c₃)`. -/
lemma conv_assoc (f g h : C →ₗ[k] A) : conv (conv f g) h = conv f (conv g h) := by
  ext c
  have left : conv (conv f g) h c
      = triple f g h (TensorProduct.assoc k C C C (comul.rTensor C (comul c))) := by
    rw [conv_apply]
    generalize (comul c : C ⊗[k] C) = t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.rTensor_tmul, conv_apply]
      generalize (comul a : C ⊗[k] C) = u
      induction u with
      | add s t hs ht => simp only [map_add, add_mul, TensorProduct.add_tmul, hs, ht]
      | tmul x y => simp [triple, mul_assoc]
  have right : conv f (conv g h) c = triple f g h (comul.lTensor C (comul c)) := by
    rw [conv_apply]
    generalize (comul c : C ⊗[k] C) = t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [triple, conv_apply]
  rw [left, right, coassoc_apply]

lemma unit_conv (f : C →ₗ[k] A) : conv (unit k C A) f = f := by
  ext c
  have h := sum_counit_smul (ℛ k c)
  calc conv (unit k C A) f c
      = ∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).left i) • f ((ℛ k c).right i) := by
        simp [conv_repr _ _ (ℛ k c), Algebra.smul_def]
    _ = f (∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).left i) • (ℛ k c).right i) := by simp
    _ = f c := by rw [h]

/-- `∑ c₁ ε(c₂) = c`. -/
lemma sum_smul_counit {ι : Type*} {c : C} (r : Coalgebra.Repr k c ι) :
    ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = c := by
  have h := congrArg (TensorProduct.rid k C) (sum_tmul_counit_eq (R := k) r)
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h

lemma conv_unit (f : C →ₗ[k] A) : conv f (unit k C A) = f := by
  ext c
  calc conv f (unit k C A) c
      = ∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).right i) • f ((ℛ k c).left i) := by
        simp [conv_repr _ _ (ℛ k c), Algebra.smul_def, Algebra.commutes]
    _ = f (∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).right i) • (ℛ k c).left i) := by simp
    _ = f c := by rw [sum_smul_counit]

/-- A left inverse and a right inverse of the same map are equal. -/
lemma inverse_unique {f m g : C →ₗ[k] A} (hf : conv f m = unit k C A)
    (hg : conv m g = unit k C A) : f = g := by
  calc f = conv f (conv m g) := by rw [hg, conv_unit]
    _ = conv (conv f m) g := (conv_assoc _ _ _).symm
    _ = g := by rw [hf, unit_conv]

/-- A homomorphism of algebras respects the convolution. -/
lemma algHom_conv (φ : A →ₐ[k] B) (f g : C →ₗ[k] A) :
    φ.toLinearMap ∘ₗ conv f g = conv (φ.toLinearMap ∘ₗ f) (φ.toLinearMap ∘ₗ g) := by
  ext c
  simp [conv_repr _ _ (ℛ k c)]

lemma algHom_unit (φ : A →ₐ[k] B) : φ.toLinearMap ∘ₗ unit k C A = unit k C B := by
  ext c; simp

section Hopf
variable {H : Type*} [Ring H] [HopfAlgebra k H]
open HopfAlgebra

/-- The two conditions for the antipode, for the convolution. -/
lemma antipode_conv_id : conv (antipode k) LinearMap.id = unit k H H := by
  simpa [LinearMap.rTensor] using! mul_antipode_rTensor_comul (R := k) (A := H)

lemma id_conv_antipode : conv LinearMap.id (antipode k) = unit k H H := by
  simpa [LinearMap.lTensor] using! mul_antipode_lTensor_comul (R := k) (A := H)
end Hopf

end Arche.Lessons.HopfAlgebras.Shared
