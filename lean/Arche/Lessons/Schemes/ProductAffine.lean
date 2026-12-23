import Arche.Lessons.Schemes.Functor
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Products of affine schemes

Certificate for `geo.schemes.product-affine.proof`. The ring map from a tensor product is built
from the linear map that belongs to a bilinear map; morphisms to a spectrum are replaced by ring
maps with the certificate of `geo.schemes.functor`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Arche.Lessons.Schemes.Defs
  Arche.Lessons.Schemes.Functor

namespace Arche.Lessons.Schemes.ProductAffine

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- The ring map `b ↦ b ⊗ 1`. -/
abbrev inl : B →+* B ⊗[A] C := Algebra.TensorProduct.includeLeftRingHom

/-- The ring map `c ↦ 1 ⊗ c`. -/
abbrev inr : C →+* B ⊗[A] C := (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom

variable {A B C}

/-- Step 1. Two ring maps that agree on `A` come from exactly one ring map on `B ⊗ C`. -/
theorem existsUnique_ringHom {R : Type u} [CommRing R] (β : B →+* R) (γ : C →+* R)
    (h : ∀ a : A, β (algebraMap A B a) = γ (algebraMap A C a)) :
    ∃! δ : B ⊗[A] C →+* R, (∀ b, δ (b ⊗ₜ 1) = β b) ∧ ∀ c, δ (1 ⊗ₜ c) = γ c := by
  let _ : Algebra A R := (β.comp (algebraMap A B)).toAlgebra
  have hR : ∀ a : A, algebraMap A R a = β (algebraMap A B a) := fun _ => rfl
  -- the bilinear map `(b, c) ↦ β b * γ c`
  let m : B →ₗ[A] C →ₗ[A] R := LinearMap.mk₂ A (fun b c => β b * γ c)
    (fun b b' c => by rw [map_add, add_mul])
    (fun a b c => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, hR, mul_assoc])
    (fun b c c' => by rw [map_add, mul_add])
    (fun a b c => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, hR, h, mul_left_comm])
  let l : B ⊗[A] C →ₗ[A] R := TensorProduct.lift m
  have hl : ∀ b c, l (b ⊗ₜ c) = β b * γ c := fun b c => TensorProduct.lift.tmul b c
  have hmul : ∀ x y, l (x * y) = l x * l y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
    | tmul b c =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
      | tmul b' c' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hl, hl, hl, map_mul, map_mul]; ring
  have hone : l 1 = 1 := by rw [Algebra.TensorProduct.one_def, hl, map_one, map_one, one_mul]
  refine ⟨RingHom.mk ⟨⟨l, hone⟩, hmul⟩ (map_zero l) (map_add l), ⟨fun b => ?_, fun c => ?_⟩, fun δ hδ => RingHom.ext fun x => ?_⟩
  · exact (hl b 1).trans (by rw [map_one, mul_one])
  · exact (hl 1 c).trans (by rw [map_one, one_mul])
  · change δ x = l x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b c =>
      have : b ⊗ₜ[A] c = (b ⊗ₜ 1) * (1 ⊗ₜ c) := by simp
      rw [this, map_mul, hδ.1, hδ.2, ← this, hl]

/-- Step 2, as a pullback square of schemes. -/
theorem isPullback : IsPullback (Spec.map (CommRingCat.ofHom (inl A B C)))
    (Spec.map (CommRingCat.ofHom (inr A B C))) (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  refine isPullback_iff.2 ⟨?_, fun T a b hab => ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact (Algebra.TensorProduct.algebraMap_apply x).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' x)
  · have h : ∀ x : A, (sharp a).hom (algebraMap A B x) = (sharp b).hom (algebraMap A C x) := by
      have := congrArg sharp hab
      rw [sharp_comp_specMap, sharp_comp_specMap] at this
      exact fun x => congrArg (fun t => t x) this
    obtain ⟨δ, ⟨h1, h2⟩, hu⟩ := existsUnique_ringHom (sharp a).hom (sharp b).hom h
    refine ⟨ofRingHom (CommRingCat.ofHom δ), ⟨sharp_injective ?_, sharp_injective ?_⟩, ?_⟩
    · rw [sharp_comp_specMap, sharp_ofRingHom]; ext x; exact h1 x
    · rw [sharp_comp_specMap, sharp_ofRingHom]; ext x; exact h2 x
    · rintro c ⟨rfl, rfl⟩
      refine sharp_injective ?_
      rw [sharp_ofRingHom, ← hu (sharp c).hom ⟨fun x => ?_, fun x => ?_⟩]
      · rfl
      · rw [sharp_comp_specMap]; rfl
      · rw [sharp_comp_specMap]; rfl

/-- Certifies `geo.schemes.product-affine.proof`: `Spec (B ⊗ C)` is a fibre product of `Spec B`
and `Spec C` over `Spec A` in the category of all schemes. A fibre product is unique up to a
unique isomorphism. -/
theorem main :
    (Spec.map (CommRingCat.ofHom (inl A B C)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (inr A B C)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) ∧
    ∀ (T : Scheme.{u}) (a : T ⟶ Spec (.of B)) (b : T ⟶ Spec (.of C)),
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
        b ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) →
      ∃! c : T ⟶ Spec (.of (B ⊗[A] C)), c ≫ Spec.map (CommRingCat.ofHom (inl A B C)) = a ∧
        c ≫ Spec.map (CommRingCat.ofHom (inr A B C)) = b) ∧
    ∀ {X Y S P P' : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S} {fst : P ⟶ X} {snd : P ⟶ Y}
      {fst' : P' ⟶ X} {snd' : P' ⟶ Y}, IsPullback fst snd p q → IsPullback fst' snd' p q →
      ∃! e : P ≅ P', e.hom ≫ fst' = fst ∧ e.hom ≫ snd' = snd := by
  refine ⟨isPullback_iff.1 isPullback, fun h h' => ⟨h.isoIsPullback _ _ h', by simp, ?_⟩⟩
  rintro e ⟨h1, h2⟩
  ext1
  exact h'.hom_ext (by simp [h1]) (by simp [h2])

end Arche.Lessons.Schemes.ProductAffine
