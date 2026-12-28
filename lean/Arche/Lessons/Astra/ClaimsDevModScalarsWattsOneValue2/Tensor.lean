import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Tensor
open TensorProduct
noncomputable section

abbrev C := ℤ ⧸ Ideal.span {(3 : ℤ)}

def triples (M : Type*) [AddCommGroup M] : Submodule ℤ M :=
  LinearMap.range ((3 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def modMap (f : M →+ N) : (M ⧸ triples M) →ₗ[ℤ] (N ⧸ triples N) :=
  (triples M).mapQ (triples N) f.toIntLinearMap (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_zsmul f (3:ℤ) x).symm⟩)

lemma ideal (M : Type*) [AddCommGroup M] :
    (Ideal.span {(3 : ℤ)} • ⊤ : Submodule ℤ M) = triples M := by
  ext x
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,trivial,rfl⟩

def modIso (M : Type*) [AddCommGroup M] : C ⊗[ℤ] M ≃ₗ[ℤ] (M ⧸ triples M) :=
  (TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {(3:ℤ)})).trans
    (Submodule.quotEquivOfEq _ _ (ideal M))

lemma modNatural (f : M →+ N) (t : C ⊗[ℤ] M) :
    modMap f (modIso M t) = modIso N (f.toIntLinearMap.lTensor C t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    obtain ⟨n,rfl⟩ := Ideal.Quotient.mk_surjective c
    change Submodule.Quotient.mk (f (n • x)) =
      (Submodule.Quotient.mk (n • f x) : N ⧸ triples N)
    rw [map_zsmul]

def pairIso (M : Type*) [AddCommGroup M] :
    (ℤ × ℤ) ⊗[ℤ] M ≃ₗ[ℤ] M × M :=
  (TensorProduct.prodLeft ℤ ℤ ℤ ℤ M).trans ((TensorProduct.lid ℤ M).prodCongr (TensorProduct.lid ℤ M))

lemma pairNatural (f : M →+ N) (t : (ℤ × ℤ) ⊗[ℤ] M) :
    f.prodMap f (pairIso M t) = pairIso N (f.toIntLinearMap.lTensor (ℤ × ℤ) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    change (f (c.1 • x), f (c.2 • x)) = (c.1 • f x, c.2 • f x)
    rw [map_zsmul,map_zsmul]

lemma noHom (P : Type*) [AddCommGroup P]
    (e : P ⊗[ℤ] ℤ ≃+ (ZMod 3 →+ ℤ)) (d : P ⊗[ℤ] ZMod 3 ≃+ (ZMod 3 →+ ZMod 3)) :
    False := by
  have he (p : P) : p = 0 := by
    apply ((TensorProduct.rid ℤ P).symm.toAddEquiv.trans e).injective
    rw [map_zero]
    ext x
    let f := ((TensorProduct.rid ℤ P).symm.toAddEquiv.trans e) p
    have hz : (3:ℤ) • x = 0 := by revert x; decide
    have h := congrArg f hz
    rw [map_zsmul, map_zero, zsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  have hz (t : P ⊗[ℤ] ZMod 3) : t = 0 := by
    induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [hx,hy,zero_add]
    | tmul p x => rw [he p, zero_tmul]
  obtain ⟨t,ht⟩ := d.surjective (AddMonoidHom.id _)
  rw [hz t, map_zero] at ht
  exact zero_ne_one (congrArg (fun f : ZMod 3 →+ ZMod 3 => f 1) ht)

lemma noTriples (P : Type*) [AddCommGroup P]
    (e : P ⊗[ℤ] ℤ ≃+ triples ℤ) (d : P ⊗[ℤ] ZMod 3 ≃+ triples (ZMod 3)) :
    False := by
  let l := (3:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have hi : Function.Injective l := by
    intro x y h
    change (3:ℤ)*x = 3*y at h
    omega
  let u : ℤ ≃ₗ[ℤ] triples ℤ := LinearEquiv.ofInjective l hi
  let a := (TensorProduct.rid ℤ P).symm.trans (e.toIntLinearEquiv.trans u.symm)
  let b := (TensorProduct.congr a (LinearEquiv.refl ℤ (ZMod 3))).trans (TensorProduct.lid ℤ _)
  have hz (x : triples (ZMod 3)) : x = 0 := by
    obtain ⟨x,y,rfl⟩ := x
    apply Subtype.ext
    change (3:ℤ) • y = 0
    revert y
    decide
  obtain ⟨t,ht⟩ := b.surjective 1
  have he : t = 0 := d.injective ((hz _).trans (map_zero d).symm)
  rw [he,map_zero] at ht
  exact zero_ne_one ht

/-- The witnesses are explicit isomorphisms, natural for all additive
homomorphisms. For both failures even objectwise equivalences at the two
test groups would contradict each other. -/
theorem certificate :
    (∀ (M N : Type*) [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (t : C ⊗[ℤ] M),
      modMap f (modIso M t) = modIso N (f.toIntLinearMap.lTensor C t)) ∧
    (∀ (P : Type*) [AddCommGroup P], ¬ (Nonempty (P ⊗[ℤ] ℤ ≃+ (ZMod 3 →+ ℤ)) ∧
      Nonempty (P ⊗[ℤ] ZMod 3 ≃+ (ZMod 3 →+ ZMod 3)))) ∧
    (∀ (M N : Type*) [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (t : (ℤ × ℤ) ⊗[ℤ] M),
      f.prodMap f (pairIso M t) = pairIso N (f.toIntLinearMap.lTensor (ℤ × ℤ) t)) ∧
    (∀ (P : Type*) [AddCommGroup P], ¬ (Nonempty (P ⊗[ℤ] ℤ ≃+ triples ℤ) ∧
      Nonempty (P ⊗[ℤ] ZMod 3 ≃+ triples (ZMod 3)))) := by
  refine ⟨fun _ _ _ _ => modNatural, ?_, fun _ _ _ _ => pairNatural, ?_⟩
  · rintro P _ ⟨⟨e⟩,⟨d⟩⟩
    exact noHom P e d
  · rintro P _ ⟨⟨e⟩,⟨d⟩⟩
    exact noTriples P e d

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Tensor
