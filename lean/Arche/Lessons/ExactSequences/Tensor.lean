import Mathlib

namespace Arche.Lessons.ExactSequences.Tensor

open Function
open TensorProduct
variable {R : Type*} [CommRing R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {M : Type*} [AddCommGroup M] [Module R M]

private theorem descend (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (e : Exact f g) (p : Surjective g) :
    Injective (fun u : C →ₗ[R] M => u.comp g) ∧
    Exact (fun u : C →ₗ[R] M => u.comp g) (fun v => v.comp f) := by
  constructor
  · intro u v huv
    apply LinearMap.ext
    intro c
    obtain ⟨b,rfl⟩ := p c
    exact DFunLike.congr_fun huv b
  · intro v
    constructor
    · intro hv
      have k : g.ker ≤ v.ker := by
        intro b hb
        obtain ⟨a,rfl⟩ := (e b).mp hb
        exact DFunLike.congr_fun hv a
      refine ⟨LinearMap.liftOfSurjective p ⟨v,k⟩, ?_⟩
      apply LinearMap.ext
      intro b
      exact LinearMap.equivOfSurjective_apply p k
    · rintro ⟨u,rfl⟩
      apply LinearMap.ext
      intro a
      simp [e.apply_apply_eq_zero]

private def Test (f : A →ₗ[R] B) (g : B →ₗ[R] C) (N : Type*)
    [AddCommGroup N] [Module R N] :=
  Injective (fun u : C →ₗ[R] N => u.comp g) ∧
  Exact (fun u : C →ₗ[R] N => u.comp g) (fun v => v.comp f)

-- Only these three instances of the universally quantified test are needed.
private lemma detect (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (t₁ : Test f g (C ⧸ g.range)) (t₂ : Test f g C) (t₃ : Test f g (B ⧸ f.range)) :
    Exact f g ∧ Surjective g := by
  have sur : Surjective g := by
    have h : g.range.mkQ = 0 := t₁.1 (LinearMap.ext fun x =>
      (LinearMap.exact_map_mkQ_range g).apply_apply_eq_zero x)
    exact fun y => (LinearMap.exact_map_mkQ_range g y).mp (by rw [h]; rfl)
  have comp : g.comp f = 0 := (t₂.2 g).mpr ⟨LinearMap.id,rfl⟩
  obtain ⟨q,hq⟩ := (t₃.2 f.range.mkQ).mp
    (LinearMap.ext fun x => (LinearMap.exact_map_mkQ_range f).apply_apply_eq_zero x)
  refine ⟨fun y => ⟨?_,?_⟩,sur⟩
  · intro hy
    apply (LinearMap.exact_map_mkQ_range f y).mp
    change q.comp g = _ at hq
    rw [← hq,LinearMap.comp_apply,hy,map_zero]
  · rintro ⟨x,rfl⟩
    exact DFunLike.congr_fun comp x

private lemma transfer (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (e : Exact f g) (p : Surjective g) : Test (f.rTensor M) (g.rTensor M) N := by
  obtain ⟨i,h⟩ := descend (M := M →ₗ[R] N) f g e p
  constructor
  · intro u v huv
    have eq : curry u = curry v := i (by
      ext b m
      exact DFunLike.congr_fun huv (b ⊗ₜ[R] m))
    ext c m
    exact DFunLike.congr_fun (DFunLike.congr_fun eq c) m
  · intro v
    constructor
    · intro hv
      have zero : (curry v).comp f = 0 := by
        ext a m
        exact DFunLike.congr_fun hv (a ⊗ₜ[R] m)
      obtain ⟨q,hq⟩ := (h _).mp zero
      refine ⟨lift q,?_⟩
      ext b m
      exact DFunLike.congr_fun (DFunLike.congr_fun hq b) m
    · rintro ⟨u,rfl⟩
      have zero := (h ((curry u).comp g)).mpr ⟨curry u,rfl⟩
      ext a m
      exact DFunLike.congr_fun (DFunLike.congr_fun zero a) m

/-- mod.exact.tensor.proof-by-adjunction. Detect exactness by testing maps out. -/
theorem adjunction (M : Type*) [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (e : Exact f g) (p : Surjective g) :
    Exact (f.rTensor M) (g.rTensor M) ∧ Surjective (g.rTensor M) :=
  detect _ _ (transfer M _ f g e p) (transfer M _ f g e p) (transfer M _ f g e p)

/-- mod.exact.tensor.proof-by-elements. Invert the quotient map on pure tensors. -/
theorem elements (M : Type*) [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (e : Exact f g) (p : Surjective g) :
    Exact (f.rTensor M) (g.rTensor M) ∧ Surjective (g.rTensor M) := by
  let I := (f.rTensor M).range
  have sur : Surjective (g.rTensor M) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c m =>
      obtain ⟨b,rfl⟩ := p c
      exact ⟨b ⊗ₜ[R] m,rfl⟩
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,map_add _ _ _⟩
  have van : I ≤ (g.rTensor M).ker := by
    rintro _ ⟨x,rfl⟩
    change g.rTensor M (f.rTensor M x) = 0
    induction x using TensorProduct.inductionOn with
    | tmul a m => simp [e.apply_apply_eq_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  let bar := I.liftQ (g.rTensor M) van
  have onto : Surjective bar := by
    intro t
    obtain ⟨x,rfl⟩ := sur t
    exact ⟨I.mkQ x,rfl⟩
  let d := curry I.mkQ
  have well : g.ker ≤ d.ker := by
    intro b hb
    obtain ⟨a,rfl⟩ := (e b).mp hb
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro m
    exact (LinearMap.exact_map_mkQ_range (f.rTensor M)).apply_apply_eq_zero (a ⊗ₜ[R] m)
  let h := LinearMap.liftOfSurjective p ⟨d,well⟩
  have inverse : LeftInverse (lift h) bar := by
    intro t
    obtain ⟨x,rfl⟩ := I.mkQ_surjective t
    change lift h (g.rTensor M x) = I.mkQ x
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      change h (g b) m = d b m
      exact DFunLike.congr_fun (LinearMap.equivOfSurjective_apply p well) m
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  have iso : Bijective bar := ⟨inverse.injective,onto⟩
  refine ⟨fun y => ⟨?_,fun hy => van hy⟩,sur⟩
  intro hy
  exact (LinearMap.exact_map_mkQ_range _ y).mp
    (iso.1 (hy.trans (map_zero bar).symm))
end Arche.Lessons.ExactSequences.Tensor
