import Arche.Lessons.Next.N9Scalars.RightExact

/-!
# Constructions that keep cokernels and sums are tensor products

Certificate for `mod.scalars.watts.proof`.  The ring need not commute.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Watts

open MulOpposite DirectSum
open Arche.Lessons.Modules.TensorHom (Tensor)
open Arche.Lessons.Next.N9Scalars.Shared Arche.Lessons.Next.N9Scalars.RightExact

noncomputable section

universe u w

/-- A construction `F` that assigns to each left `R`-module `M` an abelian group `F(M)` and to each
linear map a homomorphism, and that respects identities, composites and sums of maps. -/
structure Construction (R : Type u) [Ring R] where
  obj (M : Type u) [AddCommGroup M] [Module R M] : Type w
  group (M : Type u) [AddCommGroup M] [Module R M] : AddCommGroup (obj M)
  map {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : obj M →+ obj N
  map_id (M : Type u) [AddCommGroup M] [Module R M] :
    map (LinearMap.id : M →ₗ[R] M) = AddMonoidHom.id (obj M)
  map_comp {M N L : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup L] [Module R L] (g : N →ₗ[R] L) (f : M →ₗ[R] N) :
    map (g.comp f) = (map g).comp (map f)
  map_add {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f f' : M →ₗ[R] N) : map (f + f') = map f + map f'

variable {R : Type u} [Ring R]

instance (F : Construction.{u, w} R) (M : Type u) [AddCommGroup M] [Module R M] :
    AddCommGroup (F.obj M) := F.group M

/-- If `A → B → C → 0` is exact, then so is `F(A) → F(B) → F(C) → 0`. -/
def Construction.KeepsCokernels (F : Construction.{u, w} R) : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
    Function.Exact f g → Function.Surjective g →
      Function.Exact (F.map f) (F.map g) ∧ Function.Surjective (F.map g)

/-- The map `⨁ F(Mᵢ) → F(⨁ Mᵢ)` made from the inclusions. -/
def Construction.sumMap (F : Construction.{u, w} R) {I : Type u} [DecidableEq I] (M : I → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] : (⨁ i, F.obj (M i)) →+ F.obj (⨁ i, M i) :=
  DirectSum.toAddMonoid fun i => F.map (DirectSum.lof R I M i)

/-- For every family the maps made from the inclusions give an isomorphism. -/
def Construction.KeepsSums (F : Construction.{u, w} R) : Prop :=
  ∀ (I : Type u) [DecidableEq I] (M : I → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
    Function.Bijective (F.sumMap M)

/-- `ρ_r : R → R`, `x ↦ x r`. -/
def rho (r : R) : R →ₗ[R] R where
  toFun x := x * r
  map_add' x y := add_mul x y r
  map_smul' s x := mul_assoc s x r

/-- `φ_m : R → M`, `x ↦ x m`. -/
def phi {M : Type*} [AddCommGroup M] [Module R M] (m : M) : R →ₗ[R] M where
  toFun x := x • m
  map_add' x y := add_smul x y m
  map_smul' s x := mul_smul s x m

/-! ### Step 1 -/

variable (F : Construction.{u, w} R)

/-- `P = F(R)` is a right `R`-module with `p r = F(ρ_r)(p)`. -/
instance rightModule : Module Rᵐᵒᵖ (F.obj R) where
  smul r p := F.map (rho r.unop) p
  one_smul p := by
    change F.map (rho (1 : R)) p = p
    rw [show rho (1 : R) = LinearMap.id from LinearMap.ext mul_one, F.map_id, AddMonoidHom.id_apply]
  mul_smul s r p := by
    change F.map (rho (r.unop * s.unop)) p = F.map (rho s.unop) (F.map (rho r.unop) p)
    rw [← AddMonoidHom.comp_apply, ← F.map_comp]
    congr 2
    exact LinearMap.ext fun x => (mul_assoc x r.unop s.unop).symm
  smul_zero r := map_zero _
  smul_add r p q := map_add _ p q
  add_smul r s p := by
    change F.map (rho (r.unop + s.unop)) p = F.map (rho r.unop) p + F.map (rho s.unop) p
    rw [show rho (r.unop + s.unop) = rho r.unop + rho s.unop from
      LinearMap.ext fun x => mul_add x _ _, F.map_add, AddMonoidHom.add_apply]
  zero_smul p := by
    change F.map (rho (0 : R)) p = 0
    have h : F.map (rho (0 : R)) + F.map (rho (0 : R)) = F.map (rho (0 : R)) := by
      rw [← F.map_add]
      congr 1
      exact LinearMap.ext fun x => by simp [rho]
    rw [add_eq_left.1 h, AddMonoidHom.zero_apply]

theorem smul_def (r : R) (p : F.obj R) : op r • p = F.map (rho r) p := rfl

/-! ### Step 2 -/

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- `(p, m) ↦ F(φ_m)(p)` is balanced and gives `τ_M`. -/
def tau (M : Type u) [AddCommGroup M] [Module R M] : Tensor R (F.obj R) M →+ F.obj M :=
  lift (fun p m => F.map (phi m) p) (fun p q m => map_add _ p q)
    (fun p m m' => by
      rw [show (phi (m + m') : R →ₗ[R] M) = phi m + phi m' from
        LinearMap.ext fun x => smul_add x m m', F.map_add, AddMonoidHom.add_apply])
    (fun p r m => by
      rw [smul_def, ← AddMonoidHom.comp_apply, ← F.map_comp]
      congr 2
      exact LinearMap.ext fun x => mul_smul x r m)

theorem tau_tens (p : F.obj R) (m : M) : tau F M (tens R p m) = F.map (phi m) p :=
  lift_tens _ _ _ _ p m

/-- `F(f) ∘ τ_M = τ_N ∘ (1 ⊗ f)`. -/
theorem tau_natural (f : M →ₗ[R] N) :
    (F.map f).comp (tau F M) = (tau F N).comp (oneTensor (F.obj R) f) :=
  tensor_ext fun p m => by
    have e : f.comp (phi m) = phi (f m) := LinearMap.ext fun x => map_smul f x m
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, oneTensor_tens, tau_tens, tau_tens, ← e,
      F.map_comp, AddMonoidHom.comp_apply]

theorem tau_natural_apply (f : M →ₗ[R] N) (t : Tensor R (F.obj R) M) :
    F.map f (tau F M t) = tau F N (oneTensor (F.obj R) f t) := DFunLike.congr_fun (tau_natural F f) t

/-! ### Step 3 -/

/-- `τ_R(p ⊗ r) = p r`, and this is an isomorphism by part (d) of `mod.scalars.right-exact`. -/
theorem tau_ring : Function.Bijective (tau F R) := by
  have e : tau F R = ringMap R (F.obj R) := tensor_ext fun p r => by
    rw [tau_tens, ringMap_tens, smul_def]
    rfl
  exact e ▸ ringMap_bijective

/-- The free module `R^(I)`. -/
abbrev Free (R : Type u) [Ring R] (I : Type u) [DecidableEq I] : Type u := ⨁ _ : I, R

/-- The sum of copies of a bijective map is bijective. -/
theorem copies_bijective {I : Type*} [DecidableEq I] {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {t : X →+ Y} (ht : Function.Bijective t) :
    Function.Bijective (DirectSum.map (fun _ : I => t)) :=
  ⟨(DirectSum.map_injective _).2 fun _ => ht.1, (DirectSum.map_surjective _).2 fun _ => ht.2⟩

/-- `τ` is an isomorphism for a free module: it becomes the sum of copies of `τ_R`. -/
theorem tau_free (hs : F.KeepsSums) (I : Type u) [DecidableEq I] :
    Function.Bijective (tau F (Free R I)) := by
  have square : (tau F (Free R I)).comp (RightExact.sumMap R (F.obj R) fun _ : I => R) =
      (F.sumMap fun _ : I => R).comp (DirectSum.map fun _ : I => tau F R) :=
    DirectSum.addHom_ext' fun i => AddMonoidHom.ext fun t => by
      simp only [AddMonoidHom.comp_apply, RightExact.sumMap, Construction.sumMap,
        DirectSum.toAddMonoid_of, DirectSum.map_of]
      exact (tau_natural_apply F _ t).symm
  have h : Function.Bijective
      ((tau F (Free R I)).comp (RightExact.sumMap R (F.obj R) fun _ : I => R)) := by
    rw [square, AddMonoidHom.coe_comp]
    exact (hs I _).comp (copies_bijective (tau_ring F))
  rw [AddMonoidHom.coe_comp] at h
  exact (Function.Bijective.of_comp_iff _ (sumMap_bijective _)).1 h

/-! ### Step 4 -/

/-- Every module is an image of a free module, with the family of all its elements. -/
theorem cover (M : Type u) [AddCommGroup M] [Module R M] [DecidableEq M] :
    ∃ g : Free R M →ₗ[R] M, Function.Surjective g :=
  ⟨DirectSum.toModule R M M fun m => phi m, fun m =>
    ⟨DirectSum.lof R M (fun _ => R) m 1, by rw [DirectSum.toModule_lof]; exact one_smul R m⟩⟩

/-- There is an exact sequence `A → B → M → 0` with `A` and `B` free. -/
theorem presentation (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (I J : Type u) (_ : DecidableEq I) (_ : DecidableEq J) (f : Free R J →ₗ[R] Free R I)
      (g : Free R I →ₗ[R] M), Function.Exact f g ∧ Function.Surjective g := by
  classical
  obtain ⟨g, hg⟩ := cover (R := R) M
  obtain ⟨k, hk⟩ := cover (R := R) (LinearMap.ker g)
  refine ⟨M, LinearMap.ker g, inferInstance, inferInstance, (LinearMap.ker g).subtype.comp k, g,
    fun b => ⟨fun hb => ?_, ?_⟩, hg⟩
  · obtain ⟨a, ha⟩ := hk ⟨b, hb⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, rfl⟩
    exact (k a).2

theorem tau_bijective (hc : F.KeepsCokernels) (hs : F.KeepsSums) (M : Type u) [AddCommGroup M]
    [Module R M] : Function.Bijective (tau F M) := by
  obtain ⟨I, J, _, _, f, g, hfg, hg⟩ := presentation (R := R) M
  obtain ⟨exF, surF⟩ := hc _ _ _ f g hfg hg
  have surT := one_surjective (P := F.obj R) hg
  have exT := one_exact (P := F.obj R) hfg hg
  have hB := tau_free F hs I
  have hA := tau_free F hs J
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := surT w
    have h0 : F.map g (tau F _ z) = 0 := by rw [tau_natural_apply, hw]
    obtain ⟨y, hy⟩ := (exF _).1 h0
    obtain ⟨z', rfl⟩ := hA.2 y
    rw [tau_natural_apply] at hy
    rw [← hB.1 hy]
    exact exT.apply_apply_eq_zero z'
  · obtain ⟨y, rfl⟩ := surF x
    obtain ⟨z, rfl⟩ := hB.2 y
    exact ⟨oneTensor _ g z, (tau_natural_apply F g z).symm⟩

/-- **mod.scalars.watts.proof.** Let `F` respect identities, composites and sums of maps, cokernels and
direct sums. (a) `P = F(R)` is a right module with `p r = F(ρ_r)(p)`. (b) For every `M` there is exactly
one additive `τ_M : P ⊗ M → F(M)` with `τ_M(p ⊗ m) = F(φ_m)(p)`; it is an isomorphism, and
`F(f) ∘ τ_M = τ_N ∘ (1 ⊗ f)`. -/
theorem watts (F : Construction.{u, w} R) (hc : F.KeepsCokernels) (hs : F.KeepsSums) :
    ∃ _ : Module Rᵐᵒᵖ (F.obj R), (∀ (r : R) (p : F.obj R), op r • p = F.map (rho r) p) ∧
      ∃ τ : ∀ (M : Type u) [AddCommGroup M] [Module R M], Tensor R (F.obj R) M →+ F.obj M,
        (∀ (M : Type u) [AddCommGroup M] [Module R M],
          (∀ (p : F.obj R) (m : M), τ M (tens R p m) = F.map (phi m) p) ∧
          (∀ σ : Tensor R (F.obj R) M →+ F.obj M,
            (∀ (p : F.obj R) (m : M), σ (tens R p m) = F.map (phi m) p) → σ = τ M) ∧
          Function.Bijective (τ M)) ∧
        ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
          (f : M →ₗ[R] N), (F.map f).comp (τ M) = (τ N).comp (oneTensor (F.obj R) f) :=
  ⟨rightModule F, smul_def F, tau F, fun M _ _ => ⟨tau_tens F, fun _ h => tensor_ext fun p m =>
    (h p m).trans (tau_tens F p m).symm, tau_bijective F hc hs M⟩, fun _ _ _ _ _ _ f => tau_natural F f⟩

end

end Arche.Lessons.Next.N9Scalars.Watts
