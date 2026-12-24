import Arche.Lessons.Modules.TensorHom

/-! Progenerators, and the two functors `Hom_R(P, -)` and `- ⊗_S P` with `S = End_R(P)`.
Right modules over `R` are modules over `Rᵐᵒᵖ`. The bimodule structures and the tensor product
over a ring that need not be commutative are those of `mod.tensor.curry.proof`. -/

namespace Arche.Lessons.Morita.Shared

open CategoryTheory MulOpposite Arche.Lessons.Modules.TensorHom

universe u

/-- The category of right `R`-modules. -/
abbrev RightMod (R : Type u) [Ring R] := ModuleCat.{u} Rᵐᵒᵖ

section Defs
variable (R : Type*) (P : Type*) [Ring R] [AddCommGroup P] [Module Rᵐᵒᵖ P]

/-- `P` is a generator: there are `n ≥ 1` and a surjective linear map `P^n → R`. -/
def IsGenerator : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ f : (Fin n → P) →ₗ[Rᵐᵒᵖ] R, Function.Surjective f

/-- A progenerator is a finitely generated projective generator. -/
structure IsProgenerator : Prop where
  finite : Module.Finite Rᵐᵒᵖ P
  projective : Module.Projective Rᵐᵒᵖ P
  generator : IsGenerator R P

end Defs

noncomputable section

variable (R : Type u) (P : Type u) [Ring R] [AddCommGroup P] [Module Rᵐᵒᵖ P]

/-- `S = End_R(P)`, which acts on `P` from the left. -/
abbrev S := Module.End Rᵐᵒᵖ P

variable {R P} in
/-- Composition with a linear map `f : M → N` as a map `Hom(P, M) → Hom(P, N)`. -/
def postcomp {M N : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M →ₗ[Rᵐᵒᵖ] N) : RightHom R P M →ₗ[(S R P)ᵐᵒᵖ] RightHom R P N where
  toFun u := f.comp (val u)
  map_add' _ _ := right_ext fun _ => map_add f _ _
  map_smul' _ _ := right_ext fun _ => rfl

/-- The functor `F(M) = Hom_R(P, M)`, with `(u s)(p) = u(s(p))`. -/
def F : RightMod R ⥤ RightMod (S R P) where
  obj M := ModuleCat.of _ (RightHom R P M)
  map f := ModuleCat.ofHom (postcomp f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma F_smul (M : RightMod R) (v : (F R P).obj M) (s : S R P) (p : P) :
    val (op s • v : RightHom R P M) p = val (show RightHom R P M from v) (s p) := rfl

variable {R P} in
/-- The map `n ⊗ p ↦ g(n) ⊗ p`. -/
def tmap {M N : Type u} [AddCommGroup M] [Module (S R P)ᵐᵒᵖ M] [AddCommGroup N]
    [Module (S R P)ᵐᵒᵖ N] (g : M →ₗ[(S R P)ᵐᵒᵖ] N) :
    Tensor (S R P) M P →ₗ[Rᵐᵒᵖ] Tensor (S R P) N P :=
  extend
    { toFun := fun m p => pure _ (g m) p
      left := fun a b n => by rw [map_add, (pure_rules _).1]
      right := fun m a b => (pure_rules _).2.1 _ _ _
      balance := fun m r n => by rw [map_smul, (pure_rules _).2.2]
      linear := fun m s n => (rho_pure (S R P) s (g m) n).symm }

variable {R P} in
lemma tmap_pure {M N : Type u} [AddCommGroup M] [Module (S R P)ᵐᵒᵖ M] [AddCommGroup N]
    [Module (S R P)ᵐᵒᵖ N] (g : M →ₗ[(S R P)ᵐᵒᵖ] N) (m : M) (p : P) :
    tmap g (pure _ m p) = pure _ (g m) p := descend_pure _ m p

variable {R P} in
lemma tensor_ext {M : Type u} [AddCommGroup M] [Module (S R P)ᵐᵒᵖ M] {N : Type u} [AddCommGroup N]
    [Module Rᵐᵒᵖ N] {f g : Tensor (S R P) M P →ₗ[Rᵐᵒᵖ] N}
    (h : ∀ m p, f (pure _ m p) = g (pure _ m p)) : f = g :=
  LinearMap.ext fun x => DFunLike.congr_fun
    (hom_ext (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) h) x

/-- The functor `G(N) = N ⊗_S P`. -/
def G : RightMod (S R P) ⥤ RightMod R where
  obj N := ModuleCat.of _ (Tensor (S R P) N P)
  map g := ModuleCat.ofHom (tmap g.hom)
  map_id _ := ModuleCat.hom_ext (tensor_ext fun _ _ => tmap_pure _ _ _)
  map_comp f g := ModuleCat.hom_ext (tensor_ext fun m p => by
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, tmap_pure])

section Maps
variable (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M]
  (N : Type u) [AddCommGroup N] [Module (S R P)ᵐᵒᵖ N]

/-- The map `ε_M : Hom(P, M) ⊗ P → M`, `u ⊗ p ↦ u(p)`. It is well defined, since `u s ⊗ p` and
`u ⊗ s p` both go to `u(s(p))`. -/
def epsMap : Tensor (S R P) (RightHom R P M) P →ₗ[Rᵐᵒᵖ] M :=
  extend
    { toFun := fun v p => v p
      left := fun _ _ _ => rfl
      right := fun v _ _ => map_add (val v) _ _
      balance := fun _ _ _ => rfl
      linear := fun v _ _ => map_smul (val v) _ _ }

lemma epsMap_pure (v : RightHom R P M) (p : P) : epsMap R P M (pure _ v p) = v p :=
  descend_pure _ v p

/-- The map `η_N : N → Hom(P, N ⊗ P)`, `n ↦ (p ↦ n ⊗ p)`. -/
def etaMap : N →ₗ[(S R P)ᵐᵒᵖ] RightHom R P (Tensor (S R P) N P) where
  toFun n := show P →ₗ[Rᵐᵒᵖ] _ from
    { toFun := fun p => pure _ n p
      map_add' := (pure_rules _).2.1 n
      map_smul' := fun r p => (rho_pure (S R P) r.unop n p).symm }
  map_add' a b := right_ext fun p => (pure_rules (S R P)).1 a b p
  map_smul' s n := right_ext fun p => (pure_rules (S R P)).2.2 n s.unop p

lemma etaMap_apply (n : N) (p : P) : etaMap R P N n p = pure _ n p := rfl

variable {M N} in
lemma eps_natural {M₁ : Type u} [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] (f : M →ₗ[Rᵐᵒᵖ] M₁) :
    (epsMap R P M₁).comp (tmap (postcomp f)) = f.comp (epsMap R P M) :=
  tensor_ext fun v p => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tmap_pure, epsMap_pure, epsMap_pure]; rfl

lemma left_triangle :
    (epsMap R P (Tensor (S R P) N P)).comp (tmap (etaMap R P N)) = LinearMap.id :=
  tensor_ext fun n p => by
    rw [LinearMap.comp_apply, tmap_pure, epsMap_pure]; rfl

lemma right_triangle : (postcomp (epsMap R P M)).comp (etaMap R P (RightHom R P M)) =
    LinearMap.id :=
  LinearMap.ext fun v => right_ext fun p => epsMap_pure R P M v p

end Maps

/-- The natural map `ε : G F → 1`. -/
def eps : F R P ⋙ G R P ⟶ 𝟭 (RightMod R) where
  app M := ModuleCat.ofHom (epsMap R P M)
  naturality _ _ f := ModuleCat.hom_ext (eps_natural R P f.hom)

/-- The natural map `η : 1 → F G`. -/
def eta : 𝟭 (RightMod (S R P)) ⟶ G R P ⋙ F R P where
  app N := ModuleCat.ofHom (etaMap R P N)
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun n => right_ext fun p =>
    (tmap_pure g.hom n p).symm)

/-- `ε` and `η` make `G` a left adjoint of `F`. -/
def adj : G R P ⊣ F R P where
  unit := eta R P
  counit := eps R P
  left_triangle_components N := ModuleCat.hom_ext (left_triangle R P N)
  right_triangle_components M := ModuleCat.hom_ext (right_triangle R P M)

end

end Arche.Lessons.Morita.Shared
