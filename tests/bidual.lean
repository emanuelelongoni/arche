import Arche.Lessons.Category.Bidual
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

noncomputable section
open CategoryTheory Module Arche.Bidual

example : oneBasis () = 1 ∧ twoBasis () = 2 ∧
    matching oneBasis 1 1 = 1 ∧ matching twoBasis 1 1 = 1/4 ∧
    matching oneBasis ≠ matching twoBasis := workshops

#print axioms Arche.Bidual.workshops

universe u
variable {K V W Z ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
example (f : V →ₗ[K] W) (g : W →ₗ[K] Z) :
    (g.comp f).dualMap = f.dualMap.comp g.dualMap ∧
    (g.comp f).dualMap.dualMap = g.dualMap.dualMap.comp f.dualMap.dualMap :=
  ⟨singleComp f g, doubleComp f g⟩
example (f : V →ₗ[K] W) :
    (Dual.eval K W).comp f = f.dualMap.dualMap.comp (Dual.eval K V) := square f
example [Finite ι] [DecidableEq ι] (b : Basis ι K V) :
    (matching b.dualBasis).toLinearMap.comp (matching b).toLinearMap = Dual.eval K V :=
  twoMatches b
example (F : Type u) [Field F] : 𝟭 (FGModuleCat.{u} F) ≅ double F := natural F
example (F : Type u) [Field F] :
    (journey F).functor = 𝟭 (FGModuleCat.{u} F) ∧ (journey F).inverse = double F :=
  ⟨rfl, rfl⟩
#print axioms Arche.Bidual.square
#print axioms Arche.Bidual.journey

example (f : V →ₗ[K] W) (p : V ≃ₗ[K] Dual K V) (q : W ≃ₗ[K] Dual K W)
    (h : f.dualMap.comp (q.toLinearMap.comp f) = p.toLinearMap) :
    (p.symm.toLinearMap.comp (f.dualMap.comp q.toLinearMap)).comp f = LinearMap.id :=
  forced f p q h
example : ¬ ∃ p : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, (0 : ℝ →ₗ[ℝ] ℝ).dualMap.comp
    (p.toLinearMap.comp (0 : ℝ →ₗ[ℝ] ℝ)) = p.toLinearMap := zeroDetour
example (f : V ≃ₗ[K] W) (g : W ≃ₗ[K] Z) :
    (f.trans g).symm.dualMap = f.symm.dualMap.trans g.symm.dualMap := forward f g
example : matching oneBasis (twice 1) 2 = 4 ∧
    twice.symm.dualMap (matching oneBasis 1) 2 = 1 ∧
    (matching oneBasis).toLinearMap.comp twice.toLinearMap ≠
      twice.symm.dualMap.toLinearMap.comp (matching oneBasis).toLinearMap := doubling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
example (P : E →ₗ[ℝ] E) (x y : E) (h : ∀ a b, inner ℝ b (P a) = inner ℝ (P b) a) :
    P.dualMap (ruler y) = ruler (P y) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) = Dual.eval ℝ E (P x) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) (ruler y) = inner ℝ y (P x) :=
  projection P h x y

example (F : Type u) [Field F] (X Y : FGModuleCat.{u} F) (f : X ⟶ Y) :
    (natural F).inv.app X ≫ f = (double F).map f ≫ (natural F).inv.app Y :=
  ((natural F).inv.naturality f).symm

example (F : Type u) [Field F] (X : FGModuleCat.{u} F) :
    ((natural F).hom.app X).hom.hom = Dual.eval F X ∧
    (journey F).unitIso.hom.app X = (natural F).hom.app X ∧
    (journey F).counitIso.hom.app X = (natural F).inv.app X := ⟨rfl, rfl, rfl⟩

example (F : Type u) [Field F] (X : Type u) [AddCommGroup X] [Module F X] :
    (LinearMap.id : X →ₗ[F] X).dualMap = LinearMap.id ∧
      (LinearMap.id : X →ₗ[F] X).dualMap.dualMap = LinearMap.id ∧
      (LinearEquiv.refl F X).symm.dualMap = LinearEquiv.refl F (Dual F X) :=
  ⟨singleId, doubleId, forwardId⟩

example (f : V →ₗ[K] W) (v : V) (k : Dual K W) :
    Dual.eval K W (f v) k = k (f v) ∧
    f.dualMap.dualMap (Dual.eval K V v) k = Dual.eval K V v (f.dualMap k) ∧
    Dual.eval K V v (f.dualMap k) = k (f v) := readings f v k

example (P : E →ₗ[ℝ] E) (S : Submodule ℝ E) (lands : ∀ a, P a ∈ S)
    (perp : ∀ a, ∀ b ∈ S, inner ℝ b (a - P a) = 0) (x y : E) :
    P.dualMap (ruler y) = ruler (P y) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) = Dual.eval ℝ E (P x) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) (ruler y) = inner ℝ y (P x) :=
  fromRail P S lands perp x y

#print axioms Arche.Bidual.roundTrips
#print axioms Arche.Bidual.doubleComp
#print axioms Arche.Bidual.readAt
#print axioms Arche.Bidual.twoMatches
#print axioms Arche.Bidual.reversible
#print axioms Arche.Bidual.natural
#print axioms Arche.Bidual.zeroDetour
#print axioms Arche.Bidual.forward
#print axioms Arche.Bidual.doubling
#print axioms Arche.Bidual.projection
#print axioms Arche.Bidual.fromRail

example [Finite ι] [DecidableEq ι] (b : Basis ι K V) :
    ∃ c : Basis ι K (Dual K V), ∀ i j, c i (b j) = if j = i then 1 else 0 := finiteBasis b
example [Finite ι] [DecidableEq ι] (b : Basis ι K V) :
    (Arche.Bidual.reverse b).comp b.toDual = LinearMap.id ∧
    b.toDual.comp (Arche.Bidual.reverse b) = LinearMap.id := roundTrips b
example [FiniteDimensional K V] : Function.Bijective (Dual.eval K V) := reversible K V
#print axioms Arche.Bidual.finiteBasis
