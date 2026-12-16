import Arche.Lessons.Linear.BasisExtension
import Arche.Lessons.Linear.Rail
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! M025. Algebraic duality. The only inner product occurs in the return to a projection. -/
noncomputable section
namespace Arche.Bidual
open CategoryTheory Module
universe u

variable {K V W Z ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

section Basis
variable [Finite ι] [DecidableEq ι] (b : Basis ι K V)

/-- The quoted finite dual basis theorem supplies precisely these data. -/
theorem finiteBasis : ∃ c : Basis ι K (Dual K V),
    ∀ i j, c i (b j) = if j = i then 1 else 0 :=
  ⟨b.dualBasis, b.dualBasis_apply_self⟩

/-- Extend the reverse matching. We take the finite dual basis theorem as given. -/
def reverse : Dual K V →ₗ[K] V := b.dualBasis.constr K b

theorem roundTrips :
    (reverse b).comp b.toDual = LinearMap.id ∧
    b.toDual.comp (reverse b) = LinearMap.id := by
  have forward (i : ι) : b.toDual (b i) = b.dualBasis i := rfl
  have back (i : ι) : reverse b (b.dualBasis i) = b i := b.dualBasis.constr_basis K b i
  constructor
  · apply BasisExtension.agree b
    intro i
    rw [LinearMap.comp_apply, forward, back, LinearMap.id_apply]
  · apply BasisExtension.agree b.dualBasis
    intro i
    rw [LinearMap.comp_apply, back, forward, LinearMap.id_apply]

def matching : V ≃ₗ[K] Dual K V where
  __ := b.toDual
  invFun := reverse b
  left_inv x := LinearMap.congr_fun (roundTrips b).1 x
  right_inv y := LinearMap.congr_fun (roundTrips b).2 y

theorem countTwice (i : ι) (x y : K) :
    matching b (x • b i) (y • b i) = x * y := by
  rw [map_smul (matching b), LinearMap.smul_apply, map_smul]
  change x * (y * b.toDual (b i) (b i)) = x * y
  rw [b.toDual_apply, ite_eq_left rfl, mul_one]
end Basis

def twice : ℝ ≃ₗ[ℝ] ℝ := Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 2 (by norm_num))
def oneBasis := Basis.singleton Unit ℝ
def twoBasis := oneBasis.map twice

theorem workshops : oneBasis () = 1 ∧ twoBasis () = 2 ∧
    matching oneBasis 1 1 = 1 ∧ matching twoBasis 1 1 = 1/4 ∧
    matching oneBasis ≠ matching twoBasis := by
  have first : oneBasis () = 1 := Basis.singleton_apply _ _ _
  have second : twoBasis () = 2 := by
    change 2 * oneBasis () = 2
    rw [first, mul_one]
  have a := countTwice oneBasis () 1 1
  simp only [one_smul, first, one_mul] at a
  have b := countTwice twoBasis () (1/2) (1/2)
  rw [second] at b
  norm_num at b
  refine ⟨first, second, a, b, fun h => ?_⟩
  rw [h, b] at a
  norm_num at a

theorem singleId : (LinearMap.id : V →ₗ[K] V).dualMap = LinearMap.id :=
  LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

theorem singleComp (f : V →ₗ[K] W) (g : W →ₗ[K] Z) :
    (g.comp f).dualMap = f.dualMap.comp g.dualMap := by
  refine LinearMap.ext fun l => LinearMap.ext fun v => ?_
  show l (g (f v)) = (l.comp g) (f v)
  rfl

theorem doubleId : (LinearMap.id : V →ₗ[K] V).dualMap.dualMap = LinearMap.id := by
  rw [singleId, singleId]

theorem doubleComp (f : V →ₗ[K] W) (g : W →ₗ[K] Z) :
    (g.comp f).dualMap.dualMap = g.dualMap.dualMap.comp f.dualMap.dualMap := by
  rw [singleComp, singleComp]

/-- Evaluation is linear in j by pointwise operations, then in v by j's laws. -/
def readAt (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    V →ₗ[K] Dual K (Dual K V) where
  toFun v := { toFun := fun j => j v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_add' v w := LinearMap.ext fun j => map_add j v w
  map_smul' a v := LinearMap.ext fun j => map_smul j a v

theorem readings (f : V →ₗ[K] W) (v : V) (k : Dual K W) :
    readAt K W (f v) k = k (f v) ∧
    f.dualMap.dualMap (readAt K V v) k = readAt K V v (f.dualMap k) ∧
    readAt K V v (f.dualMap k) = k (f v) :=
  ⟨rfl, rfl, rfl⟩

theorem square (f : V →ₗ[K] W) :
    (Dual.eval K W).comp f = f.dualMap.dualMap.comp (Dual.eval K V) := by
  refine LinearMap.ext fun v => LinearMap.ext fun k => ?_
  obtain ⟨across, down, last⟩ := readings f v k
  exact across.trans (down.trans last).symm

/-- Two uses of agreement on a basis, outside and inside. -/
theorem twoMatches [Finite ι] [DecidableEq ι] (b : Basis ι K V) :
    (matching b.dualBasis).toLinearMap.comp (matching b).toLinearMap = Dual.eval K V := by
  apply BasisExtension.agree b
  intro i
  apply BasisExtension.agree b.dualBasis
  intro j
  change b.dualBasis.toDual (b.dualBasis i) (b.dualBasis j) = b.dualBasis j (b i)
  rw [Basis.toDual_apply, Basis.dualBasis_apply_self]

theorem reversible (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Function.Bijective (Dual.eval K V) := by
  let b := Module.finBasis K V
  rw [← twoMatches b]
  exact (matching b.dualBasis).bijective.comp (matching b).bijective

variable (F : Type u) [Field F]

def double : FGModuleCat.{u} F ⥤ FGModuleCat.{u} F where
  obj X := FGModuleCat.of F (Dual F (Dual F X))
  map f := FGModuleCat.ofHom f.hom.hom.dualMap.dualMap
  map_id _ := FGModuleCat.hom_ext doubleId
  map_comp f g := FGModuleCat.hom_ext (doubleComp f.hom.hom g.hom.hom)

def component (X : FGModuleCat.{u} F) : X ≅ (double F).obj X :=
  (LinearEquiv.ofBijective _ (reversible F X)).toFGModuleCatIso

/-- ofComponents composes the square with the two inverse arrows to get the return square. -/
def natural : 𝟭 (FGModuleCat.{u} F) ≅ double F :=
  NatIso.ofComponents (component F) (fun f => FGModuleCat.hom_ext (square f.hom.hom))

def journey : FGModuleCat.{u} F ≌ FGModuleCat.{u} F where
  functor := 𝟭 _
  inverse := double F
  unitIso := natural F
  counitIso := (natural F).symm
  functor_unitIso_comp X := (component F X).hom_inv_id


theorem forced (f : V →ₗ[K] W) (p : V ≃ₗ[K] Dual K V) (q : W ≃ₗ[K] Dual K W)
    (h : f.dualMap.comp (q.toLinearMap.comp f) = p.toLinearMap) :
    (p.symm.toLinearMap.comp (f.dualMap.comp q.toLinearMap)).comp f = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change p.symm ((f.dualMap.comp (q.toLinearMap.comp f)) x) = x
  rw [h]
  exact p.symm_apply_apply x

theorem zeroDetour : ¬ ∃ p : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, (0 : ℝ →ₗ[ℝ] ℝ).dualMap.comp
    (p.toLinearMap.comp (0 : ℝ →ₗ[ℝ] ℝ)) = p.toLinearMap := by
  rintro ⟨p,h⟩
  have one := LinearMap.congr_fun (forced 0 p p h) 1
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.id_apply] at one
  exact zero_ne_one one

theorem forwardId :
    (LinearEquiv.refl K V).symm.dualMap = LinearEquiv.refl K (Dual K V) :=
  LinearEquiv.ext fun _ => LinearMap.ext fun _ => rfl

theorem forward (f : V ≃ₗ[K] W) (g : W ≃ₗ[K] Z) :
    (f.trans g).symm.dualMap = f.symm.dualMap.trans g.symm.dualMap := by
  refine LinearEquiv.ext fun k => LinearMap.ext fun z => ?_
  show k (f.symm (g.symm z)) = (f.symm.dualMap k) (g.symm z)
  rfl

theorem doubling : matching oneBasis (twice 1) 2 = 4 ∧
    twice.symm.dualMap (matching oneBasis 1) 2 = 1 ∧
    (matching oneBasis).toLinearMap.comp twice.toLinearMap ≠
      twice.symm.dualMap.toLinearMap.comp (matching oneBasis).toLinearMap := by
  have f : twice 1 = 2 := by change 2 * (1 : ℝ) = 2; rw [mul_one]
  have first := countTwice oneBasis () 2 2
  rw [workshops.1, smul_eq_mul, mul_one] at first
  have left : matching oneBasis (twice 1) 2 = 4 := by rw [f, first]; norm_num
  have right : twice.symm.dualMap (matching oneBasis 1) 2 = 1 := by
    rw [LinearEquiv.dualMap_apply, ← f, twice.symm_apply_apply]
    exact workshops.2.2.1
  refine ⟨left, right, fun h => ?_⟩
  have clash : matching oneBasis (twice 1) 2 = twice.symm.dualMap (matching oneBasis 1) 2 :=
    LinearMap.congr_fun (LinearMap.congr_fun h 1) 2
  rw [left, right] at clash
  norm_num at clash

section Rail
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The printed bracket is linear in its first slot. -/
def ruler (y : E) : Dual ℝ E where
  toFun x := inner ℝ y x
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := inner_smul_right _ _ _

theorem projection (P : E →ₗ[ℝ] E) (h : ∀ a b, inner ℝ b (P a) = inner ℝ (P b) a)
    (x y : E) :
    P.dualMap (ruler y) = ruler (P y) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) = Dual.eval ℝ E (P x) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) (ruler y) = inner ℝ y (P x) := by
  have single : P.dualMap (ruler y) = ruler (P y) := LinearMap.ext fun a => h a y
  have both : P.dualMap.dualMap (Dual.eval ℝ E x) = Dual.eval ℝ E (P x) :=
    LinearMap.congr_fun (square P).symm x
  exact ⟨single, both, LinearMap.congr_fun both (ruler y)⟩

theorem fromRail (P : E →ₗ[ℝ] E) (S : Submodule ℝ E)
    (lands : ∀ a, P a ∈ S) (perp : ∀ a, ∀ b ∈ S, inner ℝ b (a - P a) = 0)
    (x y : E) :
    P.dualMap (ruler y) = ruler (P y) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) = Dual.eval ℝ E (P x) ∧
    P.dualMap.dualMap (Dual.eval ℝ E x) (ruler y) = inner ℝ y (P x) :=
  projection P (fun a b => (Arche.Rail.adjoint ℝ P S lands perp a b).2.2) x y
end Rail
end Arche.Bidual
