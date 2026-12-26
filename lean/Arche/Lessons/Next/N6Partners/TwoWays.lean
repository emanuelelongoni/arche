import Arche.Lessons.Next.N6Partners.Networks
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Torsion

/-!
Freyd's theorem for the functor "strangers", and two inclusions for which a hypothesis fails: the
abelian groups in which every element has finite order, and the finite groups.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.TwoWays

open CategoryTheory Limits Networks

universe u

/-! ### Part (a) -/

section Strangers

variable {J : Type u} [Category.{u} J]

/-- Step 1. The families of people, one from each network, that respect the arrows of the diagram.
Two families know each other if they do so at each place. -/
def families (F : J ⥤ Net.{u}) : Net.{u} where
  people := {x : ∀ j, (F.obj j).people // ∀ {j k} (e : j ⟶ k), (F.map e).toFun (x j) = x k}
  knows x y := ∀ j, (F.obj j).knows (x.1 j) (y.1 j)
  refl _ j := (F.obj j).refl _
  symm h j := (F.obj j).symm (h j)

def familiesCone (F : J ⥤ Net.{u}) : Cone F where
  pt := families F
  π :=
    { app := fun j => ⟨fun x => x.1 j, fun h => h j⟩
      naturality := fun _ _ e => hom_ext fun x => (x.2 e).symm }

/-- Step 1. The families are a limit of the diagram. -/
def familiesLimit (F : J ⥤ Net.{u}) : IsLimit (familiesCone F) where
  lift c := ⟨fun x => ⟨fun j => (c.π.app j).toFun x, fun e =>
    congrFun (congrArg Net.Hom.toFun (c.w e)) x⟩, fun h j => (c.π.app j).keeps h⟩
  fac _ _ := rfl
  uniq _ _ hm := hom_ext fun x => Subtype.ext <| funext fun j =>
    congrFun (congrArg Net.Hom.toFun (hm j)) x

/-- Step 1. If all networks consist of strangers, two families know each other only if they are equal:
the network of the families is `D` of the limit of the sets. -/
noncomputable def strangersIso (S : J ⥤ Type u) :
    D.mapCone (Types.limitCone.{u, u} S) ≅ familiesCone (S ⋙ D) :=
  Cone.ext
    { hom := ⟨fun x => ⟨fun j => x.1 j, fun e => x.2 e⟩, fun {x y} h j => by
        obtain rfl : x = y := h
        exact rfl⟩
      inv := ⟨fun x => ⟨fun j => x.1 j, fun e => x.2 e⟩, fun {_ _} h =>
        Subtype.ext (funext fun j => h j)⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
    fun _ => rfl

/-- Step 1. `D` keeps all small limits. -/
theorem strangers_keep : PreservesLimitsOfSize.{u, u} D.{u} :=
  ⟨fun {_} _ => ⟨fun {S} => preservesLimit_of_preserves_limit_cone (Types.limitConeIsLimit.{u, u} S)
    ((familiesLimit (S ⋙ D)).ofIsoLimit (strangersIso S).symm)⟩⟩

end Strangers

/-- Step 2. An equivalence relation is allowed if any two who know each other are equivalent. -/
def Allowed (X : Net.{u}) (e : Setoid X.people) : Prop := ∀ x y, X.knows x y → e x y

/-- Step 2. The map to the classes of an allowed relation. -/
def toClasses {X : Net.{u}} {e : Setoid X.people} (he : Allowed X e) : X ⟶ D.obj (Quotient e) :=
  ⟨Quotient.mk e, fun {x y} h => Quotient.sound (he x y h)⟩

/-- Step 2. The relation `f x = f y` is allowed. -/
theorem kernel_allowed {X : Net.{u}} {S : Type u} (f : X ⟶ D.obj S) :
    Allowed X (Setoid.ker f.toFun) := fun _ _ h => f.keeps h

/-- An arrow that is constant on the classes of an allowed relation passes through the classes. -/
theorem passes {X : Net.{u}} {S : Type u} (f : X ⟶ D.obj S) {e : Setoid X.people} (he : Allowed X e)
    (small : ∀ x y, e x y → f.toFun x = f.toFun y) :
    ∃ g : Quotient e ⟶ S, toClasses he ≫ D.map g = f :=
  ⟨↾fun c : Quotient e => Quotient.lift f.toFun small c, rfl⟩

/-- Step 2. The allowed relations give a set of candidates. -/
theorem strangers_candidates : SolutionSetCondition.{u} D.{u} := fun X =>
  ⟨{e : Setoid X.people // Allowed X e}, fun e => Quotient e.1, fun e => toClasses e.2, fun _ f =>
    ⟨⟨_, kernel_allowed f⟩, passes f (kernel_allowed f) fun _ _ h => h⟩⟩

/-- Step 2. By Freyd's theorem `D` has a left adjoint. -/
theorem strangers_right_adjoint : D.{u}.IsRightAdjoint :=
  have := strangers_keep.{u}
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition D.{u} strangers_candidates

/-- Step 3. The intersection of all allowed relations. -/
def least (X : Net.{u}) : Setoid X.people := sInf {e | Allowed X e}

/-- Step 3. The intersection is allowed. -/
theorem least_allowed (X : Net.{u}) : Allowed X (least X) := fun x y h _ he => he x y h

/-- Step 3. Each arrow from `X` to strangers passes through `X / e₀` in exactly one way. -/
theorem least_universal (X : Net.{u}) (S : Type u) (f : X ⟶ D.obj S) :
    ∃! g : Quotient (least X) ⟶ S, toClasses (least_allowed X) ≫ D.map g = f := by
  obtain ⟨g, hg⟩ := passes f (least_allowed X) fun x y h => h _ (kernel_allowed f)
  refine ⟨g, hg, fun g' hg' => ?_⟩
  ext c
  induction c using Quotient.ind with
  | _ x => exact congrFun (congrArg Net.Hom.toFun (hg'.trans hg.symm)) x

/-! ### Part (b) -/

/-- The abelian groups in which every element has finite order. -/
abbrev FiniteOrder : ObjectProperty AddCommGrpCat.{u} := fun A => ∀ a : A, IsOfFinAddOrder a

/-- The category `𝒯`. -/
abbrev T : Type (u + 1) := FiniteOrder.{u}.FullSubcategory

section Products

variable {ι : Type u} (A : ι → T.{u})

/-- Step 4. The elements of finite order of the product `P`. -/
abbrev P' : AddSubgroup (∀ i, (A i).obj) := AddCommGroup.torsion (∀ i, (A i).obj)

/-- Step 4. `P'` with the projections. -/
def torsionFan : Fan A :=
  Fan.mk (⟨.of (P' A), fun a => (AddSubmonoid.isOfFinAddOrder_coe (H := (P' A).toAddSubmonoid)).mp a.2⟩ : T)
    fun i => ObjectProperty.homMk (AddCommGrpCat.ofHom ((Pi.evalAddMonoidHom _ i).comp (P' A).subtype))

/-- Step 4. A homomorphism from a group in `𝒯` to `P` has its values in `P'`, and so `P'` is the product
in `𝒯`. -/
def torsionLimit : IsLimit (torsionFan A) :=
  Fan.IsLimit.mk _
    (fun s => ObjectProperty.homMk (AddCommGrpCat.ofHom
      ((AddMonoidHom.pi fun i => (s.proj i).hom.hom).codRestrict (P' A) fun a =>
        AddMonoidHom.isOfFinAddOrder (AddMonoidHom.pi fun i => (s.proj i).hom.hom) (s.pt.property a))))
    (fun _ _ => rfl)
    (fun s m hm => by
      ext a
      refine Subtype.ext (funext fun i => ?_)
      exact congrArg (fun f => f.hom.hom a) (hm i))

end Products

/-- Step 4. The groups `ℤ/n` for `n ≥ 1`. -/
def cyclic (n : ULift.{u} ℕ) : T.{u} :=
  ⟨.of (ULift.{u} (ZMod (n.down + 1))), fun a => isOfFinAddOrder_of_finite a⟩

/-- Step 4. The element `(1, 1, 1, …)`. -/
def ones : ∀ n, (cyclic.{u} n).obj := fun _ => ULift.up 1

/-- Step 4. The element `(1, 1, 1, …)` has infinite order. -/
theorem ones_infinite : ¬ IsOfFinAddOrder ones.{u} := by
  intro h
  obtain ⟨m, pos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  have at_m : m • (1 : ZMod (m + 1)) = 0 := congrArg ULift.down (congrFun hm ⟨m⟩)
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at at_m
  exact absurd (Nat.le_of_dvd pos at_m) (by omega)

/-- Step 4. The inclusion sends the product `P'` to a group that is not the product. -/
theorem not_product : ¬ Nonempty (IsLimit (FiniteOrder.{u}.ι.mapCone (torsionFan cyclic))) := by
  rintro ⟨lim⟩
  -- The product `P` with its projections would pass through `P'`.
  let c : Cone (Discrete.functor cyclic.{u} ⋙ FiniteOrder.ι) :=
    { pt := .of (∀ n, (cyclic.{u} n).obj)
      π := Discrete.natTrans fun n => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ n.as) }
  let v : P' cyclic.{u} := (lim.lift c).hom ones
  have same : v.1 = ones := funext fun n =>
    congrArg (fun f => f.hom ones) (lim.fac c ⟨n⟩)
  exact ones_infinite (same ▸ v.2)

theorem not_kept : ¬ PreservesLimitsOfSize.{u, u} FiniteOrder.{u}.ι := fun _ =>
  not_product ⟨isLimitOfPreserves _ (torsionLimit cyclic)⟩

/-- Step 4. The second condition holds: the quotients of `A` in `𝒯` are a set of candidates. -/
theorem torsion_candidates : SolutionSetCondition.{u} FiniteOrder.{u}.ι := fun A =>
  ⟨{K : AddSubgroup A // ∀ a : A ⧸ K, IsOfFinAddOrder a}, fun K => ⟨.of (A ⧸ K.1), K.2⟩,
    fun K => AddCommGrpCat.ofHom (QuotientAddGroup.mk' K.1), fun B h => by
      let k := QuotientAddGroup.kerLift h.hom
      refine ⟨⟨h.hom.ker, fun a => ?_⟩, ObjectProperty.homMk (AddCommGrpCat.ofHom k), ?_⟩
      · exact (QuotientAddGroup.kerLift_injective h.hom).isOfFinAddOrder_iff.mp (B.property (k a))
      · ext a
        rfl⟩

/-! ### Part (c) -/

/-- The group with two elements. -/
abbrev Z : FiniteGrp.{u} := .of (ULift.{u} (Multiplicative (ZMod 2)))

/-- The element of `Z` that is not the neutral one. -/
def z : Z.{u} := ULift.up (.ofAdd 1)

theorem one_or_z : ∀ a : Z.{u}, a = 1 ∨ a = z := by
  have two : ∀ b : Multiplicative (ZMod 2), b = 1 ∨ b = .ofAdd 1 := by decide
  exact fun a => (two a.down).imp (congrArg ULift.up) (congrArg ULift.up)

theorem z_ne : z.{u} ≠ 1 := fun h =>
  absurd (congrArg ULift.down h) (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)

/-- Step 5. There are two homomorphisms from this group to itself. -/
theorem two_homs : ∃ e f : Z.{u} ⟶ Z.{u}, e ≠ f ∧ ∀ g : Z.{u} ⟶ Z.{u}, g = e ∨ g = f := by
  have ext (g g' : Z.{u} ⟶ Z.{u}) (h : g z = g' z) : g = g' := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    rcases one_or_z a with rfl | rfl
    · exact (map_one g.hom.hom).trans (map_one g'.hom.hom).symm
    · exact h
  refine ⟨FiniteGrp.ofHom 1, 𝟙 _, fun h => z_ne ?_, fun g => ?_⟩
  · exact (congrArg (fun k : Z.{u} ⟶ Z.{u} => k z) h).symm
  · exact (one_or_z (g z)).imp (ext g _) (ext g _)

/-- Step 5. Infinitely many copies of the group with two elements have no product among the finite
groups. -/
theorem no_product (Q : Fan fun _ : ULift.{u} ℕ => Z.{u}) : ¬ Nonempty (IsLimit Q) := by
  rintro ⟨lim⟩
  have : Nontrivial (Z.{u} ⟶ Z.{u}) := by
    obtain ⟨e, f, ne, _⟩ := two_homs
    exact ⟨e, f, ne⟩
  -- The sequences of homomorphisms `Z → Z_n` correspond to homomorphisms `Z → Q`.
  have inj : Function.Injective fun s : ULift.{u} ℕ → (Z.{u} ⟶ Z.{u}) => Fan.IsLimit.lift lim s := by
    intro s t h
    funext n
    have := congrArg (fun f => f ≫ Q.proj n) h
    simpa only [Fan.IsLimit.fac] using this
  have : Finite (Z.{u} ⟶ Q.pt) :=
    Finite.of_injective (fun f => (f : Z.{u} → Q.pt)) fun _ _ h =>
      ConcreteCategory.hom_ext _ _ (congrFun h)
  exact (Finite.of_injective _ inj).false

theorem finite_incomplete : ¬ HasLimitsOfSize.{u, u} FiniteGrp.{u} := fun _ =>
  no_product (limit.cone _) ⟨limit.isLimit _⟩

/-- `x.cat.partners.two-ways.solution`. (a) `D` keeps all small limits and has a set of candidates for
each network, and so a left adjoint; the set that belongs to `X` is the set of classes of the least
equivalence relation in which any two who know each other are equivalent.
(b) `P'`, the elements of finite order of the product, is the product in `𝒯`; for the groups `ℤ/n` the
inclusion does not send it to a product; so the inclusion does not keep limits and has no left adjoint,
while the second condition of Freyd's theorem holds.
(c) The category of the finite groups does not have all small limits: infinitely many copies of the
group with two elements have no product. -/
theorem twoWays :
    (PreservesLimitsOfSize.{u, u} D.{u} ∧ SolutionSetCondition.{u} D.{u} ∧
      (∃ L : Net.{u} ⥤ Type u, Nonempty (L ⊣ D)) ∧
      ∀ X : Net.{u}, ∃ allowed : Allowed X (sInf {e | Allowed X e}), ∀ (S : Type u) (f : X ⟶ D.obj S),
        ∃! g : Quotient (sInf {e | Allowed X e}) ⟶ S, toClasses allowed ≫ D.map g = f) ∧
    ((∀ (ι : Type u) (A : ι → T.{u}), Nonempty (IsLimit (torsionFan A))) ∧
      HasProducts.{u} T.{u} ∧
      P' cyclic.{u} ≠ ⊤ ∧
      ¬ Nonempty (IsLimit (FiniteOrder.{u}.ι.mapCone (torsionFan cyclic))) ∧
      ¬ PreservesLimitsOfSize.{u, u} FiniteOrder.{u}.ι ∧
      SolutionSetCondition.{u} FiniteOrder.{u}.ι ∧
      ¬ ∃ L : AddCommGrpCat.{u} ⥤ T.{u}, Nonempty (L ⊣ FiniteOrder.ι)) ∧
    ((∀ Q : Fan fun _ : ULift.{u} ℕ => Z.{u}, ¬ Nonempty (IsLimit Q)) ∧
      ¬ HasLimitsOfSize.{u, u} FiniteGrp.{u}) := by
  refine ⟨⟨strangers_keep, strangers_candidates, ?_, fun X => ⟨least_allowed X, least_universal X⟩⟩,
    ⟨fun _ A => ⟨torsionLimit A⟩, ?_, fun h => ones_infinite ?_, not_product, not_kept,
      torsion_candidates, ?_⟩, no_product, finite_incomplete⟩
  · have := strangers_right_adjoint.{u}
    exact ⟨D.leftAdjoint, ⟨Adjunction.ofIsRightAdjoint D⟩⟩
  · exact hasProducts_of_limit_fans (fun A => torsionFan A) fun A => torsionLimit A
  · exact (h ▸ AddSubgroup.mem_top ones.{u} : ones ∈ P' cyclic)
  · rintro ⟨L, ⟨a⟩⟩
    exact not_kept a.rightAdjoint_preservesLimits

end Arche.Lessons.Next.N6Partners.TwoWays
