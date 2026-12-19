import Arche.Lessons.Category.Factorisations
import Arche.Lessons.Category.Subobjects

/-!
Certificates for the atoms of ticket 519. In Lean, `f ≫ g` is the prose `g ∘ f`. An image of `f` is a least
subobject through which `f` factors. Mathlib's `IsImage`, `HasImage` and factorisation structures are
not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ImagesInCategories

open CategoryTheory IsomorphismRules SubobjectMeets Subobjects Factorisations Function

universe u v w

attribute [local instance] Monic.setoid

section General
variable {C : Type u} [Category.{v} C] {X Y : C}

/-- cat.subobjects.image. `Below f m` says that `f = m ∘ e` for some arrow `e`. -/
structure IsImage (f : X ⟶ Y) (I : Monic Y) : Prop where
  factors : Below f I.arrow
  least : ∀ J : Monic Y, Below f J.arrow → I.Le J

/-- cat.subobjects.image, the example. A monic arrow is its own image. -/
theorem monicIsImage (f : X ⟶ Y) (hf : Mono f) : IsImage f ⟨X, f, hf⟩ :=
  ⟨⟨𝟙 X, Category.id_comp f⟩, fun _ h => h⟩

/-! ### Uniqueness -/

/-- cat.subobjects.image-unique.proof, part 1 (first-factor). -/
theorem firstUnique {f : X ⟶ Y} {I : Monic Y} (h : IsImage f I) :
    ∃ e : X ⟶ I.source, e ≫ I.arrow = f ∧ ∀ e' : X ⟶ I.source, e' ≫ I.arrow = f → e' = e := by
  obtain ⟨e, he⟩ := h.factors
  exact ⟨e, he, fun e' he' => I.mono.right_cancellation _ _ (he'.trans he.symm)⟩

/-- cat.subobjects.image-unique.proof, part 2 (comparison). -/
theorem comparison {f : X ⟶ Y} {I : Monic Y} (h : IsImage f I) (J : Monic Y) (e' : X ⟶ J.source)
    (he' : e' ≫ J.arrow = f) :
    ∃ u : I.source ⟶ J.source, u ≫ J.arrow = I.arrow ∧
      (∀ w : I.source ⟶ J.source, w ≫ J.arrow = I.arrow → w = u) ∧ Mono u ∧
      ∀ e : X ⟶ I.source, e ≫ I.arrow = f → e ≫ u = e' := by
  obtain ⟨u, hu⟩ := h.least J ⟨e', he'⟩
  obtain ⟨monic, only⟩ := comparing I J u hu
  refine ⟨u, hu, only, monic, fun e he => J.mono.right_cancellation _ _ ?_⟩
  calc
    (e ≫ u) ≫ J.arrow = e ≫ (u ≫ J.arrow) := Category.assoc _ _ _
    _ = e ≫ I.arrow := by rw [hu]
    _ = f := he
    _ = e' ≫ J.arrow := he'.symm

/-- cat.subobjects.image-unique.proof, part 3 (two-images). -/
theorem imageIff {f : X ⟶ Y} {I : Monic Y} (h : IsImage f I) (J : Monic Y) : IsImage f J ↔ J ≈ I := by
  constructor
  · intro hJ
    exact ⟨hJ.least I h.factors, h.least J hJ.factors⟩
  · rintro ⟨below, ⟨u, hu⟩⟩
    obtain ⟨e, he⟩ := h.factors
    refine ⟨⟨e ≫ u, ?_⟩, fun J' hJ' => below.trans (h.least J' hJ')⟩
    calc
      (e ≫ u) ≫ J.arrow = e ≫ (u ≫ J.arrow) := Category.assoc _ _ _
      _ = e ≫ I.arrow := by rw [hu]
      _ = f := he

/-- cat.subobjects.image-unique, parts 1 to 3. -/
theorem imageUnique {f : X ⟶ Y} {I : Monic Y} (h : IsImage f I) :
    (∃ e : X ⟶ I.source, e ≫ I.arrow = f ∧ ∀ e' : X ⟶ I.source, e' ≫ I.arrow = f → e' = e) ∧
    (∀ (J : Monic Y) (e' : X ⟶ J.source), e' ≫ J.arrow = f →
      ∃ u : I.source ⟶ J.source, u ≫ J.arrow = I.arrow ∧
        (∀ w : I.source ⟶ J.source, w ≫ J.arrow = I.arrow → w = u) ∧ Mono u ∧
        ∀ e : X ⟶ I.source, e ≫ I.arrow = f → e ≫ u = e') ∧
    ∀ J : Monic Y, (IsImage f J ↔ J ≈ I) ∧
      (IsImage f J → ∃ u : I.source ⟶ J.source, u ≫ J.arrow = I.arrow ∧ IsIso u ∧
        ∀ w : I.source ⟶ J.source, w ≫ J.arrow = I.arrow → w = u) := by
  refine ⟨firstUnique h, comparison h, fun J => ⟨imageIff h J, fun hJ => ?_⟩⟩
  obtain ⟨u, iso, hu⟩ := (equivalentIff I J).1.mp (Setoid.symm ((imageIff h J).mp hJ))
  exact ⟨u, hu, iso, (comparing I J u hu).2⟩

end General

/-! ### The first arrow need not be epic -/

section OneZero
attribute [local instance] oneZero

/-- cat.subobjects.image, the last paragraph. The arrow `f` is `zero`. -/
theorem zeroImage : IsImage zero (whole PUnit.unit) ∧
    (∀ e : PUnit.unit ⟶ PUnit.unit, e ≫ (whole PUnit.unit).arrow = zero → e = zero ∧ ¬ Epi e) := by
  refine ⟨⟨⟨zero, Category.comp_id _⟩, fun J _ => ?_⟩, fun e he => ?_⟩
  · -- The only monic arrow is the identity.
    obtain ⟨⟨⟩, m, hm⟩ := J
    have : m = 𝟙 PUnit.unit := (twoArrows m).resolve_right fun k => zeroNotMonic (k ▸ hm)
    subst this
    exact ⟨𝟙 _, Category.comp_id _⟩
  · have : e = zero := (Category.comp_id e).symm.trans he
    exact ⟨this, this ▸ zeroNotEpic⟩

end OneZero

/-- cat.subobjects.image, the example and the last paragraph. -/
theorem imageCases :
    (∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y) (hf : Mono f), IsImage f ⟨X, f, hf⟩) ∧
    letI : Category.{0} PUnit.{1} := oneZero
    zero ≫ zero = zero ∧ zero ≠ 𝟙 PUnit.unit ∧ IsImage zero (whole PUnit.unit) ∧
    (∀ e : PUnit.unit ⟶ PUnit.unit, e ≫ (whole PUnit.unit).arrow = zero → e = zero ∧ ¬ Epi e) ∧
    ∀ (I : PUnit.{1}) (e : PUnit.unit ⟶ I) (m : I ⟶ PUnit.unit), ¬ EpiMono zero e m :=
  ⟨fun _ _ _ _ f hf => monicIsImage f hf, zeroTwice, zeroNeOne, zeroImage.1, zeroImage.2,
    zeroNoFactorisation⟩

/-! ### Images of functions -/

section Sets

/-- cat.subobjects.image-of-function.proof, part 1 (least). Each value `y` of `f` has exactly one
preimage `u(y)` under `m'`. -/
theorem usualImage {X Y : Type u} (f : X ⟶ Y) : IsImage f (subset (Set.range f)) := by
  constructor
  · exact ⟨TypeCat.ofHom fun x => ⟨f x, x, rfl⟩, TypeCat.homEquiv.injective (funext fun _ => rfl)⟩
  · rintro J ⟨e', he'⟩
    have injective := (Cancellation.monoSet J.arrow).mp J.mono
    have one (y : ↥(Set.range f)) : ∃! i, J.arrow i = y.1 := by
      obtain ⟨_, x, rfl⟩ := y
      have value : J.arrow (e' x) = f x := types_congr_hom he' x
      exact ⟨e' x, value, fun i hi => injective (hi.trans value.symm)⟩
    choose u hu _ using one
    exact ⟨TypeCat.ofHom u, TypeCat.homEquiv.injective (funext hu)⟩

/-- cat.subobjects.image-of-function.proof, part 2 (any-image). -/
theorem anyImage {X Y : Type u} (f : X ⟶ Y) (I : Monic Y) (h : IsImage f I) :
    Set.range I.arrow = Set.range f ∧
    ∃ b : I.source → ↥(Set.range f), Bijective b ∧ ∀ i, (b i).1 = I.arrow i := by
  have same : Set.range I.arrow = Set.range f :=
    ((sameClass _ _).mp ((imageIff (usualImage f) I).mp h)).trans (imageOfSubset _)
  refine ⟨same, fun i => ⟨I.arrow i, same ▸ ⟨i, rfl⟩⟩, ⟨fun i j hij => ?_, ?_⟩, fun _ => rfl⟩
  · exact (Cancellation.monoSet I.arrow).mp I.mono (congrArg Subtype.val hij)
  · rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ : y ∈ Set.range I.arrow := by rw [same]; exact hy
    exact ⟨i, Subtype.ext hi⟩

/-- cat.subobjects.image-of-function.proof, part 3 (way-back). -/
theorem wayBack {X Y : Type u} (f : X ⟶ Y) (J : Monic Y) (e' : X ⟶ J.source)
    (he' : e' ≫ J.arrow = f) :
    J.Le (subset (Set.range f)) ↔ Set.range J.arrow = Set.range f := by
  have other : Set.range f ⊆ Set.range J.arrow := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e' x, types_congr_hom he' x⟩
  have smaller : J.Le (subset (Set.range f)) ↔ Set.range J.arrow ⊆ Set.range f :=
    (compare J _).trans (by rw [imageOfSubset]; rfl)
  exact smaller.trans ⟨fun h => Set.Subset.antisymm h other, fun h => h.subset⟩

/-- The set {0, 1}. -/
abbrev Pair : Type := ↥({0, 1} : Set ℕ)

/-- The function from {0} to {0, 1} with value 0. -/
def atZero : (↥({0} : Set ℕ)) → Pair := fun _ => ⟨0, Or.inl rfl⟩

/-- The element 1 of {0, 1} is not a value. -/
theorem oneMissed : (⟨1, Or.inr rfl⟩ : Pair) ∉ Set.range atZero := fun ⟨_, h⟩ =>
  (by decide : (0 : ℕ) ≠ 1) (congrArg Subtype.val h)

/-- The example at the end of part 3. -/
theorem noWayBackExample :
    Below (TypeCat.ofHom atZero) (whole Pair).arrow ∧
    ¬ (whole Pair).Le (subset (Set.range (TypeCat.ofHom atZero))) := by
  refine ⟨⟨TypeCat.ofHom atZero, Category.comp_id _⟩, fun h => ?_⟩
  have same := (wayBack (TypeCat.ofHom atZero) (whole Pair) (TypeCat.ofHom atZero)
    (Category.comp_id _)).mp h
  have reached : (⟨1, Or.inr rfl⟩ : Pair) ∈ Set.range (whole Pair).arrow := ⟨_, rfl⟩
  rw [same] at reached
  exact oneMissed reached

/-- cat.subobjects.image-of-function, parts 1 to 3 and the example. The set `X` may be empty. -/
theorem imageOfFunction :
    (∀ {X Y : Type u} (f : X ⟶ Y),
      IsImage f (subset (Set.range f)) ∧
      (∀ I : Monic Y, IsImage f I → Set.range I.arrow = Set.range f ∧
        ∃ b : I.source → ↥(Set.range f), Bijective b ∧ ∀ i, (b i).1 = I.arrow i) ∧
      ∀ (J : Monic Y) (e' : X ⟶ J.source), e' ≫ J.arrow = f →
        ((∃ v : J.source ⟶ ↥(Set.range f), v ≫ (subset (Set.range f)).arrow = J.arrow) ↔
          Set.range J.arrow = Set.range f)) ∧
    Below (TypeCat.ofHom atZero) (whole Pair).arrow ∧
    ¬ (whole Pair).Le (subset (Set.range (TypeCat.ofHom atZero))) :=
  ⟨fun f => ⟨usualImage f, anyImage f, wayBack f⟩, noWayBackExample⟩

/-- x.cat.subobjects.way-back.solution, both steps and the last paragraph, for functions between sets
in independent universes. -/
theorem wayBackSolution :
    (∀ v : Pair → ↥(Set.range atZero), (v ⟨1, Or.inr rfl⟩).1 = ⟨0, Or.inl rfl⟩ ∧
      ¬ ∀ i, (v i).1 = i) ∧
    ∀ {X : Type u} {Y : Type v} {I : Type w} (f : X → Y) (e : X → I) (m : I → Y), Injective m →
      (∀ x, f x = m (e x)) →
      ((∃ v : I → ↥(Set.range f), ∀ i, (v i).1 = m i) ↔ Set.range m ⊆ Set.range f) ∧
      (Set.range m ⊆ Set.range f ↔ Set.range m = Set.range f) ∧
      (Set.range m = Set.range f ↔ Surjective e) := by
  constructor
  · intro v
    have zero : (v ⟨1, Or.inr rfl⟩).1 = ⟨0, Or.inl rfl⟩ := by
      obtain ⟨_, h⟩ := (v ⟨1, Or.inr rfl⟩).2
      exact h.symm
    refine ⟨zero, fun h => ?_⟩
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Subtype.val (zero.symm.trans (h ⟨1, Or.inr rfl⟩)))
  · intro X Y I f e m injective factor
    have other : Set.range f ⊆ Set.range m := by
      rintro _ ⟨x, rfl⟩
      exact ⟨e x, (factor x).symm⟩
    refine ⟨⟨?_, ?_⟩, ⟨fun h => Set.Subset.antisymm h other, fun h => h.subset⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨v, hv⟩ _ ⟨i, rfl⟩
      exact hv i ▸ (v i).2
    · intro h
      exact ⟨fun i => ⟨m i, h ⟨i, rfl⟩⟩, fun _ => rfl⟩
    · intro same i
      obtain ⟨x, hx⟩ : m i ∈ Set.range f := same ▸ ⟨i, rfl⟩
      exact ⟨x, injective ((factor x).symm.trans hx)⟩
    · intro onto
      refine Set.Subset.antisymm ?_ other
      rintro _ ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := onto i
      exact ⟨x, factor x⟩

end Sets

/-! ### An arrow without an image -/

section Witness
open ConcreteCategories

/-- The three objects. -/
inductive Ob | X | A | Y

/-- Their sets: `p` and `q` are `false` and `true`, then {0, 1} and {0, 1, 2}. -/
def Ob.set : Ob → Type
  | X => Bool
  | A => Fin 2
  | Y => Fin 3

/-- The function `m` of the witness. -/
def mFun : Fin 2 → Fin 3 := fun a => if a = 0 then 0 else 1

/-- The function `n` of the witness. -/
def nFun : Fin 2 → Fin 3 := fun a => if a = 0 then 0 else 2

/-- The eight functions: three identities, then `t`, `e`, `m`, `n` and `f`. -/
def Listed : ∀ P Q : Ob, (P.set → Q.set) → Prop
  | .X, .X => fun g => g = (fun x => x) ∨ g = Bool.not
  | .A, .A => fun g => g = fun x => x
  | .Y, .Y => fun g => g = fun x => x
  | .X, .A => fun g => g = fun _ => (0 : Fin 2)
  | .X, .Y => fun g => g = fun _ => (0 : Fin 3)
  | .A, .Y => fun g => g = mFun ∨ g = nFun
  | .A, .X => fun _ => False
  | .Y, .X => fun _ => False
  | .Y, .A => fun _ => False

/-- cat.subobjects.always-has-image.witness, step 1 (category). The composites, one pair at a time. -/
theorem listed : IsConcrete Ob.set Listed where
  one P := by
    cases P
    · exact Or.inl rfl
    · exact (rfl : (fun x : Fin 2 => x) = fun x => x)
    · exact (rfl : (fun x : Fin 3 => x) = fun x => x)
  comp P Q R g h hg hh := by
    cases P <;> cases Q <;> try exact hg.elim
    · -- First the identity of X or t.
      cases R
      · rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (funext Bool.not_not)
      · cases hh
        exact (rfl : (fun _ : Bool => (0 : Fin 2)) = fun _ => 0)
      · cases hh
        exact (rfl : (fun _ : Bool => (0 : Fin 3)) = fun _ => 0)
    · -- First e.
      cases hg
      cases R
      · exact hh.elim
      · cases hh
        exact (rfl : (fun _ : Bool => (0 : Fin 2)) = fun _ => 0)
      · rcases hh with rfl | rfl
        · exact (rfl : (fun _ : Bool => mFun 0) = fun _ => 0)
        · exact (rfl : (fun _ : Bool => nFun 0) = fun _ => 0)
    · -- First f.
      cases hg
      cases R
      · exact hh.elim
      · exact hh.elim
      · cases hh
        exact (rfl : (fun _ : Bool => (0 : Fin 3)) = fun _ => 0)
    · -- First the identity of A.
      cases hg
      cases R
      · exact hh.elim
      · exact hh
      · exact hh
    · -- First m or n.
      cases R
      · exact hh.elim
      · exact hh.elim
      · cases hh
        exact hg
    · -- First the identity of Y.
      cases hg
      cases R
      · exact hh.elim
      · exact hh.elim
      · exact hh

/-- The category with these eight arrows. -/
@[reducible] def eight : Category.{0} Ob := (cat listed).toCategory

attribute [local instance] eight

/-- An arrow with its underlying function. -/
abbrev arrow {P Q : Ob} (g : P.set → Q.set) (h : Listed P Q g) : P ⟶ Q :=
  (⟨g, h⟩ : Arrow Listed P Q)

def tArrow : Ob.X ⟶ Ob.X := arrow (P := .X) (Q := .X) Bool.not (Or.inr rfl)
def eArrow : Ob.X ⟶ Ob.A := arrow (P := .X) (Q := .A) (fun _ => (0 : Fin 2)) rfl
def mArrow : Ob.A ⟶ Ob.Y := arrow (P := .A) (Q := .Y) mFun (Or.inl rfl)
def nArrow : Ob.A ⟶ Ob.Y := arrow (P := .A) (Q := .Y) nFun (Or.inr rfl)
def fArrow : Ob.X ⟶ Ob.Y := arrow (P := .X) (Q := .Y) (fun _ => (0 : Fin 3)) rfl

/-- The arrows of this category are functions. -/
@[reducible] def underlying : Functions.{0, 0, 0} Ob where
  carrier := Ob.set
  fn f := Arrow.fn f
  ext _ _ h := Arrow.eq h
  one _ _ := rfl
  comp _ _ _ := rfl

/-- The list of arrows, by source and target. -/
theorem allArrows :
    (∀ g : Ob.X ⟶ Ob.X, g = 𝟙 Ob.X ∨ g = tArrow) ∧ (∀ g : Ob.A ⟶ Ob.A, g = 𝟙 Ob.A) ∧
    (∀ g : Ob.Y ⟶ Ob.Y, g = 𝟙 Ob.Y) ∧ (∀ g : Ob.X ⟶ Ob.A, g = eArrow) ∧
    (∀ g : Ob.X ⟶ Ob.Y, g = fArrow) ∧ (∀ g : Ob.A ⟶ Ob.Y, g = mArrow ∨ g = nArrow) ∧
    IsEmpty (Ob.A ⟶ Ob.X) ∧ IsEmpty (Ob.Y ⟶ Ob.X) ∧ IsEmpty (Ob.Y ⟶ Ob.A) := by
  have same {P Q : Ob} (g h : P ⟶ Q) (e : Arrow.fn g = Arrow.fn h) : g = h :=
    Arrow.eq fun x => congrFun e x
  exact ⟨fun g => (Arrow.adm g).imp (same _ _) (same _ _), fun g => same _ _ (Arrow.adm g),
    fun g => same _ _ (Arrow.adm g), fun g => same _ _ (Arrow.adm g),
    fun g => same _ _ (Arrow.adm g), fun g => (Arrow.adm g).imp (same _ _) (same _ _),
    ⟨fun g => Arrow.adm g⟩, ⟨fun g => Arrow.adm g⟩, ⟨fun g => Arrow.adm g⟩⟩

/-- Step 1, the composites of two arrows that are not identity arrows. -/
theorem composites : tArrow ≫ tArrow = 𝟙 Ob.X ∧ tArrow ≫ eArrow = eArrow ∧
    tArrow ≫ fArrow = fArrow ∧ eArrow ≫ mArrow = fArrow ∧ eArrow ≫ nArrow = fArrow :=
  ⟨Arrow.eq fun x => Bool.not_not x, Arrow.eq fun _ => rfl, Arrow.eq fun _ => rfl,
    Arrow.eq fun _ => rfl, Arrow.eq fun _ => rfl⟩

theorem tNeOne : tArrow ≠ 𝟙 Ob.X := fun h =>
  Bool.noConfusion (congrFun (congrArg Arrow.fn h) false : true = false)

theorem mNeN : mArrow ≠ nArrow := fun h =>
  (by decide : (1 : Fin 3) ≠ 2) (congrFun (congrArg Arrow.fn h) (1 : Fin 2))

/-- Step 2 (subobjects). -/
theorem monics : Mono mArrow ∧ Mono nArrow ∧ ¬ Mono fArrow := by
  refine ⟨FunctionCategories.monicOfInjective underlying _ ?_,
    FunctionCategories.monicOfInjective underlying _ ?_, fun h => ?_⟩
  · exact (by decide : Injective mFun)
  · exact (by decide : Injective nFun)
  · exact tNeOne (h.right_cancellation _ _ (composites.2.2.1.trans (Category.id_comp _).symm))

/-- The subobjects `(A, m)` and `(A, n)`. -/
def mSub : Monic Ob.Y := ⟨Ob.A, mArrow, monics.1⟩
def nSub : Monic Ob.Y := ⟨Ob.A, nArrow, monics.2.1⟩

/-- Step 2. There are three subobjects of `Y`, and `f` factors through each. -/
theorem threeSubobjects : (∀ J : Monic Ob.Y, J = whole Ob.Y ∨ J = mSub ∨ J = nSub) ∧
    Below fArrow (whole Ob.Y).arrow ∧ Below fArrow mSub.arrow ∧ Below fArrow nSub.arrow := by
  refine ⟨?_, ⟨fArrow, Category.comp_id _⟩, ⟨eArrow, composites.2.2.2.1⟩,
    ⟨eArrow, composites.2.2.2.2⟩⟩
  rintro ⟨S, s, hs⟩
  cases S
  · obtain rfl := allArrows.2.2.2.2.1 s
    exact (monics.2.2 hs).elim
  · rcases allArrows.2.2.2.2.2.1 s with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · obtain rfl := allArrows.2.2.1 s
    exact Or.inl rfl

/-- Step 3 (no-least). The only arrow from `A` to `A` is the identity arrow. -/
theorem noLeast : ¬ mSub.Le nSub ∧ ¬ nSub.Le mSub ∧ ¬ (whole Ob.Y).Le mSub := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨(h : Ob.A ⟶ Ob.A), (hh : h ≫ nArrow = mArrow)⟩
    obtain rfl := allArrows.2.1 h
    exact mNeN (hh.symm.trans (Category.id_comp nArrow))
  · rintro ⟨(h : Ob.A ⟶ Ob.A), (hh : h ≫ mArrow = nArrow)⟩
    obtain rfl := allArrows.2.1 h
    exact mNeN ((Category.id_comp mArrow).symm.trans hh)
  · rintro ⟨h, _⟩
    exact allArrows.2.2.2.2.2.2.2.2.false h

/-- Step 3, the conclusion. -/
theorem noImage (I : Monic Ob.Y) : ¬ IsImage fArrow I := by
  intro h
  obtain ⟨three, _, throughM, throughN⟩ := threeSubobjects
  rcases three I with rfl | rfl | rfl
  · exact noLeast.2.2 (h.least mSub throughM)
  · exact noLeast.1 (h.least nSub throughN)
  · exact noLeast.2.1 (h.least mSub throughM)

/-- The closing remark. The usual image of `f` is {0}, and it lies inside the images of `m` and `n`. -/
theorem usualImageMissing : Set.range (Arrow.fn fArrow) = {(0 : Fin 3)} ∧
    (0 : Fin 3) ∈ Set.range mFun ∧ (0 : Fin 3) ∈ Set.range nFun := by
  refine ⟨Set.ext fun y => ⟨?_, ?_⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨false, rfl⟩

end Witness

/-- cat.subobjects.always-has-image.witness, steps 1 to 3. The last clause refutes
cat.subobjects.always-has-image. -/
theorem arrowWithoutImage :
    letI : Category.{0} Ob := eight
    (tArrow ≫ tArrow = 𝟙 Ob.X ∧ tArrow ≫ eArrow = eArrow ∧ tArrow ≫ fArrow = fArrow ∧
      eArrow ≫ mArrow = fArrow ∧ eArrow ≫ nArrow = fArrow) ∧
    (¬ Mono fArrow ∧ (∀ J : Monic Ob.Y, J = whole Ob.Y ∨ J = mSub ∨ J = nSub) ∧
      Below fArrow (whole Ob.Y).arrow ∧ Below fArrow mSub.arrow ∧ Below fArrow nSub.arrow) ∧
    (¬ mSub.Le nSub ∧ ¬ nSub.Le mSub ∧ ¬ (whole Ob.Y).Le mSub) ∧
    (∀ I : Monic Ob.Y, ¬ IsImage fArrow I) ∧
    ¬ ∀ (C : Type) [Category.{0} C] (X Y : C) (f : X ⟶ Y), ∃ I : Monic Y, IsImage f I := by
  let _ := eight
  refine ⟨composites, ⟨monics.2.2, threeSubobjects⟩, noLeast, noImage, fun claim => ?_⟩
  obtain ⟨I, h⟩ := claim Ob _ _ fArrow
  exact noImage I h

end Arche.Lessons.Category.ImagesInCategories
