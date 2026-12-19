import Arche.Lessons.Category.Ferry
import Arche.Lessons.Category.GroupEpis
import Arche.Lessons.Category.Pushouts
import Arche.Lessons.Category.TruthValues

/-!
Categories without a subobject classifier, and quotient classifiers (issue 523). In Lean, `f ≫ g` is the
prose `g ∘ f`. Partially ordered sets, preorders, spaces, monoids, rings and groups are Mathlib's
categories, in any universe. Mathlib's balanced categories and its classifiers are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.NoClassifier

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules PullbackLaws SubobjectMeets
  TerminalObjects Classifiers Transposes FunctionCategories

attribute [local instance] Monic.setoid

universe v u

/-! ### cat.classifiers.none -/

/-- cat.classifiers.none.proof step 1. -/
theorem unbalanced {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) (m : Mono f) (e : Epi f)
    (no : ¬ IsIso f) : ¬ HasClassifier C := fun ⟨_, _, _, h⟩ => no ((balanced h).2.1 f m e)

/-- The identity from the set `{0, 1}` without relations to the set with `0 ≤ 1`, in any universe. -/
def flat : ULift.{u} Flat →o ULift.{u} (Fin 2) := ⟨fun x => ⟨flatten x.down⟩, fun _ _ h => flatten.monotone h⟩

theorem flatBijective : Function.Bijective flat.{u} :=
  ⟨fun _ _ h => ULift.ext (unbalancedFunctions.{0}.1.2.2.1 (congrArg ULift.down h)),
    fun y => (unbalancedFunctions.{0}.1.2.2.2 y.down).elim fun x hx => ⟨⟨x⟩, ULift.ext hx⟩⟩

/-- No monotone function is inverse to it. -/
theorem flatNoInverse (g : ULift.{u} (Fin 2) →o ULift.{u} Flat) (back : ∀ x, g (flat x) = x) : False := by
  let zero : ULift.{u} Flat := ⟨(0 : Fin 2)⟩
  let one : ULift.{u} Flat := ⟨(1 : Fin 2)⟩
  have below : flat zero ≤ flat one := show (0 : Fin 2) ≤ 1 by decide
  have related : zero ≤ one := by
    have h := g.monotone below
    rwa [back, back] at h
  have same : (0 : Fin 2) = 1 := show zero.down = one.down from related
  exact absurd same (by decide)

/-- The positive integers in the positive rational numbers, in any universe. -/
def lifted : ULift.{u} ℕ+ →* ULift.{u} PosRat where
  toFun n := ⟨positives.hom n.down⟩
  map_one' := ULift.ext (map_one positives.hom)
  map_mul' a b := ULift.ext (map_mul positives.hom a.down b.down)

theorem liftedEpic : Epi (MonCat.ofHom lifted.{u}) := by
  refine ⟨fun {M} a b h => MonCat.hom_ext (MonoidHom.ext fun x => ?_)⟩
  let down (k : MonCat.of (ULift.{u} PosRat) ⟶ M) : PosRat →* M :=
    k.hom.comp (MulEquiv.ulift (α := PosRat)).symm.toMonoidHom
  have same : down a = down b := unbalancedTests.{u}.2.2.2.1 _ _ fun n =>
    DFunLike.congr_fun (congrArg MonCat.Hom.hom h) (⟨n⟩ : ULift.{u} ℕ+)
  exact DFunLike.congr_fun same x.down

/-- The wrapping of the half-open interval, in any universe. -/
noncomputable def wrapped : TopCat.of (ULift.{u} (Set.Ico (0 : ℝ) 1)) ⟶ TopCat.of (ULift.{u} UnitCircle) :=
  TopCat.ofHom ⟨fun t => ⟨wrap t.down⟩, continuous_uliftUp.comp (wrap.hom.continuous.comp continuous_uliftDown)⟩

/-- An inverse would give one in the lowest universe. -/
theorem wrappedNotIso : ¬ IsIso wrapped.{u} := by
  intro iso
  obtain ⟨_, g, back, out⟩ := (criterion (ofConcrete TopCat.{u}) _).2.mp iso
  let k : TopCat.of UnitCircle ⟶ TopCat.of (Set.Ico (0 : ℝ) 1) := TopCat.ofHom
    ⟨fun z => (g.hom ⟨z⟩).down, continuous_uliftDown.comp (g.hom.continuous.comp continuous_uliftUp)⟩
  have one (t : Set.Ico (0 : ℝ) 1) : k.hom (wrap.hom t) = t := congrArg ULift.down (back ⟨t⟩)
  have two (z : UnitCircle) : wrap.hom (k.hom z) = z := congrArg ULift.down (out ⟨z⟩)
  exact wrapNotIso ((isIso_iff wrap).mpr
    ⟨k, TopCat.hom_ext (ContinuousMap.ext one), TopCat.hom_ext (ContinuousMap.ext two)⟩)

/-- cat.classifiers.none.proof step 2. -/
theorem ringTruth {One Ω : RingCat.{u}} (one : Terminal One) (tr : One ⟶ Ω) (x : Ω) : x = 0 := by
  have collapsed : (1 : One) = 0 := by
    let c : RingCat.of PUnit.{u + 1} ⟶ One := (one _).choose
    calc
      (1 : One) = c.hom 1 := (map_one c.hom).symm
      _ = c.hom 0 := rfl
      _ = 0 := map_zero c.hom
  have same : (1 : Ω) = 0 := by rw [← map_one tr.hom, collapsed, map_zero]
  calc
    x = 1 * x := (one_mul x).symm
    _ = 0 * x := by rw [same]
    _ = 0 := zero_mul x

/-- The inclusion of the integers in the rational numbers, in any universe. -/
def integers : ULift.{u} ℤ →+* ULift.{u} ℚ :=
  (ULift.ringEquiv (R := ℚ)).symm.toRingHom.comp ((Int.castRingHom ℚ).comp (ULift.ringEquiv (R := ℤ)).toRingHom)

theorem integers_value (n : ULift.{u} ℤ) : (integers n).down = (n.down : ℚ) := rfl

/-- cat.classifiers.none.proof step 3. -/
theorem noRings : ¬ HasClassifier RingCat.{u} := by
  rintro ⟨One, Ω, tr, h⟩
  have zero := ringTruth h.one tr
  have allEquivalent {X : RingCat.{u}} (r s : Monic X) : r ≈ s :=
    (equivalence h r s).mpr (ConcreteCategory.hom_ext _ _ fun x => (zero _).trans (zero _).symm)
  have inj : Function.Injective integers.{u} := fun a b e =>
    ULift.ext (Int.cast_injective (α := ℚ) (congrArg ULift.down e))
  let i : Monic (RingCat.of (ULift.{u} ℚ)) :=
    ⟨RingCat.of (ULift.{u} ℤ), RingCat.ofHom integers, monicOfInjective (ofConcrete RingCat.{u}) _ inj⟩
  obtain ⟨⟨f, hf⟩, _⟩ := allEquivalent (Subobjects.whole (RingCat.of (ULift.{u} ℚ))) i
  -- One half would be an integer.
  let half : ULift.{u} ℚ := ⟨1 / 2⟩
  have value : (((f.hom half).down : ℤ) : ℚ) = 1 / 2 :=
    congrArg ULift.down (DFunLike.congr_fun (congrArg RingCat.Hom.hom hf) half)
  have double : 2 * (f.hom half).down = 1 := by
    have : (2 : ℚ) * ((f.hom half).down : ℤ) = 1 := by rw [value]; norm_num
    exact_mod_cast this
  omega

section Orders

open ConcreteCategories ProductExamples EndsExamples

/-- A monotone function as an arrow of `Pos`. -/
def posArrow {A B : Pos.{u}} (f : A.1.carrier → B.1.carrier) (h : ∀ a b, A.1.rel a b → B.1.rel (f a) (f b)) :
    A ⟶ B := (⟨f, h⟩ : Arrow (Ob := Pos.{u}) (U := fun A => A.1.carrier)
      (fun P Q => StructuredCategories.Mono P.1.rel Q.1.rel) A B)

theorem posEq {A B : Pos.{u}} {f g : A ⟶ B} (h : ∀ x, posFn f x = posFn g x) : f = g := Arrow.eq h

/-- The ordered set `P`, without a relation between 0 and 1. -/
def apart : Pos.{u} := ⟨⟨ULift Bool, Eq, Eq.refl, fun _ _ _ => Eq.trans⟩, fun _ _ h _ => h⟩

/-- The ordered set `Q`, with `0 ≤ 1`. Here 0 is `false` and 1 is `true`. -/
def chain : Pos.{u} := ⟨⟨ULift Bool, fun a b => a.down = true → b.down = true, fun _ h => h,
  fun _ _ _ f g h => g (f h)⟩, fun _ _ f g => ULift.ext (Bool.eq_iff_iff.mpr ⟨f, g⟩)⟩

/-- The identity function from `P` to `Q`. -/
def same : apart.{u} ⟶ chain := posArrow (fun x => x) fun _ _ h k => h ▸ k

/-- cat.classifiers.none, the paragraph on ordered sets. -/
theorem ordersDirectly {One Ω : Pos.{u}} {tr : One ⟶ Ω} (h : Classifier tr) : False := by
  have mono : Mono same.{u} := ⟨fun a b e => posEq fun x => congrFun (congrArg posFn e) x⟩
  let s : Monic chain.{u} := ⟨apart, same, mono⟩
  -- The square commutes, and `s` reaches every element.
  have commutes : same ≫ h.of s = everywhere h.one tr apart := (inclusion h s s).mp s.refl
  have reach : h.of s = everywhere h.one tr chain := by
    refine posEq fun x => ?_
    rw [← everywhere_comp h.one tr same.{u}] at commutes
    exact congrFun (congrArg posFn commutes) x
  have whole : h.of (Subobjects.whole chain.{u}) = everywhere h.one tr chain := by
    have e := (inclusion h (Subobjects.whole chain.{u}) _).mp (Monic.refl _)
    exact (Category.id_comp _).symm.trans e
  -- So `P` would contain a copy of `Q`.
  obtain ⟨_, f, hf⟩ := (equivalence h s (Subobjects.whole chain.{u})).mpr (reach.trans whole.symm)
  have value (x : ULift.{u} Bool) : posFn f x = x := congrFun (congrArg posFn hf) x
  have related : posFn f (⟨false⟩ : ULift.{u} Bool) = posFn f (⟨true⟩ : ULift.{u} Bool) :=
    Arrow.adm (Ob := Pos.{u}) (U := fun A => A.1.carrier)
      (Adm := fun P Q => StructuredCategories.Mono P.1.rel Q.1.rel) f _ _ fun h => (Bool.noConfusion h)
  rw [value, value] at related
  exact Bool.noConfusion (congrArg ULift.down related)

end Orders

/-- cat.classifiers.none, both clauses, and the sentence that partially ordered sets and preordered sets
are Cartesian closed. `Pos` and `Pre` are the categories of cat.closed.examples. -/
theorem none :
    (¬ HasClassifier PartOrd.{u} ∧ ¬ HasClassifier Preord.{u} ∧ ¬ HasClassifier TopCat.{u} ∧
      ¬ HasClassifier MonCat.{u}) ∧ ¬ HasClassifier RingCat.{u} ∧
    (¬ HasClassifier ProductExamples.Pos.{u} ∧ CartesianClosed ProductExamples.Pos.{u} ∧
      CartesianClosed StructuredCategories.Pre.{u}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, noRings, fun ⟨_, _, _, h⟩ => ordersDirectly h,
    CartesianClosedLaws.examples.{0, u}.2.1.2, CartesianClosedLaws.examples.{0, u}.2.1.1⟩
  · refine unbalanced (PartOrd.ofHom flat) (monicOfInjective (ofConcrete PartOrd.{u}) _ flatBijective.1)
      (epicOfSurjective (ofConcrete PartOrd.{u}) _ flatBijective.2) fun iso => ?_
    obtain ⟨g, one, _⟩ := (isIso_iff _).mp iso
    exact flatNoInverse g.hom fun x => ConcreteCategory.congr_hom one x
  · refine unbalanced (Preord.ofHom flat) (monicOfInjective (ofConcrete Preord.{u}) _ flatBijective.1)
      (epicOfSurjective (ofConcrete Preord.{u}) _ flatBijective.2) fun iso => ?_
    obtain ⟨g, one, _⟩ := (isIso_iff _).mp iso
    exact flatNoInverse g.hom fun x => ConcreteCategory.congr_hom one x
  · refine unbalanced wrapped (monicOfInjective (ofConcrete TopCat.{u}) _ fun a b e =>
      ULift.ext (wrapBijective.1 (congrArg ULift.down e))) (epicOfSurjective (ofConcrete TopCat.{u}) _ fun z => ?_)
      wrappedNotIso
    obtain ⟨t, ht⟩ := wrapBijective.2 z.down
    exact ⟨⟨t⟩, ULift.ext ht⟩
  · refine unbalanced (MonCat.ofHom lifted) (monicOfInjective (ofConcrete MonCat.{u}) _ fun a b e =>
      ULift.ext (positivesInjective (congrArg ULift.down e))) liftedEpic fun iso => ?_
    obtain ⟨g, _, two⟩ := (isIso_iff _).mp iso
    -- One half is not a positive integer.
    refine epicNotSurjective.{0}.2.1 fun q => ⟨(g.hom ⟨q⟩).down, ?_⟩
    exact congrArg ULift.down (ConcreteCategory.congr_hom two (⟨q⟩ : ULift.{u} PosRat))

/-! ### cat.classifiers.groups -/

/-- The inclusion of a subgroup. -/
def incl {G : GrpCat.{u}} (S : Subgroup G) : GrpCat.of S ⟶ G := GrpCat.ofHom S.subtype

theorem inclMonic {G : GrpCat.{u}} (S : Subgroup G) : Mono (incl S) :=
  monicOfInjective (ofConcrete GrpCat.{u}) _ Subtype.val_injective

/-- cat.classifiers.groups.proof step 1. -/
theorem groupsBalanced {G H : GrpCat.{u}} (f : G ⟶ H) (m : Mono f) (e : Epi f) : IsIso f :=
  (isoGroups f).mpr ⟨(monicGroups.1 f).mp m, (GroupEpis.epiIffSurjective f).mp e⟩

/-- A pullback of homomorphisms is a pullback in the category of groups. -/
theorem groupPullback {X Y Z P : GrpCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y)
    (comm : f.hom.comp p.hom = g.hom.comp q.hom)
    (lift : ∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.hom.comp a = g.hom.comp b →
      ∃! v : T →* P, p.hom.comp v = a ∧ q.hom.comp v = b) : Pullback f g p q := by
  refine ⟨GrpCat.hom_ext comm, fun T a b e => ?_⟩
  obtain ⟨v, ⟨va, vb⟩, only⟩ := lift T a.hom b.hom (congrArg GrpCat.Hom.hom e)
  exact ⟨GrpCat.ofHom v, ⟨GrpCat.hom_ext va, GrpCat.hom_ext vb⟩, fun w hw => GrpCat.hom_ext
    (only w.hom ⟨congrArg GrpCat.Hom.hom hw.1, congrArg GrpCat.Hom.hom hw.2⟩)⟩

/-- cat.classifiers.groups.proof step 2. -/
theorem classifiedIsKernel {One Ω G : GrpCat.{u}} (one : ∀ x : One, x = 1) (tr : One ⟶ Ω) (S : Subgroup G)
    (χ : G ⟶ Ω) (g : GrpCat.of S ⟶ One) (p : Pullback χ tr (incl S) g) : S = χ.hom.ker ∧ S.Normal := by
  have : Subsingleton One := ⟨fun x y => (one x).trans (one y).symm⟩
  have kernel : Pullback χ tr (incl χ.hom.ker) (GrpCat.ofHom (1 : χ.hom.ker →* One)) :=
    groupPullback _ _ _ _ (Ferry.kernelSquare χ.hom tr.hom).1 (Ferry.kernelSquare χ.hom tr.hom).2
  obtain ⟨f, hf, _⟩ := p.mediate _ _ _ kernel.comm
  obtain ⟨k, hk, _⟩ := kernel.mediate _ _ _ p.comm
  have same : S = χ.hom.ker := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · have e : (k.hom ⟨x, hx⟩).1 = x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hk.1) (⟨x, hx⟩ : S)
      exact e ▸ (k.hom ⟨x, hx⟩).2
    · have e : (f.hom ⟨x, hx⟩).1 = x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hf.1) (⟨x, hx⟩ : χ.hom.ker)
      exact e ▸ (f.hom ⟨x, hx⟩).2
  exact ⟨same, same ▸ χ.hom.normal_ker⟩

/-- The symmetric group `S₃`, in any universe. -/
abbrev S₃ : Type u := ULift.{u} (Equiv.Perm (Fin 3))

/-- The transposition `(1 2)`. -/
def t : S₃.{u} := ⟨Equiv.swap 0 1⟩

/-- The subgroup with the members `e` and `(1 2)`. -/
def pair : Subgroup S₃.{u} where
  carrier := {x | x = 1 ∨ x = t}
  one_mem' := .inl rfl
  mul_mem' := by
    have square : t.{u} * t = 1 := ULift.ext (Equiv.swap_mul_self 0 1)
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact .inl (one_mul 1)
    · exact .inr (one_mul t)
    · exact .inr (mul_one t)
    · exact .inl square
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact .inl inv_one
    · exact .inr (ULift.ext (Equiv.swap_inv 0 1))

/-- Conjugating `(1 2)` by `(2 3)` gives `(1 3)`. -/
theorem pairNotNormal : ¬ pair.{u}.Normal := by
  intro normal
  let c : S₃.{u} := ⟨Equiv.swap 1 2⟩
  have moved : c * t * c⁻¹ ∈ pair.{u} := normal.conj_mem t (.inr rfl) c
  have value : (c * t * c⁻¹).down 0 = 2 := by decide
  rcases moved with h | h
  · rw [h] at value
    exact absurd value (by decide)
  · rw [h] at value
    exact absurd value (by decide)

/-- Every corner of groups has a pullback. -/
theorem groupPullbacks : TradingLimits.HasPullbacks GrpCat.{u} := fun f g =>
  ⟨GrpCat.of (Ferry.matching f.hom g.hom), GrpCat.ofHom (Ferry.left f.hom g.hom),
    GrpCat.ofHom (Ferry.right f.hom g.hom), groupPullback _ _ _ _ (Ferry.groupSquare f.hom g.hom).1
      (Ferry.groupSquare f.hom g.hom).2⟩

/-- cat.classifiers.groups, all three clauses, with the subgroup of `S₃` and the sentence on pullbacks. -/
theorem groups :
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H), Mono f → Epi f → IsIso f) ∧
    (∀ {One Ω G : GrpCat.{u}}, (∀ x : One, x = 1) → ∀ (tr : One ⟶ Ω) (S : Subgroup G) (χ : G ⟶ Ω)
      (g : GrpCat.of S ⟶ One), Pullback χ tr (incl S) g → S = χ.hom.ker ∧ S.Normal) ∧
    ¬ HasClassifier GrpCat.{u} ∧ TradingLimits.HasPullbacks GrpCat.{u} ∧
    ((∀ x : S₃.{u}, x ∈ pair ↔ x = 1 ∨ x = t) ∧ ¬ pair.{u}.Normal ∧
      ∀ {H : Type u} [Group H] (f : S₃.{u} →* H), f.ker ≠ pair) := by
  refine ⟨groupsBalanced, fun one => classifiedIsKernel one, ?_, groupPullbacks, fun _ => Iff.rfl,
    pairNotNormal, fun f e => pairNotNormal (e ▸ f.normal_ker)⟩
  -- Step 3.
  rintro ⟨One, Ω, tr, h⟩
  have one (x : One) : x = 1 := by
    have e : (𝟙 One : One ⟶ One) = GrpCat.ofHom 1 := sameInto h.one _ _
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom e) x
  have square := h.square (incl (G := GrpCat.of S₃.{u}) pair) (inclMonic (G := GrpCat.of S₃.{u}) pair)
  exact pairNotNormal (classifiedIsKernel (G := GrpCat.of S₃.{u}) one tr pair _ _ square).2

/-! ### cat.classifiers.quotient-classifier -/

section Quotients

variable {C : Type u} [Category.{v} C] {Z Ψ : C}

open TruthValues (zero zero_only)

/-- cat.classifiers.quotient-classifier. An initial object, and for every epic `e` exactly one `φ` for
which `e` and `0_S` are the legs of a pushout of `φ` and `V`. -/
structure QuotientClassifier (V : Ψ ⟶ Z) : Prop where
  zero : Initial Z
  only : ∀ {X S : C} (e : X ⟶ S), Epi e → ∃ φ : Ψ ⟶ X, Pushout φ V e (TruthValues.zero zero S) ∧
    ∀ φ' : Ψ ⟶ X, Pushout φ' V e (TruthValues.zero zero S) → φ' = φ

/-- The category has a quotient classifier. -/
def HasQuotientClassifier (C : Type u) [Category.{v} C] : Prop :=
  ∃ (Z Ψ : C) (V : Ψ ⟶ Z), QuotientClassifier V

/-- The dual notion. -/
theorem dualNotion (V : Ψ ⟶ Z) : QuotientClassifier V ↔ Classifier V.op := by
  have legs (h0 : Initial Z) (one : Terminal (Opposite.op Z)) {X S : C} (φ : Ψ ⟶ X) (e : X ⟶ S) :
      Pushout φ V e (zero h0 S) ↔ Pullback φ.op V.op e.op (bang one (Opposite.op S)) := by
    rw [Pushouts.starred, show (zero h0 S).op = bang one (Opposite.op S) from bang_only one _]
  constructor
  · intro h
    have one := (FormalDuality.endNotions Z).1.mp h.zero
    refine ⟨one, fun {S X} s hs => ?_⟩
    obtain ⟨φ, p, only⟩ := h.only s.unop ((FormalDuality.cancelNotions s.unop).2.mpr hs)
    exact ⟨φ.op, (legs h.zero one φ s.unop).mp p, fun χ q =>
      Quiver.Hom.unop_inj (only χ.unop ((legs h.zero one χ.unop s.unop).mpr q))⟩
  · intro h
    have h0 := (FormalDuality.endNotions Z).1.mpr h.one
    refine ⟨h0, fun {X S} e he => ?_⟩
    obtain ⟨χ, p, only⟩ := h.only e.op ((FormalDuality.cancelNotions e).2.mp he)
    exact ⟨χ.unop, (legs h0 h.one χ.unop e).mpr p, fun φ q =>
      Quiver.Hom.op_inj (only φ.op ((legs h0 h.one φ e).mp q))⟩

/-- The dual notion, read from the opposite category. -/
theorem dualBack {One Ω : C} (tr : One ⟶ Ω) : Classifier tr ↔ QuotientClassifier tr.op := by
  have legs (one : Terminal One) (h0 : Initial (Opposite.op One)) {X S : C} (χ : X ⟶ Ω) (s : S ⟶ X) :
      Pullback χ tr s (bang one S) ↔ Pushout χ.op tr.op s.op (zero h0 (Opposite.op S)) := by
    rw [Pushouts.starred, show zero h0 (Opposite.op S) = (bang one S).op from (zero_only h0 _).symm]
    constructor
    · intro h
      refine ⟨congrArg (fun k => k.op.op) h.comm, fun T a b e => ?_⟩
      obtain ⟨m, hm, only⟩ := h.mediate T.unop.unop a.unop.unop b.unop.unop
        (congrArg (fun k => k.unop.unop) e)
      exact ⟨m.op.op, ⟨congrArg (fun k => k.op.op) hm.1, congrArg (fun k => k.op.op) hm.2⟩, fun y hy =>
        congrArg (fun k => k.op.op) (only y.unop.unop ⟨congrArg (fun k => k.unop.unop) hy.1,
          congrArg (fun k => k.unop.unop) hy.2⟩)⟩
    · intro h
      refine ⟨congrArg (fun k => k.unop.unop) h.comm, fun T a b e => ?_⟩
      obtain ⟨m, hm, only⟩ := h.mediate (Opposite.op (Opposite.op T)) a.op.op b.op.op
        (congrArg (fun k => k.op.op) e)
      exact ⟨m.unop.unop, ⟨congrArg (fun k => k.unop.unop) hm.1, congrArg (fun k => k.unop.unop) hm.2⟩,
        fun y hy => congrArg (fun k => k.unop.unop) (only y.op.op ⟨congrArg (fun k => k.op.op) hy.1,
          congrArg (fun k => k.op.op) hy.2⟩)⟩
  constructor
  · intro h
    have h0 := (FormalDuality.endNotions One).2.mp h.one
    refine ⟨h0, fun {X S} e he => ?_⟩
    obtain ⟨χ, p, only⟩ := h.only e.unop ((FormalDuality.cancelNotions e.unop).1.mpr he)
    exact ⟨χ.op, (legs h.one h0 χ e.unop).mp p, fun φ q =>
      Quiver.Hom.unop_inj (only φ.unop ((legs h.one h0 φ.unop e.unop).mpr q))⟩
  · intro h
    have one := (FormalDuality.endNotions One).2.mpr h.zero
    refine ⟨one, fun {S X} s hs => ?_⟩
    obtain ⟨φ, p, only⟩ := h.only s.op ((FormalDuality.cancelNotions s).1.mp hs)
    exact ⟨φ.unop, (legs one h.zero φ.unop s).mpr p, fun χ q =>
      Quiver.Hom.op_inj (only χ.op ((legs one h.zero χ s).mp q))⟩

/-- cat.classifiers.quotient-classifier, the remarks and the example. -/
theorem quotientClassifier :
    (∀ {C : Type u} [Category.{v} C] {Z Ψ : C} (V : Ψ ⟶ Z), QuotientClassifier V ↔ Classifier V.op) ∧
    (∀ {C : Type u} [Category.{v} C] {Z Ψ : C} (V : Ψ ⟶ Z), QuotientClassifier V → Epi V) ∧
    HasQuotientClassifier (Type u)ᵒᵖ ∧
    (∀ {X Y : Type u} (f : X ⟶ Y), Epi f ↔ Function.Surjective f) ∧
    ∀ {G H : GrpCat.{u}} (f : G ⟶ H), Epi f ↔ Function.Surjective f :=
  ⟨dualNotion, fun _ h => ⟨fun _ _ _ => sameFrom h.zero _ _⟩,
    ⟨_, _, _, (dualBack _).mp (setClassifier.{u} true)⟩, Cancellation.epiSet, GroupEpis.epiIffSurjective⟩

/-! ### cat.classifiers.no-quotient-classifier -/

/-- cat.classifiers.no-quotient-classifier.proof step 1. -/
theorem everyEpic {V : Ψ ⟶ Z} (h : QuotientClassifier V) (strict : ∀ {A : C} (f : A ⟶ Z), IsIso f) {X S : C}
    (e : X ⟶ S) (he : Epi e) : IsIso e := by
  obtain ⟨φ, p, _⟩ := h.only e he
  have turned : Pushout V φ (zero h.zero S) e :=
    ⟨p.comm.symm, fun T a b k => (p.mediate T b a k.symm).imp fun _ hm =>
      ⟨⟨hm.1.2, hm.1.1⟩, fun y hy => hm.2 y ⟨hy.2, hy.1⟩⟩⟩
  exact (Pushouts.laws.2.2.1 V φ (strict V)).2 _ _ turned

/-- cat.classifiers.no-quotient-classifier.proof step 2, for a Cartesian closed category. -/
theorem closedNone (closed : CartesianClosed C) {X S : C} (e : X ⟶ S) (he : Epi e) (no : ¬ IsIso e) :
    ¬ HasQuotientClassifier C := fun ⟨_, _, _, h⟩ =>
  no (everyEpic h (fun {A} f => (InitialInClosed.strict closed h.zero A).1 f) e he)

end Quotients

section Four

open CartesianClosedLaws (Some arrow fn)

/-- cat.classifiers.no-quotient-classifier, all three clauses, the sentence on Cartesian closed
categories, and the paragraph on sets. -/
theorem noQuotientClassifier :
    (∀ {C : Type u} [Category.{v} C] {Z Ψ : C} {V : Ψ ⟶ Z}, (∀ {A : C} (f : A ⟶ Z), IsIso f) →
      QuotientClassifier V → ∀ {X S : C} (e : X ⟶ S), Epi e → IsIso e) ∧
    (¬ HasQuotientClassifier (Type u) ∧ ¬ HasQuotientClassifier (Some (Finite : Type u → Prop)) ∧
      ¬ HasQuotientClassifier ProductExamples.Pos.{u} ∧ ¬ HasQuotientClassifier SetsWithAction.IdemSet.{u}) ∧
    ¬ HasClassifier (Type u)ᵒᵖ ∧
    (∀ {C : Type u} [Category.{v} C] {Z : C}, CartesianClosed C → Initial Z → ∀ {A : C} (f : A ⟶ Z), IsIso f) ∧
    ∀ {Z Ψ : Type u} (V : Ψ ⟶ Z), IsEmpty Z → IsEmpty Ψ ∧ ∀ {X : Type u} (φ : Ψ ⟶ X),
      (∃ j : Z ⟶ X, Pushout φ V (𝟙 X) j) ∧
      ∀ {S : Type u} (e : X ⟶ S) (j : Z ⟶ S), Pushout φ V e j → Function.Bijective e := by
  have closed := CartesianClosedLaws.examples.{0, u}
  have different : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ := fun h => Bool.noConfusion (congrArg ULift.down h)
  have sets : ¬ HasQuotientClassifier (Type u) :=
    closedNone closed.1.1 (↾fun _ : ULift.{u} Bool => PUnit.unit) ((Cancellation.epiSet _).mpr fun _ => ⟨⟨true⟩, rfl⟩)
      fun iso => different (((isoSets _).mp iso).1 rfl)
  refine ⟨fun strict h => everyEpic h strict, ⟨sets, ?_, ?_, ?_⟩, ?_,
    fun {C _ Z} closed h0 {A} f => (InitialInClosed.strict closed h0 A).1 f, fun {Z Ψ} V empty => ?_⟩
  · let F : Functions.{u + 1, u, u} (Some (Finite : Type u → Prop)) :=
      { carrier := fun X => X.1, fn := fn, ext := fun _ _ h => CartesianClosedLaws.arrow_eq h,
        one := fun _ _ => rfl, comp := fun _ _ _ => rfl }
    let two : Some (Finite : Type u → Prop) := ⟨ULift Bool, inferInstance⟩
    let one : Some (Finite : Type u → Prop) := ⟨PUnit, inferInstance⟩
    let e : two ⟶ one := arrow fun _ => PUnit.unit
    exact closedNone closed.1.2 e (epicOfSurjective F e fun _ => ⟨(⟨true⟩ : ULift.{u} Bool), rfl⟩) fun iso =>
      different (((criterion F e).2.mp iso).1.1 rfl)
  · let F : Functions.{u + 1, u, u} ProductExamples.Pos.{u} :=
      { carrier := fun X => X.1.carrier, fn := EndsExamples.posFn, ext := fun _ _ h => posEq h,
        one := fun _ _ => rfl, comp := fun _ _ _ => rfl }
    let e : chain.{u} ⟶ ⟨⟨PUnit, fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial⟩, fun _ _ _ _ => rfl⟩ :=
      posArrow (fun _ => PUnit.unit) fun _ _ _ => trivial
    exact closedNone closed.2.1.2 e (epicOfSurjective F e fun _ => ⟨(⟨true⟩ : ULift.{u} Bool), rfl⟩) fun iso =>
      different (((criterion F e).2.mp iso).1.1 rfl)
  · let F : Functions.{u + 1, u, u} SetsWithAction.IdemSet.{u} :=
      { carrier := fun X => X.carrier, fn := fun f => ConcreteCategories.Arrow.fn f,
        ext := fun _ _ h => ConcreteCategories.Arrow.eq h, one := fun _ _ => rfl, comp := fun _ _ _ => rfl }
    let two : SetsWithAction.IdemSet.{u} := ⟨ULift Bool, fun x => x, rfl⟩
    let one : SetsWithAction.IdemSet.{u} := ⟨PUnit, fun x => x, rfl⟩
    let e : two ⟶ one :=
      (⟨fun _ => PUnit.unit, rfl⟩ : ConcreteCategories.Arrow (U := fun A : SetsWithAction.IdemSet.{u} => A.carrier)
        (fun A B => SetsWithAction.Commutes A.e B.e) two one)
    exact closedNone closed.2.2.2.1 e (epicOfSurjective F e fun _ => ⟨(⟨true⟩ : ULift.{u} Bool), rfl⟩) fun iso =>
      different (((criterion F e).2.mp iso).1.1 rfl)
  · -- Step 3.
    rintro ⟨One, Ω, tr, h⟩
    exact sets ⟨One.unop, Ω.unop, tr.unop, (dualNotion tr.unop).mpr h⟩
  · have none : IsEmpty Ψ := ⟨fun x => empty.false (V x)⟩
    refine ⟨none, fun {X} φ => ?_⟩
    have itself : Pushout φ V (𝟙 X) (↾fun z => empty.elim z) := by
      refine ⟨ConcreteCategory.hom_ext _ _ fun x => none.elim x, fun T a b _ => ⟨a, ⟨Category.id_comp a,
        ConcreteCategory.hom_ext _ _ fun z => empty.elim z⟩, fun y hy => (Category.id_comp y).symm.trans hy.1⟩⟩
    refine ⟨⟨_, itself⟩, fun e j h => ?_⟩
    obtain ⟨x, hx, iso, _⟩ := Pushouts.laws.1 itself h
    rw [Category.id_comp] at hx
    exact hx.1 ▸ (isoSets x).mp iso

end Four

end Arche.Lessons.Category.NoClassifier
