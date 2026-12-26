import Arche.Lessons.Next.N6Middle.ImagesSpaces
import Mathlib.Algebra.Category.MonCat.Basic

/-!
Both images and the middle arrow in three cases: x.cat.middle.images.solution. In Lean `f ≫ g` is the
prose `g ∘ f`. `Diagonal.Data` is a kernel pair with its coequaliser and a cokernel pair with its
equaliser. The monoids `ℕ` and `ℤ` are written additively, as objects of `AddMonCat`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.ImagesFind

open CategoryTheory
open Arche.Lessons.Category Arche.Lessons.Category.Universal
open Arche.Lessons.Category.IsomorphismRules (ofConcrete criterion isoSpaces)
open Arche.Lessons.Category.FunctionCategories (wrap wrapBijective monicOfInjective
  epicOfSurjective)
open Arche.Lessons.Category.Subobjects (subspace)
open Arche.Lessons.First.W4Topology
open Diagonal (Data)
open ImagesSpaces

universe u v

/-! ### Step 1: monic and epic -/

section
variable {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y}

/-- For a monic arrow the identity is a coequaliser of each kernel pair. -/
theorem identityQuotient (hf : Mono f) {R : C} {r s : R ⟶ X} (h : Pullback f f r s) :
    Coequaliser r s (𝟙 X) := by
  have same : r = s := hf.right_cancellation _ _ h.comm
  subst same
  exact ⟨rfl, fun _ k _ => ⟨k, Category.id_comp k, fun w hw => (Category.id_comp w).symm.trans hw⟩⟩

/-- For an epic arrow the identity is an equaliser of each cokernel pair. -/
theorem identityInclusion (hf : Epi f) {P : C} {c₁ c₂ : Y ⟶ P} (h : Pushout f f c₁ c₂) :
    Equaliser (𝟙 Y) c₁ c₂ :=
  Equalisers.identityOfEqual (hf.left_cancellation _ _ h.comm)

/-- A kernel pair of a monic arrow, and a cokernel pair of an epic arrow. -/
theorem identityKernel (hf : Mono f) : Pullback f f (𝟙 X) (𝟙 X) :=
  ⟨rfl, fun _ i _ hij => ⟨i, ⟨Category.comp_id i, (Category.comp_id i).trans
    (hf.right_cancellation _ _ hij)⟩, fun w hw => (Category.comp_id w).symm.trans hw.1⟩⟩

theorem identityCokernel (hf : Epi f) : Pushout f f (𝟙 Y) (𝟙 Y) :=
  ⟨rfl, fun _ a _ hab => ⟨a, ⟨Category.id_comp a, (Category.id_comp a).trans
    (hf.left_cancellation _ _ hab)⟩, fun w hw => (Category.id_comp w).symm.trans hw.1⟩⟩

/-- Step 1. One may take `Q = X` and `I = Y`, for any kernel pair and any cokernel pair. -/
theorem monicEpic (hm : Mono f) (he : Epi f) {R P : C} {r s : R ⟶ X} {c₁ c₂ : Y ⟶ P}
    (hr : Pullback f f r s) (hc : Pushout f f c₁ c₂) :
    Data f r s (𝟙 X) c₁ c₂ (𝟙 Y) ∧ ∀ h : X ⟶ Y, f = 𝟙 X ≫ h ≫ 𝟙 Y ↔ h = f :=
  ⟨⟨hr, identityQuotient hm hr, hc, identityInclusion he hc⟩, fun h => by
    rw [Category.id_comp, Category.comp_id]; exact eq_comm⟩

/-- Whether the middle arrow is an isomorphism does not depend on the choices, by the criterion of
cat.middle.two-images (b), in which they do not occur. -/
theorem choices {R Q P I R' Q' P' I' : C} {r s : R ⟶ X} {q : X ⟶ Q} {c₁ c₂ : Y ⟶ P} {m : I ⟶ Y}
    {r' s' : R' ⟶ X} {q' : X ⟶ Q'} {c₁' c₂' : Y ⟶ P'} {m' : I' ⟶ Y}
    (D : Data f r s q c₁ c₂ m) (D' : Data f r' s' q' c₁' c₂' m') {h : Q ⟶ I} {h' : Q' ⟶ I'}
    (hh : f = q ≫ h ≫ m) (hh' : f = q' ≫ h' ≫ m') : IsIso h ↔ IsIso h' :=
  ((Diagonal.twoImages D).2 h hh).trans ((Diagonal.twoImages D').2 h' hh').symm

end

/-! ### Step 2: the two examples -/

theorem wrapEpic : Epi wrap := epicOfSurjective (ofConcrete TopCat.{0}) _ wrapBijective.2

/-- The inclusion of the numbers `0, 1, 2, …` in the integers. -/
def natInt : AddMonCat.of ℕ ⟶ AddMonCat.of ℤ := AddMonCat.ofHom (Nat.castAddMonoidHom ℤ)

theorem natInt_apply (n : ℕ) : natInt n = (n : ℤ) := rfl

theorem natIntMonic : Mono natInt :=
  monicOfInjective (ofConcrete AddMonCat.{0}) _ fun _ _ h => Int.ofNat.inj h

/-- Two homomorphisms that agree at `n` agree at `-n`: both values are inverse to the same one. -/
theorem agreeNegative {M : Type u} [AddMonoid M] (a b : ℤ →+ M) (h : ∀ n : ℕ, a n = b n) (n : ℕ) :
    a (-n) = b (-n) := by
  have left : a (-n) + a n = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  have right : a n + b (-n) = 0 := by rw [h, ← map_add, add_neg_cancel, map_zero]
  exact left_neg_eq_right_neg left right

theorem natIntEpic : Epi natInt := by
  refine ⟨fun {M} a b h => ?_⟩
  have natural (n : ℕ) : a.hom (n : ℤ) = b.hom (n : ℤ) := ConcreteCategory.congr_hom h n
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact natural n
  · exact agreeNegative a.hom b.hom natural n

theorem natIntNotSurjective : ¬ Function.Surjective natInt := by
  intro onto
  obtain ⟨n, hn⟩ := onto (-1 : ℤ)
  have : (n : ℤ) = -1 := hn
  omega

theorem natIntNoIso : ¬ IsIso natInt := fun iso =>
  natIntNotSurjective ((criterion (ofConcrete AddMonCat.{0}) natInt).2.mp iso).1.2

/-! ### Step 3: from a compact space to a Hausdorff space -/

section
variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The point of `Y` of which a point of the two copies is a copy. -/
def under : Y ⊕ Y → Y := Sum.elim id id

/-- In two copies of `Y` the two copies of each value of `f` are the same point. -/
def sameCopy : Setoid (Y ⊕ Y) where
  r a b := a = b ∨ (under a = under b ∧ under a ∈ Set.range f)
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro a b (h | ⟨h, k⟩)
      · exact .inl h.symm
      · exact .inr ⟨h.symm, h ▸ k⟩
    · rintro a b c (rfl | ⟨h, k⟩) (rfl | ⟨h', k'⟩)
      · exact .inl rfl
      · exact .inr ⟨h', k'⟩
      · exact .inr ⟨h, k⟩
      · exact .inr ⟨h.trans h', k⟩

/-- The two copies of `Y`, glued. -/
def double : TopCat.{u} := TopCat.of (Quotient (sameCopy f))

def copy₁ : Y ⟶ double f :=
  TopCat.ofHom ⟨fun y => Quotient.mk (sameCopy f) (.inl y), continuous_quot_mk.comp continuous_inl⟩

def copy₂ : Y ⟶ double f :=
  TopCat.ofHom ⟨fun y => Quotient.mk (sameCopy f) (.inr y), continuous_quot_mk.comp continuous_inr⟩

/-- The two copies are a cokernel pair of `f`. -/
theorem doublePushout : Pushout f f (copy₁ f) (copy₂ f) := by
  have glued (x : X) : Quotient.mk (sameCopy f) (.inl (f x)) = Quotient.mk _ (.inr (f x)) :=
    Quotient.sound (s := sameCopy f) (.inr ⟨rfl, x, rfl⟩)
  refine ⟨ConcreteCategory.hom_ext _ _ glued, fun T a b hab => ?_⟩
  have agree (x : X) : a (f x) = b (f x) := ConcreteCategory.congr_hom hab x
  have constant (z w : Y ⊕ Y) (h : (sameCopy f).r z w) : Sum.elim a b z = Sum.elim a b w := by
    obtain rfl | ⟨h, x, hx⟩ := h
    · rfl
    · obtain y | y := z <;> obtain y' | y' := w <;> obtain rfl : y = y' := h
      · rfl
      · obtain rfl : f x = y := hx
        exact agree x
      · obtain rfl : f x = y := hx
        exact (agree x).symm
      · rfl
  refine ⟨TopCat.ofHom ⟨Quotient.lift (Sum.elim a b) constant,
    (a.hom.continuous.sumElim b.hom.continuous).quotient_lift _⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro w ⟨h₁, h₂⟩
  refine ConcreteCategory.hom_ext _ _ ?_
  rintro ⟨y | y⟩
  · exact ConcreteCategory.congr_hom h₁ y
  · exact ConcreteCategory.congr_hom h₂ y

/-- The two copies of `y` are the same point exactly if `y` is a value of `f`. -/
theorem copies (y : Y) : copy₁ f y = copy₂ f y ↔ y ∈ Set.range f := by
  constructor
  · intro h
    obtain h | ⟨_, h⟩ := Quotient.exact (s := sameCopy f) h
    · cases h
    · exact h
  · exact fun h => Quotient.sound (s := sameCopy f) (.inr ⟨rfl, h⟩)

/-- So `f(X)`, with the topology of a part of `Y`, is an equaliser of the two copies. -/
theorem valuesEqualiser :
    Equaliser (subspace (Set.range f)).arrow (copy₁ f) (copy₂ f) := by
  refine ⟨ConcreteCategory.hom_ext _ _ fun y => (copies f y.1).mpr y.2, fun S k hk => ?_⟩
  have lands (z : S) : k z ∈ Set.range f := (copies f _).mp (ConcreteCategory.congr_hom hk z)
  refine ⟨TopCat.ofHom ⟨fun z => ⟨k z, lands z⟩, k.hom.continuous.subtype_mk _⟩, rfl, ?_⟩
  exact fun w hw => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (ConcreteCategory.congr_hom hw z)

/-- The sources of the two images of a continuous map. -/
theorem spacesData : Data f (first f) (second f) (proj f) (copy₁ f) (copy₂ f)
    (subspace (Set.range f)).arrow :=
  ⟨pairsKernel f, projCoequaliser f, doublePushout f, valuesEqualiser f⟩

/-- The map that sends the class of `x` to `f(x)`, as a point of `f(X)`. -/
def middle : classes f ⟶ (subspace (Set.range f)).source :=
  TopCat.ofHom ⟨Quotient.lift (fun x => ⟨f x, x, rfl⟩) fun _ _ h => Subtype.ext h,
    (f.hom.continuous.subtype_mk _).quotient_lift _⟩

theorem middleBijective : Function.Bijective (middle f) := by
  constructor
  · rintro ⟨x⟩ ⟨x'⟩ h
    exact Quotient.sound (s := Setoid.ker f) (congrArg Subtype.val h)
  · rintro ⟨_, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

/-- `X → f(X)` is a quotient map by top.built.recognise (b), so the inverse of the middle arrow is
continuous. -/
theorem middleIso (hX : CompactSpace X) (hY : T2Space Y) : IsIso (middle f) := by
  let onto : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  have continuous : Continuous onto := f.hom.continuous.subtype_mk _
  have surjective : Function.Surjective onto := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have quotient : Quotients.IsQuot onto :=
    ((RecogniseQuotients.recognise X (Set.range f) onto continuous surjective).2 hX
      inferInstance).1
  let e := Equiv.ofBijective _ (middleBijective f)
  have back : e.symm ∘ onto = proj f := funext fun x =>
    e.symm_apply_eq.mpr (rfl : onto x = middle f (proj f x))
  have inverse : Continuous e.symm :=
    Quotients.factor_continuous quotient (proj f).hom.continuous back
  exact (isoSpaces _).mpr ⟨⟨e, (middle f).hom.continuous, inverse⟩, fun _ => rfl⟩

end

/-- Certifies `x.cat.middle.images.solution`: parts (a), (b) and (c). In each part the first clause
gives `Q`, `I` and the middle arrow, and the last one answers the question for every choice of the
kernel pair, the cokernel pair, `Q` and `I`. -/
theorem images :
    -- (a) The winding: `Q` is the interval, `I` is the circle, the middle arrow is the winding.
    (Data wrap (𝟙 _) (𝟙 _) (𝟙 interval) (𝟙 _) (𝟙 _) (𝟙 circle) ∧
      wrap = 𝟙 interval ≫ wrap ≫ 𝟙 circle ∧
      ∀ (R Q P I : TopCat.{0}) (r s : R ⟶ interval) (q : interval ⟶ Q) (c₁ c₂ : circle ⟶ P)
        (m : I ⟶ circle), Data wrap r s q c₁ c₂ m →
        ∀ h : Q ⟶ I, wrap = q ≫ h ≫ m → ¬ IsIso h) ∧
    -- (b) The inclusion of `ℕ` in `ℤ`: `Q = ℕ`, `I = ℤ`, the middle arrow is the inclusion.
    ((∀ n : ℕ, natInt n = (n : ℤ)) ∧
      Data natInt (𝟙 _) (𝟙 _) (𝟙 (AddMonCat.of ℕ)) (𝟙 _) (𝟙 _) (𝟙 (AddMonCat.of ℤ)) ∧
      natInt = 𝟙 (AddMonCat.of ℕ) ≫ natInt ≫ 𝟙 (AddMonCat.of ℤ) ∧
      ∀ (R Q P I : AddMonCat.{0}) (r s : R ⟶ AddMonCat.of ℕ) (q : AddMonCat.of ℕ ⟶ Q)
        (c₁ c₂ : AddMonCat.of ℤ ⟶ P) (m : I ⟶ AddMonCat.of ℤ), Data natInt r s q c₁ c₂ m →
        ∀ h : Q ⟶ I, natInt = q ≫ h ≫ m → ¬ IsIso h) ∧
    -- (c) `Q` is the space of classes, `I` is `f(X)` as a part of `Y`, and `[x] ↦ f(x)`.
    ∀ (X Y : TopCat.{u}) (f : X ⟶ Y), CompactSpace X → T2Space Y →
      Data f (first f) (second f) (proj f) (copy₁ f) (copy₂ f) (subspace (Set.range f)).arrow ∧
      f = proj f ≫ middle f ≫ (subspace (Set.range f)).arrow ∧
      (∀ x : X, (middle f (proj f x)).1 = f x) ∧ IsIso (middle f) ∧
      ∀ (R Q P I : TopCat.{u}) (r s : R ⟶ X) (q : X ⟶ Q) (c₁ c₂ : Y ⟶ P) (m : I ⟶ Y),
        Data f r s q c₁ c₂ m → ∀ h : Q ⟶ I, f = q ≫ h ≫ m → IsIso h := by
  have a := monicEpic wrapMonic wrapEpic (identityKernel wrapMonic) (identityCokernel wrapEpic)
  have b := monicEpic natIntMonic natIntEpic (identityKernel natIntMonic)
    (identityCokernel natIntEpic)
  refine ⟨⟨a.1, (a.2 wrap).mpr rfl, fun _ _ _ _ _ _ _ _ _ _ D h hh iso => ?_⟩,
    ⟨natInt_apply, b.1, (b.2 natInt).mpr rfl, fun _ _ _ _ _ _ _ _ _ _ D h hh iso => ?_⟩,
    fun X Y f hX hY => ⟨spacesData f, rfl, fun _ => rfl, middleIso f hX hY,
      fun _ _ _ _ _ _ _ _ _ _ D h hh => ?_⟩⟩
  · exact noIsomorphism wrap ((choices D a.1 hh ((a.2 wrap).mpr rfl)).mp iso)
  · exact natIntNoIso ((choices D b.1 hh ((b.2 natInt).mpr rfl)).mp iso)
  · exact (choices D (spacesData f) hh rfl).mpr (middleIso f hX hY)

end Arche.Lessons.Next.N6Middle.ImagesFind
