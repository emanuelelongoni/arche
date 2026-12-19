import Arche.Lessons.Category.CancelRules
import Arche.Lessons.Category.OneObjectMonoids
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Nat

/-!
Certificates for the atoms of ticket 482. In Lean, `f ≫ g` is the prose `g ∘ f`, so an epi-mono
factorisation of `f` is `e ≫ m = f` with `e` epic and `m` monic. Mathlib's images, factorisation
structures and lemmas on functions that factor through others are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Factorisations

open CategoryTheory IsomorphismRules Function

universe u v w

/-- cat.factor.epi-mono. The arrow `e` comes first, and the factorisation goes through `I`. -/
structure EpiMono {C : Type u} [Category.{v} C] {A B I : C} (f : A ⟶ B) (e : A ⟶ I) (m : I ⟶ B) :
    Prop where
  epic : Epi e
  monic : Mono m
  factor : e ≫ m = f

/-- cat.factor.epi-mono, the two easy cases. -/
theorem easyCases {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    (Mono f → EpiMono f (𝟙 A) f) ∧ (Epi f → EpiMono f f (𝟙 B)) :=
  ⟨fun h => ⟨CancelRules.epicIdentity A, h, Category.id_comp f⟩,
    fun h => ⟨h, Retractions.identityMonic B, Category.comp_id f⟩⟩

/-- cat.factor.epi-mono, the example. The absolute value goes through the natural numbers. -/
theorem absoluteValue :
    EpiMono (C := Type) (A := ℤ) (B := ℤ) (I := ℕ) (TypeCat.ofHom fun n : ℤ => |n|)
      (TypeCat.ofHom Int.natAbs) (TypeCat.ofHom fun n : ℕ => (n : ℤ)) where
  epic := (Cancellation.epiSet _).mpr fun n => ⟨(n : ℤ), Int.natAbs_natCast n⟩
  monic := (Cancellation.monoSet _).mpr fun _ _ h => Int.ofNat.inj h
  factor := TypeCat.homEquiv.injective (funext fun n => Int.natCast_natAbs n)

/-- cat.factor.epi-mono, the example and the two easy cases. -/
theorem epiMonoCases :
    (∀ (C : Type u) [Category.{v} C] {A B : C} (f : A ⟶ B),
      (Mono f → EpiMono f (𝟙 A) f) ∧ (Epi f → EpiMono f f (𝟙 B))) ∧
    EpiMono (C := Type) (A := ℤ) (B := ℤ) (I := ℕ) (TypeCat.ofHom fun n : ℤ => |n|)
      (TypeCat.ofHom Int.natAbs) (TypeCat.ofHom fun n : ℕ => (n : ℤ)) :=
  ⟨fun _ _ _ _ f => easyCases f, absoluteValue⟩

/-! ### Every function factors through its image -/

section Sets

/-- The function `f` with target the set `J` of its values. -/
def onto {A B : Type u} (f : A ⟶ B) (J : Set B) (hJ : Set.range f = J) : A ⟶ ↥J :=
  TypeCat.ofHom fun a => ⟨f a, hJ ▸ ⟨a, rfl⟩⟩

/-- The inclusion of a subset. -/
def incl {B : Type u} (J : Set B) : ↥J ⟶ B := TypeCat.ofHom Subtype.val

/-- cat.factor.through-image.proof, step 1 (factor), for the image under any description `J`. -/
theorem factorThrough {A B : Type u} (f : A ⟶ B) (J : Set B) (hJ : Set.range f = J) :
    Surjective (onto f J hJ) ∧ Injective (incl J) ∧ EpiMono f (onto f J hJ) (incl J) := by
  have surjective : Surjective (onto f J hJ) := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ : y ∈ Set.range f := by rw [hJ]; exact hy
    exact ⟨a, Subtype.ext ha⟩
  have injective : Injective (incl J) := fun _ _ h => Subtype.ext h
  exact ⟨surjective, injective, (Cancellation.epiSet _).mpr surjective,
    (Cancellation.monoSet _).mpr injective, TypeCat.homEquiv.injective (funext fun _ => rfl)⟩

/-- The disjoint union `(C × {0}) ∪ (C' × {1})`. -/
abbrev Both {D : Type u} (C C' : Set D) : Type u :=
  ↥((C ×ˢ {0}) ∪ (C' ×ˢ {1}) : Set (D × ℕ))

/-- Forget the label. -/
def forget {D : Type u} (C C' : Set D) : Both C C' ⟶ D := TypeCat.ofHom fun p => p.1.1

/-- cat.factor.through-image.proof, step 2 (image-of-j). -/
theorem imageOfForget {D : Type u} (C C' : Set D) : Set.range (forget C C') = C ∪ C' := by
  ext x
  constructor
  · rintro ⟨⟨⟨y, t⟩, ⟨hy, _⟩ | ⟨hy, _⟩⟩, rfl⟩
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (hx | hx)
    · exact ⟨⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩, rfl⟩
    · exact ⟨⟨(x, 1), Or.inr ⟨hx, rfl⟩⟩, rfl⟩

/-- Remove the labels: the epic arrow of step 1 for `forget`. -/
def glue {D : Type u} (C C' : Set D) : Both C C' ⟶ ↥(C ∪ C') :=
  onto (forget C C') (C ∪ C') (imageOfForget C C')

/-- cat.factor.through-image.proof, step 3 (glue). Equal values at different pairs come from the two
copies of a common element, and each common element gives such pairs. -/
theorem glued {D : Type u} (C C' : Set D) (p q : Both C C') :
    (p ≠ q ∧ glue C C' p = glue C C' q) ↔
      ∃ x ∈ C ∩ C', (p.1 = (x, 0) ∧ q.1 = (x, 1)) ∨ (p.1 = (x, 1) ∧ q.1 = (x, 0)) := by
  constructor
  · rintro ⟨ne, same⟩
    obtain ⟨⟨x, t⟩, hp⟩ := p
    obtain ⟨⟨y, t'⟩, hq⟩ := q
    obtain rfl : x = y := congrArg Subtype.val same
    have labels : t ≠ t' := fun h => ne (Subtype.ext (Prod.ext rfl h))
    clear ne same
    change ∃ z ∈ C ∩ C', ((x, t) = (z, 0) ∧ (x, t') = (z, 1)) ∨ ((x, t) = (z, 1) ∧ (x, t') = (z, 0))
    rcases hp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases hq with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · exact absurd rfl labels
    · exact ⟨x, ⟨hx, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, ⟨hy, hx⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl labels
  · rintro ⟨x, _, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
    · refine ⟨fun h => ?_, Subtype.ext ?_⟩
      · have := congrArg (fun r : Both C C' => r.1.2) h
        simp [hp, hq] at this
      · change p.1.1 = q.1.1
        rw [hp, hq]
    · refine ⟨fun h => ?_, Subtype.ext ?_⟩
      · have := congrArg (fun r : Both C C' => r.1.2) h
        simp [hp, hq] at this
      · change p.1.1 = q.1.1
        rw [hp, hq]

/-- cat.factor.through-image.proof, step 3, the conclusion. -/
theorem glueIso {D : Type u} (C C' : Set D) : IsIso (glue C C') ↔ C ∩ C' = ∅ := by
  have injective : Injective (glue C C') ↔ C ∩ C' = ∅ := by
    constructor
    · intro inj
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      let p : Both C C' := ⟨(x, 0), Or.inl ⟨hx.1, rfl⟩⟩
      let q : Both C C' := ⟨(x, 1), Or.inr ⟨hx.2, rfl⟩⟩
      have two := (glued C C' p q).mpr ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
      exact two.1 (inj two.2)
    · intro empty p q same
      by_contra ne
      obtain ⟨x, hx, _⟩ := (glued C C' p q).mp ⟨ne, same⟩
      rw [empty] at hx
      exact hx
  have surjective : Surjective (glue C C') := (factorThrough _ _ _).1
  rw [isoSets, ← injective]
  exact ⟨And.left, fun h => ⟨h, surjective⟩⟩

/-- cat.factor.through-image, both parts and the remark on the empty set. -/
theorem throughImage :
    (∀ {A B : Type u} (f : A ⟶ B),
      (∀ a, (onto f (Set.range f) rfl a).1 = f a) ∧
      Surjective (onto f (Set.range f) rfl) ∧ Injective (incl (Set.range f)) ∧
      EpiMono f (onto f (Set.range f) rfl) (incl (Set.range f))) ∧
    (∀ {D : Type u} (C C' : Set D), Set.range (forget C C') = C ∪ C' ∧
      EpiMono (forget C C') (glue C C') (incl (C ∪ C')) ∧
      (∀ p, (glue C C' p).1 = p.1.1) ∧
      (∀ p q, (p ≠ q ∧ glue C C' p = glue C C' q) ↔
        ∃ x ∈ C ∩ C', (p.1 = (x, 0) ∧ q.1 = (x, 1)) ∨ (p.1 = (x, 1) ∧ q.1 = (x, 0))) ∧
      (IsIso (glue C C') ↔ C ∩ C' = ∅)) ∧
    ∀ {A B : Type u} (f : A ⟶ B), IsEmpty A →
      Set.range f = ∅ ∧ IsIso (onto f (Set.range f) rfl) := by
  refine ⟨fun f => ⟨fun _ => rfl, factorThrough f _ rfl⟩, fun C C' => ⟨imageOfForget C C',
    (factorThrough _ _ _).2.2, fun _ => rfl, glued C C', glueIso C C'⟩, fun {A B} f empty => ?_⟩
  refine ⟨Set.eq_empty_of_forall_notMem fun _ ⟨a, _⟩ => empty.false a, ?_⟩
  exact (isoSets _).mpr ⟨fun a => (empty.false a).elim, (factorThrough f _ rfl).1⟩

/-! ### Two factorisations of a function -/

section Two
variable {A B I I' : Type u} {f : A ⟶ B}
  {e : A ⟶ I} {m : I ⟶ B} {e' : A ⟶ I'} {m' : I' ⟶ B}

/-- cat.factor.sets-unique.proof, step 1 (names). -/
theorem names (h : EpiMono f e m) : Set.range m = Set.range f := by
  have surjective := (Cancellation.epiSet e).mp h.epic
  have value (a : A) : m (e a) = f a := types_congr_hom h.factor a
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨a, rfl⟩ := surjective i
    exact ⟨a, (value a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e a, value a⟩

/-- cat.factor.sets-unique.proof, step 2 (match). Exactly one element of `I'` has the name of `i`. -/
theorem matching (h : EpiMono f e m) (h' : EpiMono f e' m') :
    ∃ u : I ⟶ I', u ≫ m' = m ∧ ∀ w : I ⟶ I', w ≫ m' = m → w = u := by
  have injective := (Cancellation.monoSet m').mp h'.monic
  have named (i : I) : ∃! i', m' i' = m i := by
    have value : m i ∈ Set.range m' := by
      rw [names h', ← names h]
      exact ⟨i, rfl⟩
    obtain ⟨i', hi'⟩ := value
    exact ⟨i', hi', fun j hj => injective (hj.trans hi'.symm)⟩
  choose u hu only using named
  refine ⟨TypeCat.ofHom u, TypeCat.homEquiv.injective (funext hu), fun w hw => ?_⟩
  exact TypeCat.homEquiv.injective (funext fun i => only i (w i) (types_congr_hom hw i))

/-- cat.factor.sets-unique.proof, step 3 (epics). Cancel `m'`. -/
theorem respects (h : EpiMono f e m) (h' : EpiMono f e' m') {u : I ⟶ I'} (hu : u ≫ m' = m) :
    e ≫ u = e' := by
  have seen : (e ≫ u) ≫ m' = e' ≫ m' := by
    calc
      (e ≫ u) ≫ m' = e ≫ (u ≫ m') := Category.assoc _ _ _
      _ = e ≫ m := by rw [hu]
      _ = f := h.factor
      _ = e' ≫ m' := h'.factor.symm
  exact h'.monic.right_cancellation _ _ seen

/-- cat.factor.sets-unique.proof, steps 2 to 4. In step 4 (inverse) the two monic arrows factor
through each other. -/
theorem uniqueForSets (h : EpiMono f e m) (h' : EpiMono f e' m') :
    ∃ u : I ⟶ I', u ≫ m' = m ∧ (∀ w : I ⟶ I', w ≫ m' = m → w = u) ∧
      Bijective u ∧ IsIso u ∧ e ≫ u = e' := by
  obtain ⟨u, hu, only⟩ := matching h h'
  obtain ⟨v, hv, _⟩ := matching h' h
  have iso : IsIso u := (CancelRules.mutualFactors m m' h.monic h'.monic u v hu hv).2.1
  exact ⟨u, hu, only, (isoSets u).mp iso, iso, respects h h' hu⟩

end Two

/-- cat.factor.sets-unique. The last clause compares with the image. -/
theorem setsUnique {A B : Type u} (f : A ⟶ B) :
    (∀ {I I' : Type u} {e : A ⟶ I} {m : I ⟶ B} {e' : A ⟶ I'} {m' : I' ⟶ B},
      EpiMono f e m → EpiMono f e' m' →
      ∃ u : I ⟶ I', u ≫ m' = m ∧ (∀ w : I ⟶ I', w ≫ m' = m → w = u) ∧
        Bijective u ∧ IsIso u ∧ e ≫ u = e') ∧
    ∀ {I : Type u} {e : A ⟶ I} {m : I ⟶ B}, EpiMono f e m →
      ∃ u : I → ↥(Set.range f), Bijective u ∧ ∀ i, (u i).1 = m i := by
  refine ⟨uniqueForSets, fun h => ?_⟩
  obtain ⟨u, hu, _, bijective, _⟩ := uniqueForSets h (factorThrough f _ rfl).2.2
  exact ⟨u, bijective, fun i => types_congr_hom hu i⟩

/-- x.cat.factor.sets.solution, part (a), steps 1 and 2 (names, match). -/
theorem matchNames {A B I I' : Type u} {f : A ⟶ B} {e : A ⟶ I} {m : I ⟶ B} {e' : A ⟶ I'}
    {m' : I' ⟶ B} (h : EpiMono f e m) (h' : EpiMono f e' m') :
    ∃ u : I ⟶ I', Bijective u ∧ u ≫ m' = m ∧ e ≫ u = e' := by
  -- Different elements have different names, and the names are the values of f.
  have different := (Cancellation.monoSet m).mp h.monic
  have different' := (Cancellation.monoSet m').mp h'.monic
  have there (i : I) : ∃ i', m' i' = m i := by
    have : m i ∈ Set.range m' := by rw [names h', ← names h]; exact ⟨i, rfl⟩
    exact this
  have back (i' : I') : ∃ i, m i = m' i' := by
    have : m' i' ∈ Set.range m := by rw [names h, ← names h']; exact ⟨i', rfl⟩
    exact this
  choose u hu using there
  refine ⟨TypeCat.ofHom u, ⟨?_, ?_⟩, TypeCat.homEquiv.injective (funext hu), ?_⟩
  · intro i j (same : u i = u j)
    exact different ((hu i).symm.trans ((congrArg m' same).trans (hu j)))
  · intro i'
    obtain ⟨i, hi⟩ := back i'
    exact ⟨i, different' ((hu i).trans hi)⟩
  · -- The elements e(a) and e'(a) both have the name f(a).
    apply TypeCat.homEquiv.injective
    funext a
    apply different'
    have left : m (e a) = f a := types_congr_hom h.factor a
    have right : m' (e' a) = f a := types_congr_hom h'.factor a
    exact (hu (e a)).trans (left.trans right.symm)

/-- x.cat.factor.sets.solution, part (b), step 3 (glue). The equation `m ∘ e = j` leaves no choice. -/
theorem glueForced {D : Type u} (C C' : Set D) (e : Both C C' ⟶ ↥(C ∪ C'))
    (h : e ≫ incl (C ∪ C') = forget C C') :
    (∀ p, (e p).1 = p.1.1) ∧ Surjective e ∧
    (∀ p q, p.1.2 = q.1.2 → e p = e q → p = q) ∧
    ∀ p q, (p ≠ q ∧ e p = e q) ↔
      ∃ x ∈ C ∩ C', (p.1 = (x, 0) ∧ q.1 = (x, 1)) ∨ (p.1 = (x, 1) ∧ q.1 = (x, 0)) := by
  have value (p : Both C C') : (e p).1 = p.1.1 := types_congr_hom h p
  obtain rfl : e = glue C C' :=
    TypeCat.homEquiv.injective (funext fun p => Subtype.ext (value p))
  refine ⟨value, ?_, ?_, glued C C'⟩
  · rintro ⟨x, hx | hx⟩
    · exact ⟨⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩, rfl⟩
    · exact ⟨⟨(x, 1), Or.inr ⟨hx, rfl⟩⟩, rfl⟩
  · intro p q labels same
    exact Subtype.ext (Prod.ext (congrArg Subtype.val same) labels)

/-- The disjoint union of {1, 2} and {2, 3}. -/
def both : Finset (ℕ × ℕ) := ({1, 2} ×ˢ {0}) ∪ ({2, 3} ×ˢ {1})

/-- x.cat.factor.sets.solution, the numbers in part (b). -/
theorem glueExample :
    both.card = 4 ∧ ({1, 2} ∪ {2, 3} : Finset ℕ).card = 3 ∧
    ∀ p ∈ both, ∀ q ∈ both, p ≠ q → p.1 = q.1 → p.1 = 2 := by decide

/-- x.cat.factor.sets.solution, parts (a) and (b). -/
theorem setsSolution :
    (∀ {A B I I' : Type u} {f : A ⟶ B} {e : A ⟶ I} {m : I ⟶ B} {e' : A ⟶ I'} {m' : I' ⟶ B},
      EpiMono f e m → EpiMono f e' m' →
      ∃ u : I ⟶ I', Bijective u ∧ u ≫ m' = m ∧ e ≫ u = e') ∧
    (∀ {D : Type u} (C C' : Set D) (e : Both C C' ⟶ ↥(C ∪ C')),
      e ≫ incl (C ∪ C') = forget C C' →
      (∀ p, (e p).1 = p.1.1) ∧ Surjective e ∧
      (∀ p q, p.1.2 = q.1.2 → e p = e q → p = q) ∧
      ∀ p q, (p ≠ q ∧ e p = e q) ↔
        ∃ x ∈ C ∩ C', (p.1 = (x, 0) ∧ q.1 = (x, 1)) ∨ (p.1 = (x, 1) ∧ q.1 = (x, 0))) ∧
    (both.card = 4 ∧ ({1, 2} ∪ {2, 3} : Finset ℕ).card = 3 ∧
      ∀ p ∈ both, ∀ q ∈ both, p ≠ q → p.1 = q.1 → p.1 = 2) :=
  ⟨matchNames, glueForced, glueExample⟩

end Sets

/-! ### An arrow without a factorisation -/

/-- The numbers 1 and 0 with multiplication, as a category with the object `PUnit.unit`. Here
`f ≫ g = g * f`. -/
@[reducible] def oneZero : Category.{0} PUnit.{1} := OneObjectMonoids.ofMonoid PUnit (ZMod 2)

section OneZero
attribute [local instance] oneZero

/-- The arrow 0. -/
abbrev zero : PUnit.unit ⟶ PUnit.unit := (0 : ZMod 2)

theorem twoArrows (f : PUnit.unit ⟶ PUnit.unit) : f = 𝟙 PUnit.unit ∨ f = zero := by
  have : ∀ g : ZMod 2, g = 1 ∨ g = 0 := by decide
  exact this f

theorem zeroNeOne : zero ≠ 𝟙 PUnit.unit := (by decide : (0 : ZMod 2) ≠ 1)

theorem zeroTwice : zero ≫ zero = zero := (by decide : (0 : ZMod 2) * 0 = 0)

/-- cat.factor.always-exists.witness, step 1 (no-cancelling). -/
theorem zeroNotMonic : ¬ Mono zero := fun h =>
  zeroNeOne (h.right_cancellation _ _ (zeroTwice.trans (Category.id_comp zero).symm))

theorem zeroNotEpic : ¬ Epi zero := fun h =>
  zeroNeOne (h.left_cancellation _ _ (zeroTwice.trans (Category.comp_id zero).symm))

/-- cat.factor.always-exists.witness, step 2 (every-pair). Both arrows would be 1. -/
theorem zeroNoFactorisation (I : PUnit.{1}) (e : PUnit.unit ⟶ I) (m : I ⟶ PUnit.unit) :
    ¬ EpiMono zero e m := by
  intro h
  cases I
  have he : e = 𝟙 _ := (twoArrows e).resolve_right fun k => zeroNotEpic (k ▸ h.epic)
  have hm : m = 𝟙 _ := (twoArrows m).resolve_right fun k => zeroNotMonic (k ▸ h.monic)
  have product : e ≫ m = 𝟙 _ := by rw [he, hm, Category.id_comp]
  exact zeroNeOne (h.factor.symm.trans product)

end OneZero

/-- cat.factor.always-exists.witness. The last clause refutes cat.factor.always-exists. -/
theorem noFactorisation :
    letI : Category.{0} PUnit.{1} := oneZero
    (¬ Mono zero ∧ ¬ Epi zero) ∧
    (∀ (I : PUnit.{1}) (e : PUnit.unit ⟶ I) (m : I ⟶ PUnit.unit), ¬ EpiMono zero e m) ∧
    (∀ f : PUnit.unit ⟶ PUnit.unit, Mono f ↔ f = 𝟙 PUnit.unit) ∧
    ¬ ∀ (C : Type) [Category.{0} C] (A B : C) (f : A ⟶ B),
      ∃ (I : C) (e : A ⟶ I) (m : I ⟶ B), EpiMono f e m := by
  let _ := oneZero
  refine ⟨⟨zeroNotMonic, zeroNotEpic⟩, zeroNoFactorisation, fun f => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact (twoArrows f).resolve_right fun k => zeroNotMonic (k ▸ h)
  · rintro rfl
    exact Retractions.identityMonic _
  · intro claim
    obtain ⟨I, e, m, h⟩ := claim PUnit _ _ zero
    exact zeroNoFactorisation I e m h

/-! ### Two factorisations through different objects -/

open OneObjectMonoids Multiplicative

/-- The natural numbers with addition, as an object of the category of monoids. -/
abbrev natural : Mon := Mon.mk (Multiplicative ℕ)

/-- The integers with addition. -/
abbrev integers : Mon := Mon.mk (Multiplicative ℤ)

/-- The inclusion. -/
def natIn : natural ⟶ integers := inclusion

/-- The value of a homomorphism at an integer, as a natural number. -/
def value (h : MonoidMap (Multiplicative ℤ) (Multiplicative ℕ)) (k : ℤ) : ℕ :=
  toAdd (h.val (ofAdd k))

/-- cat.factor.same-middle.witness, step 2 (not-isomorphic). The sum of the values at 1 and -1 is 0. -/
theorem integersToNatural (h : MonoidMap (Multiplicative ℤ) (Multiplicative ℕ)) :
    value h 1 = 0 ∧ value h 0 = 0 ∧ ¬ Injective h.val := by
  have zero : value h 0 = 0 := congrArg toAdd h.unit
  have sum : value h 1 + value h (-1) = 0 := by
    calc
      value h 1 + value h (-1) = value h (1 + -1) := (congrArg toAdd (h.product _ _)).symm
      _ = value h 0 := rfl
      _ = 0 := zero
  have one : value h 1 = 0 := (Nat.add_eq_zero_iff.mp sum).1
  refine ⟨one, zero, fun injective => ?_⟩
  have same : ofAdd (1 : ℤ) = ofAdd (0 : ℤ) :=
    injective (toAdd.injective (one.trans zero.symm))
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg toAdd same)

/-- An isomorphism has an inverse function, so it is injective. -/
theorem noIsomorphism : ¬ Nonempty (integers ≅ natural) ∧ ¬ Nonempty (natural ≅ integers) := by
  have none : ¬ Nonempty (integers ≅ natural) := by
    rintro ⟨i⟩
    refine (integersToNatural i.hom).2.2 fun a b same => ?_
    have back (x : Multiplicative ℤ) : i.inv.val (i.hom.val x) = x :=
      congrArg (fun k : integers ⟶ integers => k.val x) i.hom_inv_id
    rw [← back a, ← back b, same]
  exact ⟨none, fun ⟨i⟩ => none ⟨i.symm⟩⟩

/-- cat.factor.same-middle.witness. The last clause refutes cat.factor.same-middle. The two clauses
before it repeat that the inclusion cancels, for test monoids in any universe. -/
theorem differentMiddle :
    EpiMono natIn (𝟙 natural) natIn ∧ EpiMono natIn natIn (𝟙 integers) ∧
    (∀ h : MonoidMap (Multiplicative ℤ) (Multiplicative ℕ),
      value h 1 = 0 ∧ value h 0 = 0 ∧ ¬ Injective h.val) ∧
    (¬ Nonempty (integers ≅ natural) ∧ ¬ Nonempty (natural ≅ integers)) ∧
    Nonempty (ℕ ≃ ℤ) ∧
    (∀ (M : Type u) [Monoid M] (g h : MonoidMap M (Multiplicative ℕ)),
      inclusion.after g = inclusion.after h → g = h) ∧
    (∀ (M : Type u) [Monoid M] (g h : MonoidMap (Multiplicative ℤ) M),
      g.after inclusion = h.after inclusion → g = h) ∧
    ¬ ∀ (C : Type 1) [Category.{0} C] (A B I I' : C) (f : A ⟶ B) (e : A ⟶ I) (m : I ⟶ B)
      (e' : A ⟶ I') (m' : I' ⟶ B), EpiMono f e m → EpiMono f e' m' → Nonempty (I ≅ I') := by
  have both : Mono natIn ∧ Epi natIn :=
    ⟨natInt.{0}.2.2.2.1, natInt.{0}.2.2.2.2.1⟩
  have first := (easyCases natIn).1 both.1
  have second := (easyCases natIn).2 both.2
  exact ⟨first, second, integersToNatural, noIsomorphism, ⟨Equiv.intEquivNat.symm⟩,
    fun _ _ => inclusionCancelLeft, fun _ _ => inclusionCancelRight,
    fun claim => noIsomorphism.2 (claim Mon _ _ _ _ natIn _ _ _ _ first second)⟩

end Arche.Lessons.Category.Factorisations
