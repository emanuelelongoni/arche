import Arche.Lessons.Category.PairCodes
import Mathlib.Topology.Category.TopCat.Basic

/-! All products here are chosen, so the two bracketings have their own types.
The study page writes g ∘ f for Lean's f ≫ g. -/

open CategoryTheory

namespace Arche.InternalGroups

universe u v w

/-- Pairings and the unique maps to a terminal object, with their defining tests. -/
structure Products (C : Type u) [Category.{v} C] where
  prod : C → C → C
  fst : ∀ {X Y}, prod X Y ⟶ X
  snd : ∀ {X Y}, prod X Y ⟶ Y
  pair : ∀ {S X Y : C}, (S ⟶ X) → (S ⟶ Y) → (S ⟶ prod X Y)
  first : ∀ {S X Y : C} (a : S ⟶ X) (b : S ⟶ Y), pair a b ≫ fst = a
  second : ∀ {S X Y : C} (a : S ⟶ X) (b : S ⟶ Y), pair a b ≫ snd = b
  unique : ∀ {S X Y : C} (a : S ⟶ X) (b : S ⟶ Y) (f : S ⟶ prod X Y),
    f ≫ fst = a → f ≫ snd = b → f = pair a b
  one : C
  erase : ∀ X, X ⟶ one
  terminal : ∀ {X} (f : X ⟶ one), f = erase X

namespace Products

variable {C : Type u} [Category.{v} C] (P : Products C) {S X Y G : C}

theorem binary (X Y : C) : PairCodes.Binary (P.fst (X := X) (Y := Y)) P.snd := by
  intro T a b
  exact ⟨P.pair a b, ⟨P.first a b, P.second a b⟩, fun f h => P.unique a b f h.1 h.2⟩

theorem readings {r s : S ⟶ P.prod X Y}
    (l : r ≫ P.fst = s ≫ P.fst) (h : r ≫ P.snd = s ≫ P.snd) : r = s :=
  PairCodes.sameReadings (P.binary X Y) r s l h

/-- Rebuild the other product from the same three readings. -/
def regroup (G : C) : P.prod (P.prod G G) G ⟶ P.prod G (P.prod G G) :=
  P.pair (P.fst ≫ P.fst) (P.pair (P.fst ≫ P.snd) P.snd)

def undo (G : C) : P.prod G (P.prod G G) ⟶ P.prod (P.prod G G) G :=
  P.pair (P.pair P.fst (P.snd ≫ P.fst)) (P.snd ≫ P.snd)

/-- Check the outside reading and both inside readings on each round trip. -/
theorem roundTrips (G : C) :
    (P.regroup G ≫ P.undo G = 𝟙 _) ∧ (P.undo G ≫ P.regroup G = 𝟙 _) := by
  unfold regroup undo
  constructor
  · apply P.readings
    · rw [Category.assoc, first, Category.id_comp]
      apply P.readings
      · rw [Category.assoc, first, first]
      · rw [Category.assoc, second, ← Category.assoc, second, first]
    · rw [Category.assoc, second, ← Category.assoc, second, second, Category.id_comp]
  · apply P.readings
    · rw [Category.assoc, first, ← Category.assoc, first, first, Category.id_comp]
    · rw [Category.assoc, second, Category.id_comp]
      apply P.readings
      · rw [Category.assoc, first, ← Category.assoc, first, second]
      · rw [Category.assoc, second, second]

def leftStep (m : P.prod G G ⟶ G) : P.prod (P.prod G G) G ⟶ P.prod G G :=
  P.pair (P.fst ≫ m) P.snd

def rightStep (m : P.prod G G ⟶ G) : P.prod G (P.prod G G) ⟶ P.prod G G :=
  P.pair P.fst (P.snd ≫ m)

def UnitLaws (m : P.prod G G ⟶ G) (e : P.one ⟶ G) : Prop :=
  (P.pair (𝟙 G) (P.erase G ≫ e) ≫ m = 𝟙 G) ∧
  (P.pair (P.erase G ≫ e) (𝟙 G) ≫ m = 𝟙 G)

def Internal (m : P.prod G G ⟶ G) (e : P.one ⟶ G) (i : G ⟶ G) : Prop :=
  (P.leftStep m ≫ m = P.regroup G ≫ P.rightStep m ≫ m) ∧
  (P.pair (𝟙 G) (P.erase G ≫ e) ≫ m = 𝟙 G) ∧
  (P.pair (P.erase G ≫ e) (𝟙 G) ≫ m = 𝟙 G) ∧
  (P.pair (𝟙 G) i ≫ m = P.erase G ≫ e) ∧
  (P.pair i (𝟙 G) ≫ m = P.erase G ≫ e)

/-- Precomposition of a pairing is forced by its projections. -/
theorem feed {T : C} (x : T ⟶ S) (a : S ⟶ X) (b : S ⟶ Y) :
    x ≫ P.pair a b = P.pair (x ≫ a) (x ≫ b) := by
  apply P.unique
  · rw [Category.assoc, P.first]
  · rw [Category.assoc, P.second]

theorem reset (x e : P.one ⟶ G) : x ≫ P.erase G ≫ e = e := by
  have wait : x ≫ P.erase G = 𝟙 _ :=
    (P.terminal _).trans (P.terminal _).symm
  rw [← Category.assoc, wait, Category.id_comp]

/-- Feed a point through each unit triangle, in the order used in the practice. -/
theorem atPoint {m : P.prod G G ⟶ G} {e : P.one ⟶ G}
    (h : P.UnitLaws m e) (x : P.one ⟶ G) :
    P.pair e x ≫ m = x ∧ P.pair x e ≫ m = x := by
  have left := congrArg (fun f => x ≫ f) h.2
  have right := congrArg (fun f => x ≫ f) h.1
  rw [← Category.assoc, P.feed, P.reset, Category.comp_id] at left right
  exact ⟨left, right⟩

theorem unitUnique {m : P.prod G G ⟶ G} {e f : P.one ⟶ G}
    (he : P.UnitLaws m e) (hf : P.UnitLaws m f) : e = f :=
  calc
    e = P.pair e f ≫ m := (P.atPoint hf e).2.symm
    _ = f := (P.atPoint he f).1

end Products

def sets : Products (Type u) where
  prod := Prod
  fst := ↾Prod.fst
  snd := ↾Prod.snd
  pair a b := ↾(fun s => (a s, b s))
  first _ _ := rfl
  second _ _ := rfl
  unique a b f l r := by
    apply TypeCat.homEquiv.injective
    funext s
    exact Prod.ext (types_congr_hom l s) (types_congr_hom r s)
  one := PUnit
  erase _ := ↾(fun _ => PUnit.unit)
  terminal _ := by
    apply TypeCat.homEquiv.injective
    funext _
    exact Subsingleton.elim _ _

/-- The name of a point can be recovered uniquely. -/
theorem point {X : Type u} (a : X) : ∃! e : PUnit.{u+1} → X, e .unit = a := by
  refine ⟨fun _ => a, rfl, ?_⟩
  intro f h
  funext x
  cases x
  exact h

/-- The ordinary group convention with all three operations specified. -/
def Ordinary {X : Type u} (m : X × X → X) (a : X) (i : X → X) : Prop :=
  (∀ x y z, m (m (x,y),z) = m (x,m (y,z))) ∧
  (∀ x, m (x,a) = x) ∧ (∀ x, m (a,x) = x) ∧
  (∀ x, m (x,i x) = a) ∧ (∀ x, m (i x,x) = a)

theorem trace {X : Type u} (m : X × X → X) (x y z : X) :
    sets.regroup X ((x,y),z) = (x,(y,z)) ∧
    (sets.leftStep (G := X) (↾m) ≫ ↾m) ((x,y),z) = m (m (x,y),z) ∧
    (sets.regroup X ≫ sets.rightStep (G := X) (↾m) ≫ ↾m) ((x,y),z) = m (x,m (y,z)) :=
  ⟨rfl, rfl, rfl⟩

theorem inSets {X : Type u} (m : X × X → X) (e : PUnit.{u+1} → X) (i : X → X) :
    sets.Internal (G := X) (↾m) (↾e) (↾i) ↔ Ordinary m (e .unit) i := by
  constructor
  · rintro ⟨assoc, right, left, invR, invL⟩
    refine ⟨?_, types_congr_hom right, types_congr_hom left,
      types_congr_hom invR, types_congr_hom invL⟩
    intro x y z
    obtain ⟨_, l, r⟩ := trace m x y z
    exact l.symm.trans ((types_congr_hom assoc ((x,y),z)).trans r)
  · rintro ⟨assoc, right, left, invR, invL⟩
    refine ⟨?_, ConcreteCategory.hom_ext _ _ right, ConcreteCategory.hom_ext _ _ left,
      ConcreteCategory.hom_ext _ _ invR, ConcreteCategory.hom_ext _ _ invL⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, y⟩, z⟩
    obtain ⟨_, l, r⟩ := trace m x y z
    exact l.trans ((assoc x y z).trans r.symm)

def subtractPair (p : ℤ × ℤ) := p.1 - p.2

theorem failure :
    subtractPair (6,4) = 2 ∧ subtractPair (2,1) = 1 ∧
    subtractPair (4,1) = 3 ∧ subtractPair (6,3) = 3 ∧
    ¬ (sets.leftStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair =
       sets.regroup ℤ ≫ sets.rightStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair) := by
  have a : subtractPair (6,4) = 2 := by decide
  have b : subtractPair (2,1) = 1 := by decide
  have c : subtractPair (4,1) = 3 := by decide
  have d : subtractPair (6,3) = 3 := by decide
  refine ⟨a, b, c, d, ?_⟩
  intro equal
  obtain ⟨_, l, r⟩ := trace subtractPair 6 4 1
  have h := l.symm.trans ((types_congr_hom equal ((6,4),1)).trans r)
  rw [a, b, c, d] at h
  exact absurd h (by decide)

/-- The projections and the pairing are continuous for the product topology.
The unique map into the singleton is constant. -/
def spaces : Products TopCat.{u} where
  prod X Y := TopCat.of (X × Y)
  fst := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  snd := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  pair a b := TopCat.ofHom (a.hom.prodMk b.hom)
  first _ _ := rfl
  second _ _ := rfl
  unique a b f l r := by
    apply TopCat.ext
    intro s
    exact Prod.ext (congrArg (fun h => h s) l) (congrArg (fun h => h s) r)
  one := TopCat.of PUnit
  erase _ := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  terminal _ := TopCat.ext fun _ => Subsingleton.elim _ _

theorem pointContinuous {X : Type u} [TopologicalSpace X] (e : PUnit.{u+1} → X) :
    Continuous e := by
  have constant : e = fun _ => e .unit :=
    (point (e .unit)).unique rfl rfl
  rw [constant]
  exact continuous_const

theorem forgetEquality {S T : TopCat.{u}} (f g : S ⟶ T) :
    f = g ↔ (↾(f : S → T)) = (↾(g : S → T)) := by
  constructor
  · intro h
    rw [h]
  · intro h
    exact TopCat.ext (types_congr_hom h)

theorem forgetDiagrams {X : Type u} [TopologicalSpace X]
    (M : TopCat.of (X × X) ⟶ TopCat.of X)
    (E : TopCat.of PUnit.{u+1} ⟶ TopCat.of X)
    (I : TopCat.of X ⟶ TopCat.of X) :
    spaces.Internal (G := TopCat.of X) M E I ↔ Ordinary (X := X) M (E .unit) I := by
  rw [← inSets (X := X) M E I]
  unfold Products.Internal
  exact and_congr (forgetEquality _ _) (and_congr (forgetEquality _ _)
    (and_congr (forgetEquality _ _) (and_congr (forgetEquality _ _) (forgetEquality _ _))))

/-- Keep each specified function, including the point. No separation axiom. -/
theorem inTop {X : Type u} [TopologicalSpace X]
    (m : X × X → X) (e : PUnit.{u+1} → X) (i : X → X) :
    (∃ (M : TopCat.of (X × X) ⟶ TopCat.of X)
       (E : TopCat.of PUnit.{u+1} ⟶ TopCat.of X)
       (I : TopCat.of X ⟶ TopCat.of X),
      (M : X × X → X) = m ∧ (E : PUnit.{u+1} → X) = e ∧ (I : X → X) = i ∧
      spaces.Internal (G := TopCat.of X) M E I) ↔
    Ordinary m (e .unit) i ∧ Continuous m ∧ Continuous i := by
  constructor
  · rintro ⟨M, E, I, rfl, rfl, rfl, laws⟩
    exact ⟨(forgetDiagrams M E I).mp laws, M.hom.continuous, I.hom.continuous⟩
  · rintro ⟨laws, hm, hi⟩
    refine ⟨TopCat.ofHom ⟨m, hm⟩, TopCat.ofHom ⟨e, pointContinuous e⟩,
      TopCat.ofHom ⟨i, hi⟩, rfl, rfl, rfl, ?_⟩
    exact (forgetDiagrams _ _ _).mpr laws


/-- The arithmetic obstruction survives every change of topology. -/
theorem noTopology (T : TopologicalSpace ℤ) (e : PUnit → ℤ) (i : ℤ → ℤ) :
    letI : TopologicalSpace ℤ := T
    ¬ ∃ (M : TopCat.of (ℤ × ℤ) ⟶ TopCat.of ℤ)
        (E : TopCat.of PUnit ⟶ TopCat.of ℤ)
        (I : TopCat.of ℤ ⟶ TopCat.of ℤ),
      (M : ℤ × ℤ → ℤ) = subtractPair ∧ (E : PUnit → ℤ) = e ∧ (I : ℤ → ℤ) = i ∧
      spaces.Internal (G := TopCat.of ℤ) M E I := by
  let : TopologicalSpace ℤ := T
  intro candidate
  have ordinary := ((inTop subtractPair e i).mp candidate).1
  have diagrams := (inSets subtractPair e i).mpr ordinary
  exact failure.2.2.2.2 diagrams.1

theorem paths {C : Type u} [Category.{v} C] (P : Products C) (G : C) {X : Type w}
    (m : X × X → X) (e : PUnit.{w+1} → X) (i : X → X) :
    (¬ (sets.leftStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair =
       sets.regroup ℤ ≫ sets.rightStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair)) ∧
    ((P.regroup G ≫ P.undo G = 𝟙 _) ∧ (P.undo G ≫ P.regroup G = 𝟙 _)) ∧
    (∀ a : X, ∃! pointName : PUnit.{w+1} → X, pointName .unit = a) ∧
    (sets.Internal (G := X) (↾m) (↾e) (↾i) ↔ Ordinary m (e .unit) i) :=
  ⟨failure.2.2.2.2, P.roundTrips G, point, inSets m e i⟩

end Arche.InternalGroups
