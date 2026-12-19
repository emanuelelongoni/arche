import Arche.Lessons.Category.PointsAndProbes
import Arche.Lessons.Category.Recursion
import Arche.Lessons.Category.SetQuotients

/-!
Certificates for sequence objects, the uniqueness of natural numbers objects, the trivial case and the
two ways of being infinite (issue 525). In Lean, `f ≫ g` is the prose `g ∘ f`. The object `T` plays the
role of 1. That it is terminal is a separate hypothesis, given only where it is used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.NumbersObjects

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules TerminalObjects PointsAndProbes

universe v u w

section General

variable {C : Type u} [Category.{v} C] {T N X Y Z : C}

/-- cat.recursion.sequence. The arrow `u` respects the starts and the steps. -/
def Maps (i : T ⟶ X) (f : X ⟶ X) (j : T ⟶ Y) (g : Y ⟶ Y) (u : X ⟶ Y) : Prop :=
  i ≫ u = j ∧ f ≫ u = u ≫ g

/-- cat.recursion.nno. Exactly one arrow to every sequence object. -/
def Naturals (z : T ⟶ N) (s : N ⟶ N) : Prop :=
  ∀ (Y : C) (j : T ⟶ Y) (g : Y ⟶ Y), ∃! u : N ⟶ Y, Maps z s j g u

/-- The composite of `n` copies of `f`, with `f⁰ = 1` and `fⁿ⁺¹ = f ∘ fⁿ`. -/
def power (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => power f n ≫ f

/-- The point after `n` steps. For a natural numbers object this is the numeral `[n]`. -/
def place (i : T ⟶ X) (f : X ⟶ X) (n : ℕ) : T ⟶ X := i ≫ power f n

theorem place_zero (i : T ⟶ X) (f : X ⟶ X) : place i f 0 = i := Category.comp_id i

theorem place_succ (i : T ⟶ X) (f : X ⟶ X) (n : ℕ) : place i f (n + 1) = place i f n ≫ f :=
  (Category.assoc _ _ _).symm

/-! ### cat.numbers.sequences -/

/-- Step 1. The identity respects start and step. -/
theorem identityMaps (i : T ⟶ X) (f : X ⟶ X) : Maps i f i f (𝟙 X) :=
  ⟨Category.comp_id i, (Category.comp_id f).trans (Category.id_comp f).symm⟩

/-- Step 1. So does a composite. -/
theorem compositeMaps {i : T ⟶ X} {f : X ⟶ X} {j : T ⟶ Y} {g : Y ⟶ Y} {k : T ⟶ Z} {h : Z ⟶ Z}
    {u : X ⟶ Y} {w : Y ⟶ Z} (hu : Maps i f j g u) (hw : Maps j g k h w) : Maps i f k h (u ≫ w) := by
  constructor
  · rw [← Category.assoc, hu.1, hw.1]
  · rw [← Category.assoc, hu.2, Category.assoc, hw.2, Category.assoc]

/-- cat.recursion.sequence. A sequence object. -/
structure SeqOb (T : C) where
  obj : C
  start : T ⟶ obj
  step : obj ⟶ obj

/-- cat.numbers.sequences, clause 1. The category of sequence objects. -/
instance sequenceCategory (T : C) : Category (SeqOb T) where
  Hom a b := {u : a.obj ⟶ b.obj // Maps a.start a.step b.start b.step u}
  id a := ⟨𝟙 a.obj, identityMaps _ _⟩
  comp u w := ⟨u.1 ≫ w.1, compositeMaps u.2 w.2⟩
  id_comp u := Subtype.ext (Category.id_comp u.1)
  comp_id u := Subtype.ext (Category.comp_id u.1)
  assoc u w x := Subtype.ext (Category.assoc u.1 w.1 x.1)

/-- Step 1. Natural numbers objects are the initial sequence objects. -/
theorem naturals_iff (z : T ⟶ N) (s : N ⟶ N) : Naturals z s ↔ Initial (⟨N, z, s⟩ : SeqOb T) := by
  constructor
  · intro h a
    obtain ⟨u, hu, only⟩ := h a.obj a.start a.step
    exact ⟨⟨u, hu⟩, fun w => Subtype.ext (only w.1 w.2)⟩
  · intro h Y j g
    obtain ⟨u, only⟩ := h ⟨Y, j, g⟩
    exact ⟨u.1, u.2, fun w hw => congrArg Subtype.val (only ⟨w, hw⟩)⟩

/-- Step 2. Induction on the number of steps. -/
theorem steps {f : X ⟶ X} {g : Y ⟶ Y} {u : X ⟶ Y} (h : f ≫ u = u ≫ g) (n : ℕ) :
    power f n ≫ u = u ≫ power g n := by
  induction n with
  | zero => exact (Category.id_comp u).trans (Category.comp_id u).symm
  | succ n ih => calc
      (power f n ≫ f) ≫ u = power f n ≫ u ≫ g := by rw [Category.assoc, h]
      _ = (u ≫ power g n) ≫ g := by rw [← Category.assoc, ih]
      _ = u ≫ power g (n + 1) := Category.assoc _ _ _

/-- Step 2. Compose with the start. -/
theorem places {i : T ⟶ X} {f : X ⟶ X} {j : T ⟶ Y} {g : Y ⟶ Y} {u : X ⟶ Y} (h : Maps i f j g u)
    (n : ℕ) : place i f n ≫ u = place j g n := by
  rw [place, Category.assoc, steps h.2, ← Category.assoc, h.1, place]

/-- Step 3. Apply the arrow to a coincidence. -/
theorem coincidence {i : T ⟶ X} {f : X ⟶ X} {j : T ⟶ Y} {g : Y ⟶ Y} {u : X ⟶ Y} (h : Maps i f j g u)
    {m n : ℕ} (same : place i f m = place i f n) : place j g m = place j g n := by
  rw [← places h m, same, places h n]

/-- cat.numbers.sequences.proof. `T` may be any object. -/
theorem sequences (T : C) :
    -- 1. The category, and its initial objects.
    ((∀ {X : C} (i : T ⟶ X) (f : X ⟶ X), Maps i f i f (𝟙 X)) ∧
      (∀ {X Y Z : C} {i : T ⟶ X} {f : X ⟶ X} {j : T ⟶ Y} {g : Y ⟶ Y} {k : T ⟶ Z} {h : Z ⟶ Z}
        {u : X ⟶ Y} {w : Y ⟶ Z}, Maps i f j g u → Maps j g k h w → Maps i f k h (u ≫ w)) ∧
      (∀ a : SeqOb T, (𝟙 a : a ⟶ a).1 = 𝟙 a.obj) ∧
      (∀ {a b c : SeqOb T} (u : a ⟶ b) (w : b ⟶ c), (u ≫ w).1 = u.1 ≫ w.1) ∧
      ∀ {N : C} (z : T ⟶ N) (s : N ⟶ N), Naturals z s ↔ Initial (⟨N, z, s⟩ : SeqOb T)) ∧
    ∀ {X Y : C} {i : T ⟶ X} {f : X ⟶ X} {j : T ⟶ Y} {g : Y ⟶ Y} {u : X ⟶ Y}, Maps i f j g u →
      -- 2. Arrows keep places.
      (∀ n, power f n ≫ u = u ≫ power g n ∧ i ≫ power f n ≫ u = j ≫ power g n) ∧
      -- 3. Arrows keep coincidences, and the same read the other way round.
      ∀ m n, (i ≫ power f m = i ≫ power f n → j ≫ power g m = j ≫ power g n) ∧
        (j ≫ power g m ≠ j ≫ power g n → i ≫ power f m ≠ i ≫ power f n) :=
  ⟨⟨identityMaps, compositeMaps, fun _ => rfl, fun _ _ => rfl, naturals_iff⟩, fun h =>
    ⟨fun n => ⟨steps h.2 n, (Category.assoc _ _ _).symm.trans (places h n)⟩,
      fun _ _ => ⟨coincidence h, fun ne same => ne (coincidence h same)⟩⟩⟩

/-- The sentence after clause 3: a natural numbers object repeats itself only where all do. -/
theorem repeatsLeast {z : T ⟶ N} {s : N ⟶ N} (h : Naturals z s) {m n : ℕ}
    (same : place z s m = place z s n) (Y : C) (j : T ⟶ Y) (g : Y ⟶ Y) :
    place j g m = place j g n := coincidence (h Y j g).choose_spec.1 same

/-! ### cat.numbers.unique -/

/-- cat.numbers.unique.proof. -/
theorem unique {N' : C} {z : T ⟶ N} {s : N ⟶ N} {z' : T ⟶ N'} {s' : N' ⟶ N'} (h : Naturals z s)
    (h' : Naturals z' s') : ∃ u : N ⟶ N', (z ≫ u = z' ∧ s ≫ u = u ≫ s') ∧
      (∀ w : N ⟶ N', z ≫ w = z' ∧ s ≫ w = w ≫ s' → w = u) ∧ IsIso u ∧ Nonempty (N ≅ N') := by
  -- Step 1. Both are initial, so they are isomorphic as sequence objects.
  have initial {M : C} {a : T ⟶ M} {b : M ⟶ M} (k : Naturals a b) :
      Arche.SetQuotients.Initial (⟨M, a, b⟩ : SeqOb T) := fun c => by
    obtain ⟨f, only⟩ := (naturals_iff a b).mp k c
    exact ⟨f, trivial, fun g _ => only g⟩
  obtain ⟨e, _, _⟩ := Arche.SetQuotients.initialIso (initial h) (initial h')
  obtain ⟨_, _, only⟩ := h N' z' s'
  have one (w : N ⟶ N') (hw : z ≫ w = z' ∧ s ≫ w = w ≫ s') : w = e.hom.1 :=
    (only w hw).trans (only e.hom.1 e.hom.2).symm
  -- Step 2. The inverse is an inverse in `C`.
  have back : Inverse e.hom.1 e.inv.1 :=
    ⟨congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
  exact ⟨e.hom.1, e.hom.2, one, (isIso_iff _).mpr ⟨_, back⟩, ⟨⟨_, _, back.1, back.2⟩⟩⟩

/-! ### cat.numbers.non-trivial and cat.numbers.trivial -/

/-- cat.numbers.non-trivial. The successor of zero is not zero. -/
def NonTrivial (z : T ⟶ N) (s : N ⟶ N) : Prop := z ≫ s ≠ z

/-- cat.numbers.trivial, the condition (b). Every object has at most one point. -/
def OnePoint (T : C) : Prop := ∀ (X : C) (x y : T ⟶ X), x = y

/-- Going to 1 after a point is the identity of 1. -/
theorem afterPoint (one : Terminal T) (x : T ⟶ X) (b : X ⟶ T) : x ≫ b = 𝟙 T := sameInto one _ _

/-- Step 1. The sequence object (1, 1, 1). -/
theorem one_iff (T : C) : Naturals (𝟙 T) (𝟙 T) ↔ ∀ (Y : C) (j : T ⟶ Y) (g : Y ⟶ Y), j ≫ g = j := by
  have maps {Y : C} (j : T ⟶ Y) (g : Y ⟶ Y) (u : T ⟶ Y) :
      Maps (𝟙 T) (𝟙 T) j g u ↔ u = j ∧ j ≫ g = j := by
    rw [Maps, Category.id_comp]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h.symm⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h.symm⟩
  constructor
  · intro h Y j g
    obtain ⟨u, hu, _⟩ := h Y j g
    exact ((maps j g u).mp hu).2
  · exact fun h Y j g => ⟨j, (maps j g j).mpr ⟨rfl, h Y j g⟩, fun w hw => ((maps j g w).mp hw).1⟩

/-- Step 1. Clause 1. -/
theorem oneNaturals (one : Terminal T) : Naturals (𝟙 T) (𝟙 T) ↔ OnePoint T := by
  rw [one_iff]
  constructor
  · intro h X x y
    obtain ⟨b, _⟩ := one X
    -- Start at `x` and jump to `y`.
    have stay : x ≫ b ≫ y = x := h X x (b ≫ y)
    rw [← Category.assoc, afterPoint one, Category.id_comp] at stay
    exact stay.symm
  · exact fun h Y j g => h Y _ _

/-- Step 2. (a) implies (b). -/
theorem collapse (one : Terminal T) {z : T ⟶ N} {s : N ⟶ N} (h : Naturals z s) (same : z ≫ s = z) :
    OnePoint T := by
  intro X x y
  obtain ⟨b, _⟩ := one X
  obtain ⟨u, ⟨start, step⟩, _⟩ := h X x (b ≫ y)
  have second : z ≫ s ≫ u = y := by
    rw [step, ← Category.assoc, ← Category.assoc, afterPoint one, Category.id_comp]
  calc
    x = z ≫ u := start.symm
    _ = (z ≫ s) ≫ u := by rw [same]
    _ = y := (Category.assoc _ _ _).trans second

/-- Step 3. (b) implies (c). -/
theorem copyOfOne (one : Terminal T) {z : T ⟶ N} {s : N ⟶ N} (h : Naturals z s) (few : OnePoint T) :
    IsIso z := by
  obtain ⟨u, hu, _, iso, _⟩ := unique ((oneNaturals one).mpr few) h
  have same : u = z := (Category.id_comp u).symm.trans hu.1
  rwa [same] at iso

/-- Step 4. (c) implies (a). -/
theorem unmoved (one : Terminal T) {z : T ⟶ N} {s : N ⟶ N} (iso : IsIso z) : z ≫ s = z := by
  obtain ⟨y, hy⟩ := (isIso_iff z).mp iso
  have round : (z ≫ s) ≫ y = 𝟙 T := sameInto one _ _
  calc
    z ≫ s = ((z ≫ s) ≫ y) ≫ z := by rw [Category.assoc, hy.2, Category.comp_id]
    _ = z := by rw [round, Category.id_comp]

/-- cat.numbers.trivial.proof. -/
theorem trivialNumbers (one : Terminal T) :
    -- 1.
    (Naturals (𝟙 T) (𝟙 T) ↔ ∀ (X : C) (x y : T ⟶ X), x = y) ∧
    -- 2. Conditions (a), (b), (c), and the sentence after the theorem.
    (∀ {N : C} {z : T ⟶ N} {s : N ⟶ N}, Naturals z s →
      (z ≫ s = z ↔ ∀ (X : C) (x y : T ⟶ X), x = y) ∧
      ((∀ (X : C) (x y : T ⟶ X), x = y) ↔ IsIso z) ∧
      (NonTrivial z s ↔ ∃ (X : C) (x y : T ⟶ X), x ≠ y)) ∧
    -- 3.
    ((∀ (Y : C) (e : Y ⟶ Y), e = 𝟙 Y) →
      (∀ (X : C) (x y : T ⟶ X), x = y) ∧ Naturals (𝟙 T) (𝟙 T)) := by
  refine ⟨oneNaturals one, fun {N z s} h => ?_, fun ids => ?_⟩
  · have ab := collapse one h
    have bc := copyOfOne one h
    have ca := unmoved (z := z) (s := s) one
    refine ⟨⟨ab, fun b => ca (bc b)⟩, ⟨bc, fun c => ab (ca c)⟩, ?_⟩
    constructor
    · intro move
      by_contra none
      push Not at none
      exact move (ca (bc none))
    · rintro ⟨X, x, y, ne⟩ same
      exact ne (ab same X x y)
  · -- Step 5.
    have few : OnePoint T := by
      intro Y x y
      obtain ⟨b, _⟩ := one Y
      calc
        x = x ≫ b ≫ y := by rw [ids Y (b ≫ y), Category.comp_id]
        _ = y := by rw [← Category.assoc, afterPoint one, Category.id_comp]
    exact ⟨few, (oneNaturals one).mpr few⟩

/-- An object that is initial and terminal gives every object exactly one point. -/
theorem nullPoints (h : Null T) : (∀ X : C, ∃! _x : T ⟶ X, True) ∧ Naturals (𝟙 T) (𝟙 T) :=
  ⟨fun X => ⟨(h.1 X).choose, trivial, fun y _ => (h.1 X).choose_spec y⟩,
    (oneNaturals h.2).mpr fun _ => sameFrom h.1⟩

/-! ### cat.numbers.infinite-object -/

/-- There are as many different points as natural numbers. -/
def PointInfinite (T X : C) : Prop := ∃ x : ℕ → (T ⟶ X), ∀ m n, m ≠ n → x m ≠ x n

/-- Some arrow sends different points to different points and misses a point. -/
def DedekindInfinite (T X : C) : Prop := ∃ f : X ⟶ X, PointInjective T f ∧ ¬ PointSurjective T f

/-- With at most one point in each object there is no infinite object. -/
theorem neitherInfinite (one : OnePoint T) (X : C) (point : T ⟶ X) :
    ¬ PointInfinite T X ∧ ¬ DedekindInfinite T X :=
  ⟨fun ⟨x, h⟩ => h 0 1 (by decide) (one X _ _), fun ⟨_, _, h⟩ => h fun y => ⟨point, one X _ _⟩⟩

end General

/-! ### Sets -/

section Sets

/-- A set with exactly one member, in any universe. -/
abbrev One : Type u := PUnit.{u + 1}

theorem oneTerminal : Terminal (One : Type u) := (terminalSet _).mpr ⟨.unit, trivial, fun _ _ => rfl⟩

/-- The two equations, read at members. -/
theorem maps_iff {X Y : Type u} (i : X) (f : X → X) (j : Y) (g : Y → Y) (u : X ⟶ Y) :
    Maps (pick One i) (↾f) (pick One j) (↾g) u ↔ u i = j ∧ ∀ x, u (f x) = g (u x) := by
  constructor
  · exact fun h => ⟨types_congr_hom h.1 .unit, fun x => types_congr_hom h.2 x⟩
  · exact fun h => ⟨ConcreteCategory.hom_ext _ _ fun _ => h.1, ConcreteCategory.hom_ext _ _ h.2⟩

/-- A natural numbers object of sets, read at members. -/
theorem setNaturals {N : Type u} (z : N) (s : N → N) : Naturals (pick One z) (↾s) ↔
    ∀ (Y : Type u) (j : Y) (g : Y → Y), ∃! u : N → Y, u z = j ∧ ∀ x, u (s x) = g (u x) := by
  constructor
  · intro h Y j g
    obtain ⟨u, hu, only⟩ := h Y (pick One j) (↾g)
    exact ⟨fun x => u x, (maps_iff z s j g u).mp hu, fun w hw => funext fun x =>
      types_congr_hom (only (↾w) ((maps_iff z s j g (↾w)).mpr hw)) x⟩
  · intro h Y j g
    obtain ⟨u, hu, only⟩ := h Y (j .unit) (fun y => g y)
    have start : j = pick One (j .unit) := (members fun _ => rfl).2 j
    refine ⟨↾u, ?_, fun w hw => ?_⟩
    · rw [start]
      exact (maps_iff z s (j .unit) (fun y => g y) (↾u)).mpr hu
    · rw [start] at hw
      exact ConcreteCategory.hom_ext _ _ fun x =>
        congrFun (only (fun x => w x) ((maps_iff z s (j .unit) (fun y => g y) w).mp hw)) x

/-- Read `place` at the only member of 1. -/
theorem place_value {X : Type u} (i : X) (f : X → X) (n : ℕ) :
    place (pick One i) (↾f) n .unit = f^[n] i := by
  induction n with
  | zero => rw [place_zero]; rfl
  | succ n ih =>
    rw [place_succ, Function.iterate_succ_apply']
    exact congrArg f ih

/-- The ordinary numbers as a set in any universe, and the successor function. -/
abbrev Nums : Type u := ULift.{u} ℕ

def next : Nums.{u} ⟶ Nums.{u} := ↾fun n => ⟨n.down + 1⟩

/-- cat.recursion.iterator, for the present definition. -/
theorem ordinary : Naturals (pick One (⟨0⟩ : Nums.{u})) next := by
  unfold next
  rw [setNaturals]
  intro Y j g
  obtain ⟨r, hr, only⟩ := Arche.Recursion.iterator j g
  exact ⟨fun n => r n.down, ⟨hr.1, fun n => hr.2 n.down⟩, fun w hw => funext fun n =>
    congrFun (only (fun n => w ⟨n⟩) ⟨hw.1, fun n => hw.2 ⟨n⟩⟩) n.down⟩

/-- cat.numbers.sequences, the two dials. -/
theorem dials :
    let large := ↾(fun x : Fin 6 => x + 1)
    let small := ↾(fun x : Fin 3 => x + 1)
    Maps (pick One 0) large (pick One 0) small (↾fun x : Fin 6 => (⟨x.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) ∧
    ¬ ∃ u : Fin 3 ⟶ Fin 6, Maps (pick One 0) small (pick One 0) large u := by
  intro large small
  refine ⟨(maps_iff _ _ _ _ _).mpr ⟨rfl, by decide⟩, ?_⟩
  rintro ⟨u, hu⟩
  -- Three steps lead back to the start on the small dial only.
  have back : place (pick One (0 : Fin 3)) small 3 = place (pick One 0) small 0 :=
    ConcreteCategory.hom_ext _ _ fun _ => by rw [place_value, place_value]; decide
  have value := types_congr_hom (coincidence hu back) .unit
  rw [place_value, place_value] at value
  exact absurd value (by decide)

/-- cat.numbers.unique, the paragraph on sets. -/
theorem onlyIdentity :
    let swap : ℕ → ℕ := Equiv.swap 0 1
    (Function.Bijective swap ∧ swap 0 = 1 ∧ swap 1 = 0 ∧ ∀ n, 2 ≤ n → swap n = n) ∧
    ∀ u : ℕ → ℕ, u 0 = 0 ∧ (∀ n, u (n + 1) = u n + 1) ↔ u = id := by
  refine ⟨⟨(Equiv.swap 0 1).bijective, rfl, rfl, fun n hn =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩, fun u => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨_, _, only⟩ := Arche.Recursion.iterator 0 Nat.succ
    exact (only u h).trans (only id ⟨rfl, fun _ => rfl⟩).symm
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

/-- cat.numbers.non-trivial, the two examples. -/
theorem nonTrivialExamples :
    ((∀ n : Nums.{u}, (next n).down = n.down + 1) ∧ Naturals (pick One (⟨0⟩ : Nums.{u})) next ∧
      NonTrivial (pick One (⟨0⟩ : Nums.{u})) next) ∧
    ∀ {C : Type u} [Category.{v} C] (O : C), (∀ X : C, X = O) → (∀ f : O ⟶ O, f = 𝟙 O) →
      Terminal O ∧ (∀ a : SeqOb O, a = ⟨O, 𝟙 O, 𝟙 O⟩) ∧ Naturals (𝟙 O) (𝟙 O) ∧
        ¬ NonTrivial (𝟙 O) (𝟙 O) := by
  refine ⟨⟨fun _ => rfl, ordinary, fun h => ?_⟩, fun {C _} O obj arr => ?_⟩
  · exact absurd (congrArg ULift.down (types_congr_hom h .unit)) (by decide : (0 + 1 : ℕ) ≠ 0)
  · have top : Terminal O := fun X => by
      obtain rfl := obj X
      exact ⟨𝟙 _, arr⟩
    refine ⟨top, ?_, (oneNaturals top).mpr fun X x y => ?_, fun h => h (Category.comp_id _)⟩
    · rintro ⟨X, i, f⟩
      obtain rfl := obj X
      rw [arr i, arr f]
    · obtain rfl := obj X
      rw [arr x, arr y]

/-- cat.numbers.trivial, the examples. A category with a null object whose identities are not the only
endomorphisms is given by groups and by pointed sets. -/
theorem trivialExamples :
    (∀ {P : Type u} [Preorder P] (t : P), (∀ x, x ≤ t) → Terminal t ∧ Naturals (𝟙 t) (𝟙 t)) ∧
    (∀ E : GrpCat.{u}, (∀ x : E, x = 1) → Terminal E ∧ (∀ G : GrpCat.{u}, ∃! _x : E ⟶ G, True) ∧
      Naturals (𝟙 E) (𝟙 E)) ∧
    (∀ O : Pointed.{u}, (∀ x : O, x = O.point) → Terminal O ∧
      (∀ B : Pointed.{u}, ∃! _x : O ⟶ B, True) ∧ Naturals (𝟙 O) (𝟙 O)) ∧
    ∃ (G : GrpCat.{u}) (e : G ⟶ G), e ≠ 𝟙 G := by
  refine ⟨fun t ht => ?_, fun E hE => ?_, fun O hO => ?_, ?_⟩
  · have top := (terminal_iff t).mpr ht
    exact ⟨top, (oneNaturals top).mpr fun _ _ _ => Subsingleton.elim _ _⟩
  · have null := (trivialGroupExamples.1 E).2.2.mp hE
    exact ⟨null.2, nullPoints null⟩
  · have null := pointedNull O hO
    exact ⟨null.2, nullPoints null⟩
  · exact ⟨Two, GrpCat.ofHom 1, twoDifferent.symm⟩

/-- cat.numbers.infinite-object, the examples. -/
theorem infiniteExamples :
    -- The natural numbers, with the points and the arrow of the text.
    ((∀ m n, m ≠ n → pick One (⟨m⟩ : Nums.{u}) ≠ pick One ⟨n⟩) ∧
      PointInjective One next.{u} ∧
      ¬ (∃ x : (One : Type u) ⟶ Nums.{u}, x ≫ next = pick One ⟨0⟩)) ∧
    (PointInfinite One Nums.{u} ∧ DedekindInfinite One Nums.{u}) ∧
    -- A set with exactly `k` members.
    (∀ (X : Type u) (k : ℕ), Nonempty (X ≃ Fin k) → ¬ PointInfinite One X ∧ ¬ DedekindInfinite One X) ∧
    -- Groups.
    ∀ E : GrpCat.{u}, (∀ x : E, x = 1) → ∀ G : GrpCat.{u}, (∃! _x : E ⟶ G, True) ∧
      ¬ PointInfinite E G ∧ ¬ DedekindInfinite E G := by
  have maps {X Y : Type u} (f : X ⟶ Y) := (sets (t := (.unit : One)) fun _ => rfl).2.2.2.2 f
  have apart : ∀ m n, m ≠ n → pick One (⟨m⟩ : Nums.{u}) ≠ pick One ⟨n⟩ := fun m n ne same =>
    ne (congrArg ULift.down (types_congr_hom same .unit))
  have inj : PointInjective One next.{u} :=
    (maps _).1.mpr fun m n h => congrArg ULift.up (Nat.succ.inj (congrArg ULift.down h))
  have misses : ¬ (∃ x : (One : Type u) ⟶ Nums.{u}, x ≫ next = pick One ⟨0⟩) :=
    fun ⟨x, h⟩ => Nat.succ_ne_zero _ (congrArg ULift.down (types_congr_hom h .unit))
  refine ⟨⟨apart, inj, misses⟩, ⟨⟨_, apart⟩, _, inj, fun h => misses (h _)⟩, ?_, ?_⟩
  · rintro X k ⟨e⟩
    have : Finite X := Finite.of_equiv _ e.symm
    refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨f, hi, ho⟩ => ho ?_⟩
    · refine not_injective_infinite_finite (fun n => x n .unit) fun m n same => ?_
      by_contra ne
      exact hx m n ne (ConcreteCategory.hom_ext _ _ fun _ => same)
    · exact (maps f).2.2.1.mpr (Finite.surjective_of_injective ((maps f).1.mp hi))
  · intro E hE G
    have null := (trivialGroupExamples.1 E).2.2.mp hE
    exact ⟨(nullPoints null).1 G, neitherInfinite (fun _ => sameFrom null.1) G (null.1 G).choose⟩

end Sets

end Arche.Lessons.Category.NumbersObjects
