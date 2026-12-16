import Arche.Lessons.Category.PairCodes
import Arche.Lessons.Category.Forks
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

/-! M021. Smith's Theorem 98. In the reading, a ≫ f is written f ∘ a. -/

namespace Arche.Ferry

open CategoryTheory

universe u v

section
variable {C : Type u} [Category.{v} C] {X Y Z P E : C}

def Equalises (h k : P ⟶ Z) (e : E ⟶ P) : Prop :=
  e ≫ h = e ≫ k ∧ ∀ (T : C) (u : T ⟶ P), u ≫ h = u ≫ k →
    ∃! v : T ⟶ E, v ≫ e = u

/-- Smith 69, first clause. The common composite is itself a fork. -/
theorem cancel {h k : P ⟶ Z} {e : E ⟶ P} (he : Equalises h k e) :
    ∀ (T : C) (a b : T ⟶ E), a ≫ e = b ≫ e → a = b := by
  intro T a b hab
  have fork : (a ≫ e) ≫ h = (a ≫ e) ≫ k := by
    rw [Category.assoc, he.1, Category.assoc]
  exact (he.2 T (a ≫ e) fork).unique rfl hab.symm

/-- Return both legs and the diagonal. Only the two legs enter uniqueness. -/
theorem square (f : X ⟶ Z) (g : Y ⟶ Z) {l : P ⟶ X} {r : P ⟶ Y} {e : E ⟶ P}
    (hp : PairCodes.Binary l r) (he : Equalises (l ≫ f) (r ≫ g) e) :
    (e ≫ l) ≫ f = (e ≫ r) ≫ g ∧
    ∀ (T : C) (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
      ∃! v : T ⟶ E, v ≫ e ≫ l = a ∧ v ≫ e ≫ r = b ∧ v ≫ (e ≫ l) ≫ f = a ≫ f := by
  refine ⟨by rw [Category.assoc, Category.assoc]; exact he.1, ?_⟩
  intro T a b agree
  obtain ⟨u, ⟨ha, hb⟩, only⟩ := hp T a b
  have fork : u ≫ l ≫ f = u ≫ r ≫ g := by
    rw [← Category.assoc, ha, ← Category.assoc, hb, agree]
  obtain ⟨v, lift, _⟩ := he.2 T u fork
  have va : v ≫ e ≫ l = a := by rw [← Category.assoc, lift, ha]
  have vb : v ≫ e ≫ r = b := by rw [← Category.assoc, lift, hb]
  refine ⟨v, ⟨va, vb, by rw [← Category.assoc, va]⟩, ?_⟩
  rintro w ⟨wa, wb, _⟩
  have forced : w ≫ e = u :=
    only _ ⟨(Category.assoc _ _ _).trans wa, (Category.assoc _ _ _).trans wb⟩
  exact cancel he T w v (forced.trans lift.symm)

/-- Global statement, quantifying over the two available constructions. -/
theorem everyCorner
    (products : ∀ X Y : C, ∃ (P : C) (l : P ⟶ X) (r : P ⟶ Y), PairCodes.Binary l r)
    (forks : ∀ (A B : C) (h k : A ⟶ B), ∃ (E : C) (e : E ⟶ A), Equalises h k e) :
    ∀ (X Y Z : C) (f : X ⟶ Z) (g : Y ⟶ Z),
    ∃ (E : C) (p : E ⟶ X) (q : E ⟶ Y), p ≫ f = q ≫ g ∧
      ∀ (T : C) (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
        ∃! v : T ⟶ E, v ≫ p = a ∧ v ≫ q = b := by
  intro X Y Z f g
  obtain ⟨P, l, r, hp⟩ := products X Y
  obtain ⟨E, e, he⟩ := forks P Z (l ≫ f) (r ≫ g)
  obtain ⟨comm, solve⟩ := square f g hp he
  refine ⟨E, e ≫ l, e ≫ r, comm, ?_⟩
  intro T a b h
  obtain ⟨v, ⟨va, vb, _⟩, only⟩ := solve T a b h
  refine ⟨v, ⟨va, vb⟩, ?_⟩
  rintro w ⟨wa, wb⟩
  exact only w ⟨wa, wb, by rw [← Category.assoc, wa]⟩
end

section
variable {X Y Z : Type u} (f : X → Z) (g : Y → Z)

abbrev Tickets := {xy : X × Y // f xy.1 = g xy.2}

def train (xy : Tickets f g) : X := xy.val.1
def sailing (xy : Tickets f g) : Y := xy.val.2

/-- On the product the two lookups are parallel. This is the M019 inclusion. -/
theorem agreement :
    let r : X × Y → Z := fun xy => f xy.1
    let s : X × Y → Z := fun xy => g xy.2
    r ∘ Forks.includeRow r s = s ∘ Forks.includeRow r s ∧
    ∀ (T : Type u) (t : T → X × Y), r ∘ t = s ∘ t →
      ∃! v : T → Tickets f g, Forks.includeRow r s ∘ v = t :=
  Forks.equaliser _ _

theorem book :
    f ∘ train f g = g ∘ sailing f g ∧
    ∀ (T : Type u) (a : T → X) (b : T → Y), f ∘ a = g ∘ b →
      ∃! v : T → Tickets f g, train f g ∘ v = a ∧ sailing f g ∘ v = b := by
  refine ⟨(agreement f g).1, ?_⟩
  intro T a b agree
  let v : T → Tickets f g := fun t => ⟨(a t, b t), congrFun agree t⟩
  refine ⟨v, ⟨rfl, rfl⟩, ?_⟩
  rintro w ⟨wa, wb⟩
  exact funext fun t => Subtype.ext (Prod.ext (congrFun wa t) (congrFun wb t))

theorem noSlot : IsEmpty (Tickets f g) ↔ ¬ ∃ z, z ∈ Set.range f ∧ z ∈ Set.range g := by
  constructor
  · rintro empty ⟨z, ⟨x, hx⟩, y, hy⟩
    exact empty.false ⟨(x, y), hx.trans hy.symm⟩
  · intro disjoint
    refine ⟨fun ticket => disjoint ?_⟩
    exact ⟨g ticket.val.2, ⟨ticket.val.1, ticket.property⟩, ticket.val.2, rfl⟩

theorem noTrain (z : Z) :
    IsEmpty (Tickets f (fun _ : PUnit.{u+1} => z)) ↔ z ∉ Set.range f := by
  rw [noSlot]
  constructor
  · exact fun h hz => h ⟨z, hz, PUnit.unit, rfl⟩
  · rintro h ⟨_, hx, _, rfl⟩
    exact h hx

theorem emptyTour (empty : IsEmpty (Tickets f g)) (T : Type u) :
    (∃ (a : T → X) (b : T → Y), f ∘ a = g ∘ b) ↔ IsEmpty T := by
  constructor
  · rintro ⟨a, b, agree⟩
    obtain ⟨v, _⟩ := ((book f g).2 T a b agree).exists
    exact ⟨fun t => empty.false (v t)⟩
  · intro h
    exact ⟨fun t => (h.false t).elim, fun t => (h.false t).elim,
      funext fun t => (h.false t).elim⟩
end

inductive Station | ash | beech | cedar
inductive Slot | dawn | noon | dusk

open Station Slot

def arrival : Station → Slot
  | ash => dawn
  | beech | cedar => noon
def atTime (z : Slot) (_ : PUnit.{1}) := z

theorem lostTrain : arrival beech = arrival cedar ∧ arrival beech = noon ∧ beech ≠ cedar ∧
    ¬ Function.Injective (fun t : Tickets arrival (atTime noon) => arrival t.val.1) := by
  refine ⟨rfl, rfl, (by intro h; cases h), ?_⟩
  intro inj
  have bad := @inj ⟨(beech, PUnit.unit), rfl⟩ ⟨(cedar, PUnit.unit), rfl⟩ rfl
  cases bad

theorem timetable : (∀ x y, arrival x = atTime noon y ↔
    (x, y) = (beech, PUnit.unit) ∨ (x, y) = (cedar, PUnit.unit)) ∧
    arrival ash ≠ atTime noon PUnit.unit ∧
    IsEmpty (Tickets arrival (atTime dusk)) := by
  refine ⟨?_, (by intro h; cases h), (noTrain arrival dusk).2 ?_⟩
  · intro x y
    cases y
    cases x <;> simp [arrival, atTime]
  · rintro ⟨x, hx⟩
    cases x <;> cases hx

section
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
    (f : X →* Z) (g : Y →* Z)

def matching : Subgroup (X × Y) where
  carrier := {xy | f xy.1 = g xy.2}
  one_mem' := (map_one f).trans (map_one g).symm
  mul_mem' := by
    intro x y hx hy
    change f x.1 = g x.2 at hx
    change f y.1 = g y.2 at hy
    change f (x.1 * y.1) = g (x.2 * y.2)
    rw [map_mul, hx, hy, map_mul]
  inv_mem' := by
    intro x hx
    change f x.1 = g x.2 at hx
    change f x.1⁻¹ = g x.2⁻¹
    rw [map_inv, hx, map_inv]

theorem permanent : (1, 1) ∈ matching f g := (matching f g).one_mem

def left := (MonoidHom.fst X Y).comp (matching f g).subtype
def right := (MonoidHom.snd X Y).comp (matching f g).subtype

theorem groupSquare :
    f.comp (left f g) = g.comp (right f g) ∧
    ∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.comp a = g.comp b →
      ∃! v : T →* matching f g, (left f g).comp v = a ∧ (right f g).comp v = b := by
  refine ⟨MonoidHom.ext fun xy => xy.property, ?_⟩
  intro T _ a b agree
  have lands (t : T) : (a t, b t) ∈ matching f g := DFunLike.congr_fun agree t
  let v : T →* matching f g :=
    { toFun := fun t => ⟨(a t, b t), lands t⟩
      map_one' := Subtype.ext (Prod.ext (map_one a) (map_one b))
      map_mul' := fun t s => Subtype.ext (Prod.ext (map_mul a t s) (map_mul b t s)) }
  refine ⟨v, ⟨rfl, rfl⟩, ?_⟩
  rintro w ⟨wa, wb⟩
  exact MonoidHom.ext fun t => Subtype.ext
    (Prod.ext (DFunLike.congr_fun wa t) (DFunLike.congr_fun wb t))

/-- The kernel itself, with the singleton source drawn on the right. -/
theorem kernelSquare [Subsingleton Y] :
    f.comp f.ker.subtype = g.comp (1 : f.ker →* Y) ∧
    ∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.comp a = g.comp b →
      ∃! v : T →* f.ker, f.ker.subtype.comp v = a ∧ (1 : f.ker →* Y).comp v = b := by
  have fixed (y : Y) : g y = 1 := (congrArg g (Subsingleton.elim y 1)).trans (map_one g)
  refine ⟨MonoidHom.ext fun x => (MonoidHom.mem_ker.mp x.property).trans (fixed 1).symm, ?_⟩
  intro T _ a b agree
  have lands (t : T) : a t ∈ f.ker :=
    MonoidHom.mem_ker.mpr ((DFunLike.congr_fun agree t).trans (fixed (b t)))
  refine ⟨a.codRestrict f.ker lands, ⟨rfl, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩, ?_⟩
  rintro w ⟨wa, _⟩
  exact MonoidHom.ext fun t => Subtype.ext (DFunLike.congr_fun wa t)
end


/-- The list challenge: all tickets, the failed recovery test and the general criterion. -/
theorem listAnswer :
    (∀ x y, arrival x = atTime noon y ↔
      (x, y) = (beech, PUnit.unit) ∨ (x, y) = (cedar, PUnit.unit)) ∧
    ¬ Function.Injective (fun t : Tickets arrival (atTime noon) => arrival t.val.1) ∧
    arrival ash ≠ atTime noon PUnit.unit ∧ IsEmpty (Tickets arrival (atTime dusk)) ∧
    ∀ {X Y Z : Type u} (f : X → Z) (g : Y → Z),
      IsEmpty (Tickets f g) ↔ ¬ ∃ z, z ∈ Set.range f ∧ z ∈ Set.range g :=
  ⟨timetable.1, lostTrain.2.2.2, timetable.2.1, timetable.2.2, noSlot⟩

theorem tourAnswer {X Y Z : Type u} (f : X → Z) (g : Y → Z) :
    f ∘ train f g = g ∘ sailing f g ∧
    (∀ (T : Type u) (a : T → X) (b : T → Y), f ∘ a = g ∘ b →
      ∃! v : T → Tickets f g, train f g ∘ v = a ∧ sailing f g ∘ v = b) ∧
    (IsEmpty (Tickets f g) ↔ ¬ ∃ z, z ∈ Set.range f ∧ z ∈ Set.range g) ∧
    (∀ z : Z, IsEmpty (Tickets f (fun _ : PUnit.{u+1} => z)) ↔ z ∉ Set.range f) ∧
    (IsEmpty (Tickets f g) → ∀ T : Type u,
      (∃ (a : T → X) (b : T → Y), f ∘ a = g ∘ b) ↔ IsEmpty T) :=
  ⟨(book f g).1, (book f g).2, noSlot f g, noTrain f, emptyTour f g⟩

theorem groupAnswer {X Y Z : Type u} [Group X] [Group Y] [Group Z]
    (f : X →* Z) (g : Y →* Z) :
    (1, 1) ∈ matching f g ∧
    f.comp (left f g) = g.comp (right f g) ∧
    (∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.comp a = g.comp b →
      ∃! v : T →* matching f g, (left f g).comp v = a ∧ (right f g).comp v = b) ∧
    (Subsingleton Y →
      f.comp f.ker.subtype = g.comp (1 : f.ker →* Y) ∧
      ∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.comp a = g.comp b →
        ∃! v : T →* f.ker, f.ker.subtype.comp v = a ∧ (1 : f.ker →* Y).comp v = b) :=
  ⟨permanent f g, (groupSquare f g).1, (groupSquare f g).2, fun _ => kernelSquare f g⟩

theorem backAtDusk :
    (∀ {X Y Z : Type u} [Group X] [Group Y] [Group Z] (f : X →* Z) (g : Y →* Z),
      (1, 1) ∈ matching f g) ∧
    IsEmpty (Tickets arrival (atTime dusk)) ∧
    ∀ T : Type,
      ((∃ (a : T → Station) (b : T → PUnit.{1}), arrival ∘ a = atTime dusk ∘ b) ↔
        IsEmpty T) ∧
      ∀ (a : T → Station) (b : T → PUnit.{1}), arrival ∘ a = atTime dusk ∘ b →
        ∃! v : T → Tickets arrival (atTime dusk),
          train arrival (atTime dusk) ∘ v = a ∧ sailing arrival (atTime dusk) ∘ v = b :=
  ⟨fun f g => permanent f g, timetable.2.2, fun T =>
    ⟨emptyTour arrival (atTime dusk) timetable.2.2 T, (book arrival (atTime dusk)).2 T⟩⟩

end Arche.Ferry
