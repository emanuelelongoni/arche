import Arche.Lessons.Separation
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Subobject.Types

/-! M028. False labels desk 0 and true desk 1. The ambient logic is Lean's.
The internal connectives here are defined by the order of subobject classes. -/
namespace Arche.Receipts

abbrev Record := { U : Set Bool // false ∈ U → true ∈ U }

def noneHere : Record := ⟨∅, by simp⟩
def signed : Record := ⟨{true}, by simp⟩
def both : Record := ⟨Set.univ, by simp⟩

/-- The same forward rule as the topology lesson. Split first at desk 0. -/
theorem listRecords (X : Record) : X = noneHere ∨ X = signed ∨ X = both := by
  rcases (Separation.readings X.val).mp X.property with h | h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr (Subtype.ext h))

def meet (A B : Record) : Record :=
  ⟨A.val ∩ B.val, fun h => ⟨A.property h.1, B.property h.2⟩⟩

def join (A B : Record) : Record :=
  ⟨A.val ∪ B.val, fun h => Or.imp A.property B.property h⟩

theorem meetTest (X A B : Record) : X ≤ meet A B ↔ X ≤ A ∧ X ≤ B :=
  Set.subset_inter_iff

theorem joinTest (X A B : Record) : join A B ≤ X ↔ A ≤ X ∧ B ≤ X :=
  Set.union_subset_iff

theorem bottom (X : Record) : noneHere ≤ X := Set.empty_subset _
theorem top (X : Record) : X ≤ both := Set.subset_univ _
theorem chain : noneHere < signed ∧ signed < both :=
  ⟨⟨bottom _, fun h => (show true ∉ noneHere.val by simp [noneHere])
      ((show signed.val ⊆ noneHere.val from h) rfl)⟩,
   ⟨top _, fun h => (show false ∉ signed.val by simp [signed])
      ((show both.val ⊆ signed.val from h) trivial)⟩⟩

theorem comparable (X Y : Record) : X ≤ Y ∨ Y ≤ X := by
  rcases listRecords X with rfl | rfl | rfl
  · exact .inl (bottom _)
  · rcases listRecords Y with rfl | rfl | rfl
    · exact .inr (bottom _)
    · exact .inl le_rfl
    · exact .inl (top _)
  · exact .inr (top _)

open Classical in
noncomputable def implies (A B : Record) := if A ≤ B then both else B

/-- The failed top test forces the answer down to B. -/
theorem greatest (X A B : Record) : X ≤ implies A B ↔ meet X A ≤ B := by
  have bounds := (meetTest (meet X A) X A).mp le_rfl
  unfold implies
  split
  · rename_i h
    exact ⟨fun _ => bounds.2.trans h, fun _ => top _⟩
  · rename_i h
    refine ⟨fun small => bounds.1.trans small, fun ok => ?_⟩
    rcases comparable X A with xa | ax
    · exact ((meetTest X X A).mpr ⟨le_rfl, xa⟩).trans ok
    · exact (h (((meetTest A X A).mpr ⟨ax, le_rfl⟩).trans ok)).elim

theorem table : implies noneHere noneHere = both ∧ implies noneHere signed = both ∧
    implies noneHere both = both ∧ implies signed noneHere = noneHere ∧
    implies signed signed = both ∧ implies signed both = both ∧
    implies both noneHere = noneHere ∧ implies both signed = signed ∧
    implies both both = both := by
  simp [implies, bottom, top, chain.1.not_ge, chain.2.not_ge, (chain.1.trans chain.2).not_ge]

theorem failure : (signed.valᶜ = {false}) ∧ ¬(false ∈ signed.valᶜ → true ∈ signed.valᶜ) ∧
    implies signed noneHere = noneHere ∧ meet signed (implies signed noneHere) = noneHere ∧
    join signed (implies signed noneHere) = signed ∧ signed < both ∧
    ¬∃ X, meet X signed = noneHere ∧ join signed X = both := by
  have neg := table.2.2.2.1
  refine ⟨Set.ext (fun x => by cases x <;> simp [signed]), by simp [signed], neg, ?_, ?_, chain.2, ?_⟩
  · rw [neg]
    exact Subtype.ext (Set.inter_empty _)
  · rw [neg]
    exact Subtype.ext (Set.union_empty _)
  · rintro ⟨X, misses, covers⟩
    have small := (greatest X signed noneHere).mpr misses.le
    rw [neg] at small
    have short := (joinTest signed signed X).mpr ⟨le_rfl, small.trans (bottom _)⟩
    exact chain.2.not_ge (covers ▸ short : both ≤ signed)


theorem lattice (X A B : Record) :
    (X = noneHere ∨ X = signed ∨ X = both) ∧ (noneHere < signed ∧ signed < both) ∧
    (X ≤ meet A B ↔ X ≤ A ∧ X ≤ B) ∧
    (join A B ≤ X ↔ A ≤ X ∧ B ≤ X) :=
  ⟨listRecords X, chain, meetTest X A B, joinTest X A B⟩

theorem implication (X A B : Record) : (X ≤ implies A B ↔ meet X A ≤ B) ∧
    implies noneHere noneHere = both ∧ implies noneHere signed = both ∧
    implies noneHere both = both ∧ implies signed noneHere = noneHere ∧
    implies signed signed = both ∧ implies signed both = both ∧
    implies both noneHere = noneHere ∧ implies both signed = signed ∧
    implies both both = both := ⟨greatest X A B, table⟩

/-- All parts of the original question together, including the failed proposal. -/
theorem desk (X A B : Record) :
    ((X = noneHere ∨ X = signed ∨ X = both) ∧ (noneHere < signed ∧ signed < both) ∧
      (X ≤ meet A B ↔ X ≤ A ∧ X ≤ B) ∧ (join A B ≤ X ↔ A ≤ X ∧ B ≤ X)) ∧
    ((X ≤ implies A B ↔ meet X A ≤ B) ∧
      implies noneHere noneHere = both ∧ implies noneHere signed = both ∧
      implies noneHere both = both ∧ implies signed noneHere = noneHere ∧
      implies signed signed = both ∧ implies signed both = both ∧
      implies both noneHere = noneHere ∧ implies both signed = signed ∧
      implies both both = both) ∧
    (signed.valᶜ = {false}) ∧ ¬(false ∈ signed.valᶜ → true ∈ signed.valᶜ) ∧
    implies signed noneHere = noneHere ∧ meet signed (implies signed noneHere) = noneHere ∧
    join signed (implies signed noneHere) = signed ∧ signed < both ∧
    ¬∃ C, meet C signed = noneHere ∧ join signed C = both :=
  ⟨lattice X A B, implication X A B, failure⟩

open CategoryTheory ConcreteCategory
universe u

abbrev form : Arrow (Type u) := Arrow.mk (𝟙 PUnit)
def blank : Arrow (Type u) := Arrow.mk (↾(PEmpty.elim : PEmpty → PUnit))

variable {f g : Arrow (Type u)}

theorem sameEnds {X Y : Type u} [Subsingleton Y] (a b : X ⟶ Y) : a = b :=
  ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _

def forget (f : Arrow (Type u)) : f ⟶ form :=
  Arrow.homMk (↾fun _ => PUnit.unit) (↾fun _ => PUnit.unit) rfl

theorem forced (a b : f ⟶ form) : a = b :=
  Arrow.hom_ext a b (sameEnds (Y := PUnit) _ _) (sameEnds (Y := PUnit) _ _)

theorem terminalForm (f : Arrow (Type u)) : ∃! _ : f ⟶ form, True :=
  ⟨forget f, trivial, fun _ _ => forced _ _⟩

def firstProbe (x : f.left) : form ⟶ f :=
  Arrow.homMk (↾fun _ => x) (↾fun _ => f.hom x) rfl

def secondProbe (y : f.right) : blank ⟶ f :=
  Arrow.homMk (↾fun x => PEmpty.elim x) (↾fun _ => y)
    (ConcreteCategory.hom_ext _ _ fun x => PEmpty.elim x)

theorem probes (m : f ⟶ form) : Mono m ↔ Subsingleton f.left ∧ Subsingleton f.right := by
  constructor
  · intro hm
    have unique {Z : Arrow (Type u)} (a b : Z ⟶ f) : a = b :=
      (cancel_mono m).mp (forced _ _)
    constructor
    · exact ⟨fun x y => ConcreteCategory.congr_hom
        (Arrow.hom.congr_left (unique (firstProbe x) (firstProbe y))) PUnit.unit⟩
    · exact ⟨fun x y => ConcreteCategory.congr_hom
        (Arrow.hom.congr_right (unique (secondProbe x) (secondProbe y))) PUnit.unit⟩
  · rintro ⟨hl, hr⟩
    exact ⟨fun a b _ => Arrow.hom_ext a b (sameEnds _ _) (sameEnds _ _)⟩

def support (f : Arrow (Type u)) : Record :=
  ⟨{i | if i then Nonempty f.right else Nonempty f.left},
   fun ⟨x⟩ => ⟨f.hom x⟩⟩

theorem forward (h : f ⟶ g) : support f ≤ support g := by
  intro i
  cases i
  · exact fun ⟨x⟩ => ⟨h.left x⟩
  · exact fun ⟨y⟩ => ⟨h.right y⟩

def readClass : Subobject form.{u} → Record :=
  Subobject.lift (fun {A} _ _ => support A) fun {_ _} _ _ _ _ i _ =>
    le_antisymm (forward i.hom) (forward i.inv)

/-- Send each input to the only possible matching element. -/
theorem factor (S T : Subobject form.{u}) : readClass S ≤ readClass T ↔ S ≤ T := by
  induction S, T using Subobject.ind₂ with
  | @h A B m n hm hn =>
    constructor
    · intro incl
      have right := ((probes n).mp hn).2
      have lefts : Nonempty A.left → Nonempty B.left := @incl false
      have rights : Nonempty A.right → Nonempty B.right := @incl true
      let h : A ⟶ B := Arrow.homMk
        (↾fun x => Classical.choice (lefts ⟨x⟩))
        (↾fun y => Classical.choice (rights ⟨y⟩)) (sameEnds _ _)
      exact Subobject.mk_le_mk_of_comm h (forced _ _)
    · exact fun h => forward (f := A) (g := B) (@Subobject.ofMkLEMk _ _ _ _ _ m n hm hn h)

abbrev placement (U : Record) : Arrow (Type u) :=
  Arrow.mk (↾fun x : {_x : PUnit.{u+1} // false ∈ U.val} =>
    (⟨PUnit.unit, U.property x.property⟩ : {_x : PUnit.{u+1} // true ∈ U.val}))

def realise (U : Record) : Subobject form.{u} :=
  let m := forget (placement U)
  have : Mono m := (probes m).mpr ⟨by change Subsingleton {_x : PUnit.{u+1} // false ∈ U.val}; infer_instance,
    by change Subsingleton {_x : PUnit.{u+1} // true ∈ U.val}; infer_instance⟩
  Subobject.mk m

theorem realise_support (U : Record) : readClass (realise.{u} U) = U := by
  apply Subtype.ext
  apply Set.ext
  intro i
  cases i <;> exact ⟨fun ⟨x⟩ => x.property, fun h => ⟨⟨PUnit.unit, h⟩⟩⟩

def records : Subobject form.{u} ≃o Record where
  toFun := readClass
  invFun := realise
  right_inv := realise_support
  left_inv := fun _S =>
    le_antisymm ((factor _ _).mp (realise_support _).le) ((factor _ _).mp (realise_support _).ge)
  map_rel_iff' := factor _ _

theorem place_le (A B : Record) : realise.{u} A ≤ realise B ↔ A ≤ B := by
  rw [← factor, realise_support, realise_support]

theorem extremes : (∀ X : Subobject form.{u}, realise noneHere ≤ X ∧ X ≤ realise both) ∧
    realise.{u} noneHere < realise signed := by
  refine ⟨fun X => ?_, ⟨(place_le _ _).mpr chain.1.le, fun h => chain.1.not_ge ((place_le _ _).mp h)⟩⟩
  rw [← factor, ← factor X, realise_support, realise_support]
  exact ⟨bottom _, top _⟩

theorem transport (X A B : Subobject form.{u}) :
    (X ≤ realise (meet (records A) (records B)) ↔ X ≤ A ∧ X ≤ B) ∧
    (realise (join (records A) (records B)) ≤ X ↔ A ≤ X ∧ B ≤ X) ∧
    (X ≤ realise (implies (records A) (records B)) ↔
      realise (meet (records X) (records A)) ≤ B) := by
  simp only [← factor, realise_support, meetTest, joinTest, greatest]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Direct route. For either nonempty candidate the signed class itself
is a nonempty lower bound. No implication calculation is used. -/
theorem excludedDirect : (∀ X : Subobject form.{u},
    X ≤ realise noneHere ↔ (∀ Y, Y ≤ X → Y ≤ realise signed → Y ≤ realise noneHere)) ∧
    (∀ X : Subobject form.{u}, realise signed ≤ X ∧ realise noneHere ≤ X ↔ realise signed ≤ X) ∧
    realise.{u} signed < realise both := by
  refine ⟨?_, fun X => ⟨And.left, fun h => ⟨h, (extremes.1 X).1⟩⟩,
    ⟨(place_le _ _).mpr chain.2.le, fun h => chain.2.not_ge ((place_le _ _).mp h)⟩⟩
  intro X
  refine ⟨fun h _ y _ => y.trans h, fun h => ?_⟩
  have ruleOut (p : realise signed ≤ X) : False :=
    extremes.2.not_ge (h (realise signed) p le_rfl)
  rcases listRecords (readClass X) with empty | middle | full
  · rw [← factor, realise_support, empty]
  · exact (ruleOut ((factor _ _).mp (by rw [realise_support, middle]))).elim
  · exact (ruleOut ((factor _ _).mp (by rw [realise_support, full]; exact top _))).elim

/-- Greatest disjoint class, least upper bound, and the missing desk. -/
theorem excluded : (∀ X : Subobject form.{u},
    X ≤ realise noneHere ↔ (∀ Y, Y ≤ X → Y ≤ realise signed → Y ≤ realise noneHere)) ∧
    (∀ X : Subobject form.{u}, realise signed ≤ X ∧ realise noneHere ≤ X ↔ realise signed ≤ X) ∧
    realise.{u} signed < realise both := by
  refine ⟨?_, fun X => ⟨And.left, fun h => ⟨h, ((place_le _ _).mpr (bottom _)).trans h⟩⟩,
    ⟨(place_le _ _).mpr chain.2.le, fun h => chain.2.not_ge ((place_le _ _).mp h)⟩⟩
  intro X
  refine ⟨fun h _ y _ => y.trans h, fun h => ?_⟩
  let Z := meet (readClass X) signed
  have bounds := (meetTest Z (readClass X) signed).mp le_rfl
  have low := h (realise Z) ((factor _ _).mp (by rw [realise_support]; exact bounds.1))
    ((place_le _ _).mpr bounds.2)
  have small := (greatest (readClass X) signed noneHere).mpr ((place_le _ _).mp low)
  rw [table.2.2.2.1] at small
  exact (factor _ _).mp (by rw [realise_support]; exact small)


noncomputable def classicalOrder (D : Type u) : Subobject D ≃o Set D :=
  Types.subobjectEquivSet D

/-- The order equivalence takes the class of any monic to its actual range,
even though Mathlib may choose a different representative for that class. -/
theorem imageOfMono {D S : Type u} (i : S ⟶ D) [Mono i] :
    classicalOrder D (Subobject.mk i) = Set.range i := by
  change Set.range (Subobject.mk i).arrow = Set.range i
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Subobject.underlyingIso i).hom x,
      ConcreteCategory.congr_hom (Subobject.underlyingIso_hom_comp_eq_mk i) x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Subobject.underlyingIso i).inv x,
      ConcreteCategory.congr_hom (Subobject.underlyingIso_arrow i) x⟩

theorem classicalCase {D : Type u} (A B X : Set D) :
    (X ⊆ Aᶜ ∪ B ↔ X ∩ A ⊆ B) ∧ A ∩ Aᶜ = ∅ ∧ A ∪ Aᶜ = Set.univ := by
  refine ⟨Iff.intro ?rev ?fwd, ?_, ?_⟩
  case fwd =>
    intro ok x hx
    by_cases h : x ∈ A
    · exact .inr (ok ⟨hx, h⟩)
    · exact .inl h
  case rev =>
    intro h x hx
    exact (h hx.1).resolve_left (fun hn => hn hx.2)
  · exact Set.eq_empty_of_forall_notMem fun _ h => h.2 h.1
  · exact Set.eq_univ_of_forall fun x => Classical.em (x ∈ A)


theorem setNegative {D : Type u} (A X : Set D) :
    (X ⊆ Aᶜ ↔ X ∩ A ⊆ ∅) ∧ A ∩ Aᶜ = ∅ ∧ A ∪ Aᶜ = Set.univ := by
  simpa only [Set.union_empty] using classicalCase A ∅ X

inductive Stage | b | s | r
open Stage

def Persists (U : Set Stage) : Prop := b ∈ U → s ∈ U ∧ r ∈ U

def Negative (A N : Set Stage) : Prop :=
  Persists A ∧ Persists N ∧ N ∩ A = ∅ ∧ ∀ X, Persists X → X ∩ A = ∅ → X ⊆ N

/-- At each step disjointness rules out one end, persistence rules out b. -/
theorem fork : Negative {s} {r} ∧ Negative {r} {s} ∧
    ({s} : Set Stage) ∪ {r} = {s, r} ∧ b ∉ (({s} : Set Stage) ∪ {r}) := by
  refine ⟨⟨by simp [Persists], by simp [Persists], ?_, ?_⟩,
    ⟨by simp [Persists], by simp [Persists], ?_, ?_⟩, by ext i; cases i <;> simp, by simp⟩
  · ext i
    cases i <;> simp
  · intro X keep misses i hi
    have no : s ∉ X := fun hs => (Set.notMem_empty s) (misses ▸ (show s ∈ X ∩ {s} from ⟨hs, rfl⟩))
    cases i with
    | b => exact (no (keep hi).1).elim
    | s => exact (no hi).elim
    | r => rfl
  · ext i
    cases i <;> simp
  · intro X keep misses i hi
    have no : r ∉ X := fun hr => (Set.notMem_empty r) (misses ▸ (show r ∈ X ∩ {r} from ⟨hr, rfl⟩))
    cases i with
    | b => exact (no (keep hi).2).elim
    | r => exact (no hi).elim
    | s => rfl

end Arche.Receipts
