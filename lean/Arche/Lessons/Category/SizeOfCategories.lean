import Arche.Lessons.Category.ConcreteCategories
import Mathlib.SetTheory.ZFC.Basic

/-!
Collections and functions that are too large to be sets (issue 489). The sets are the elements of
Mathlib's type `ZFSet`, a model of the axioms of Zermelo and Fraenkel with choice. Its operations used
below are the unordered pair, the union `⋃₀`, the power set, separation `ZFSet.sep`, replacement
`ZFSet.range`, and foundation in the form `ZFSet.mem_irrefl`. Its lemmas on universal sets, ordered
pairs, ordinals and smallness of classes are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SizeOfCategories

open Arche.Lessons.Category.Thin Arche.Lessons.Category.ConcreteCategories
open scoped ZFSet

universe u

/-- cat.size.russell.proof steps 1 and 2. No statement is equivalent to its negation. -/
theorem no_negation {p : Prop} (h : p ↔ ¬ p) : False :=
  have hn : ¬ p := fun hp => h.mp hp hp
  hn (h.mpr hn)

/-- cat.size.russell.proof step 1, for any relation `E` read as membership. No axiom is used. -/
theorem no_russell {V : Type u} (E : V → V → Prop) : ¬ ∃ R, ∀ x, E x R ↔ ¬ E x x :=
  fun ⟨R, h⟩ => no_negation (h R)

/-- cat.size.russell.proof step 2. The set `{x ∈ A : x ∉ x}` is not an element of `A`. -/
theorem missed (A : ZFSet.{u}) : A.sep (fun x => x ∉ x) ∉ A := by
  intro h
  apply no_negation (p := A.sep (fun x => x ∉ x) ∈ A.sep fun x => x ∉ x)
  exact ZFSet.mem_sep.trans ⟨fun k => k.2, fun k => ⟨h, k⟩⟩

/-- cat.size.russell.proof step 2. -/
theorem no_set_of_all (A : ZFSet.{u}) : ¬ ∀ x, x ∈ A := fun h => missed A (h _)

/-- cat.size.russell.proof step 3. The union would contain every set. -/
theorem no_set_of_singletons (S : ZFSet.{u}) : ¬ ∀ x : ZFSet.{u}, {x} ∈ S := by
  intro h
  apply no_set_of_all (⋃₀ S)
  intro x
  exact ZFSet.mem_sUnion.mpr ⟨{x}, h x, ZFSet.mem_singleton.mpr rfl⟩

/-- cat.size.russell.proof steps 1–3. Part 1 holds for every relation on every type. -/
theorem russell :
    (∀ (V : Type u) (E : V → V → Prop), ¬ ∃ R, ∀ x, E x R ↔ ¬ E x x) ∧
    (¬ ∃ R : ZFSet.{u}, ∀ x, x ∈ R ↔ x ∉ x) ∧
    (∀ A : ZFSet.{u}, A.sep (fun x => x ∉ x) ∉ A) ∧ (∀ A : ZFSet.{u}, ¬ ∀ x, x ∈ A) ∧
    ∀ S : ZFSet.{u}, ¬ ∀ x : ZFSet.{u}, {x} ∈ S :=
  ⟨fun _ => no_russell, no_russell _, missed, no_set_of_all, no_set_of_singletons⟩

/-- cat.size.no-graph. Kuratowski's pair {{x}, {x, y}}. -/
def kpair (x y : ZFSet.{u}) : ZFSet.{u} := {{x}, {x, y}}

theorem mem_kpair {x y z : ZFSet.{u}} : z ∈ kpair x y ↔ z = {x} ∨ z = {x, y} := ZFSet.mem_pair

/-- cat.size.no-graph.proof step 1. The first entry lies in the union of the union. -/
theorem first_entry {B x y : ZFSet.{u}} (h : kpair x y ∈ B) : x ∈ ⋃₀ (⋃₀ B) := by
  have single : ({x} : ZFSet.{u}) ∈ ⋃₀ B :=
    ZFSet.mem_sUnion.mpr ⟨kpair x y, h, mem_kpair.mpr (Or.inl rfl)⟩
  exact ZFSet.mem_sUnion.mpr ⟨{x}, single, ZFSet.mem_singleton.mpr rfl⟩

/-- cat.size.no-graph.proof step 2. -/
theorem no_graph_of_rule (F : ZFSet.{u} → ZFSet.{u}) (B : ZFSet.{u}) :
    ¬ ∀ x, kpair x (F x) ∈ B :=
  fun h => no_set_of_all (⋃₀ (⋃₀ B)) fun x => first_entry (h x)

/-- cat.size.no-graph, part 3. Every element of an element is an element. -/
def Transitive (a : ZFSet.{u}) : Prop := ∀ b ∈ a, ∀ c ∈ b, c ∈ a

/-- cat.size.no-graph, part 3. A transitive set with transitive elements. -/
def Ordinal (a : ZFSet.{u}) : Prop := Transitive a ∧ ∀ b ∈ a, Transitive b

/-- cat.size.no-graph.proof step 4, first item. -/
theorem element_ordinal {a b : ZFSet.{u}} (ha : Ordinal a) (hb : b ∈ a) : Ordinal b :=
  ⟨ha.2 b hb, fun c hc => ha.2 c (ha.1 b hb c hc)⟩

/-- cat.size.no-graph.proof step 4. The set of all ordinals would be an element of itself. -/
theorem no_set_of_ordinals (C : ZFSet.{u}) : ¬ ∀ a, Ordinal a → a ∈ C := by
  intro h
  let W : ZFSet.{u} := C.sep Ordinal
  have mem (a : ZFSet.{u}) : a ∈ W ↔ Ordinal a :=
    ZFSet.mem_sep.trans ⟨fun k => k.2, fun k => ⟨h a k, k⟩⟩
  have transitive : Transitive W := fun b hb c hc =>
    (mem c).mpr (element_ordinal ((mem b).mp hb) hc)
  have ordinal : Ordinal W := ⟨transitive, fun b hb => ((mem b).mp hb).1⟩
  exact ZFSet.mem_irrefl W ((mem W).mpr ordinal)

/-- cat.size.no-graph.proof step 4. The first entries would include every ordinal. -/
theorem no_successor_graph (B : ZFSet.{u}) : ¬ ∀ a, Ordinal a → kpair a (a ∪ {a}) ∈ B :=
  fun h => no_set_of_ordinals (⋃₀ (⋃₀ B)) fun a ha => first_entry (h a ha)

/-- cat.size.no-graph.proof step 5. Over one set the pairs lie in an iterated power set. -/
theorem inside (A : ZFSet.{u}) :
    (∃ G : ZFSet.{u}, ∀ z, z ∈ G ↔ ∃ x ∈ A, z = kpair x {x}) ∧
    ∃ G : ZFSet.{u}, ∀ z, z ∈ G ↔ ∃ x ∈ A, ∃ y ∈ A, x ∈ y ∧ z = kpair x y := by
  have bound {C x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) :
      kpair x y ∈ ZFSet.powerset (ZFSet.powerset C) := by
    refine ZFSet.mem_powerset.mpr fun z hz => ZFSet.mem_powerset.mpr fun t ht => ?_
    rcases mem_kpair.mp hz with rfl | rfl
    · exact ZFSet.mem_singleton.mp ht ▸ hx
    · rcases ZFSet.mem_pair.mp ht with rfl | rfl
      exacts [hx, hy]
  constructor
  · refine ⟨(ZFSet.powerset (ZFSet.powerset (A ∪ ZFSet.powerset A))).sep
      fun z => ∃ x ∈ A, z = kpair x {x}, fun z => ZFSet.mem_sep.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨x, hx, rfl⟩ := h
    refine bound (ZFSet.mem_union.mpr (Or.inl hx)) (ZFSet.mem_union.mpr (Or.inr ?_))
    exact ZFSet.mem_powerset.mpr fun t ht => ZFSet.mem_singleton.mp ht ▸ hx
  · refine ⟨(ZFSet.powerset (ZFSet.powerset A)).sep
      fun z => ∃ x ∈ A, ∃ y ∈ A, x ∈ y ∧ z = kpair x y,
      fun z => ZFSet.mem_sep.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨x, hx, y, hy, _, rfl⟩ := h
    exact bound hx hy

/-- cat.size.no-graph.proof steps 1–5. -/
theorem no_graph :
    (∀ (F : ZFSet.{u} → ZFSet.{u}) (B : ZFSet.{u}), ¬ ∀ x, kpair x (F x) ∈ B) ∧
    (∀ B : ZFSet.{u}, ¬ ∀ x y : ZFSet.{u}, x ∈ y → kpair x y ∈ B) ∧
    (∀ B : ZFSet.{u}, ¬ ∀ a, Ordinal a → kpair a (a ∪ {a}) ∈ B) ∧
    (∀ C : ZFSet.{u}, ¬ ∀ a, Ordinal a → a ∈ C) ∧
    ∀ A : ZFSet.{u}, (∃ G : ZFSet.{u}, ∀ z, z ∈ G ↔ ∃ x ∈ A, z = kpair x {x}) ∧
      ∃ G : ZFSet.{u}, ∀ z, z ∈ G ↔ ∃ x ∈ A, ∃ y ∈ A, x ∈ y ∧ z = kpair x y :=
  ⟨no_graph_of_rule, fun B h => no_graph_of_rule (fun x => {x}) B fun x =>
    h x {x} (ZFSet.mem_singleton.mpr rfl), no_successor_graph, no_set_of_ordinals, inside⟩

section Codes

/-- cat.size.graph-codes. Both entries can be recovered. -/
def IsPairing (p : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ x y x' y', p x y = p x' y' → x = x' ∧ y = y'

/-- The elements of a set. -/
abbrev El (X : ZFSet.{u}) : Type (u + 1) := {x : ZFSet.{u} // x ∈ X}

/-- cat.size.graph-codes.proof step 1. The code, by replacement. -/
noncomputable def code (p : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) {X Y : ZFSet.{u}}
    (f : El X → El Y) : ZFSet.{u} :=
  have : Small.{u} (El X) := ZFSet.small_coe X
  ZFSet.range fun x : El X => p x.1 (f x).1

variable {p : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {X Y : ZFSet.{u}}

theorem mem_code (f : El X → El Y) (z : ZFSet.{u}) : z ∈ code p f ↔ ∃ x : El X, p x.1 (f x).1 = z :=
  have : Small.{u} (El X) := ZFSet.small_coe X
  ZFSet.mem_range

/-- cat.size.graph-codes.proof step 1. The value is the only second entry that occurs. -/
theorem read_code (hp : IsPairing p) (f : El X → El Y) (x : El X) (y : ZFSet.{u}) :
    p x.1 y ∈ code p f ↔ y = (f x).1 := by
  rw [mem_code]
  constructor
  · rintro ⟨x', h⟩
    obtain ⟨hx, hy⟩ := hp _ _ _ _ h
    rw [← hy, Subtype.ext hx]
  · rintro rfl
    exact ⟨x, rfl⟩

/-- cat.size.graph-codes.proof step 1. A function is determined by its code. -/
theorem code_injective (hp : IsPairing p) (f g : El X → El Y) (h : code p f = code p g) : f = g := by
  funext x
  apply Subtype.ext
  have : p x.1 (f x).1 ∈ code p f := (read_code hp f x _).mpr rfl
  rw [h] at this
  exact (read_code hp g x _).mp this

/-- cat.size.graph-codes.proof step 2. Read `x` as the only common element, and then `y`. -/
theorem kuratowski : IsPairing kpair.{u} := by
  intro x y x' y' h
  have common (x y c : ZFSet.{u}) : (∀ m ∈ kpair x y, c ∈ m) ↔ c = x := by
    constructor
    · exact fun k => ZFSet.mem_singleton.mp (k {x} (mem_kpair.mpr (Or.inl rfl)))
    · rintro rfl m hm
      rcases mem_kpair.mp hm with rfl | rfl
      exacts [ZFSet.mem_singleton.mpr rfl, ZFSet.mem_pair.mpr (Or.inl rfl)]
  have elements (x y c : ZFSet.{u}) : (∃ m ∈ kpair x y, c ∈ m) ↔ c = x ∨ c = y := by
    constructor
    · rintro ⟨m, hm, hc⟩
      rcases mem_kpair.mp hm with rfl | rfl
      exacts [Or.inl (ZFSet.mem_singleton.mp hc), ZFSet.mem_pair.mp hc]
    · exact fun k => ⟨{x, y}, mem_kpair.mpr (Or.inr rfl), ZFSet.mem_pair.mpr k⟩
  obtain rfl : x = x' := by
    apply (common x' y' x).mp
    rw [← h]
    exact (common x y x).mpr rfl
  refine ⟨rfl, ?_⟩
  have same (c : ZFSet.{u}) : c = x ∨ c = y ↔ c = x ∨ c = y' := by
    rw [← elements x y, ← elements x y', h]
  by_cases hy : y = x
  · exact ((same y').mpr (Or.inr rfl)).elim (fun k => hy.trans k.symm) Eq.symm
  · exact ((same y).mp (Or.inr rfl)).resolve_left hy

/-- cat.size.graph-codes.proof step 3. -/
theorem reversed (hp : IsPairing p) : IsPairing fun x y => p y x :=
  fun x y x' y' h => (hp y x y' x' h).symm

/-- cat.size.graph-codes.proof step 4. The code of the function from {a} to {b}. -/
theorem code_point (p : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (a b : ZFSet.{u})
    (f : El {a} → El {b}) : code p f = {p a b} := by
  ext z
  rw [mem_code, ZFSet.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    rw [ZFSet.mem_singleton.mp x.2, ZFSet.mem_singleton.mp (f x).2]
  · rintro rfl
    refine ⟨⟨a, ZFSet.mem_singleton.mpr rfl⟩, ?_⟩
    rw [ZFSet.mem_singleton.mp (f _).2]

/-- cat.size.graph-codes.proof steps 1–4. -/
theorem graph_codes :
    (∀ (p : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}), IsPairing p → ∀ (X Y : ZFSet.{u}),
      (∀ f : El X → El Y, (∀ z, z ∈ code p f ↔ ∃ x : El X, p x.1 (f x).1 = z) ∧
        ∀ (x : El X) (y : ZFSet.{u}), p x.1 y ∈ code p f ↔ y = (f x).1) ∧
      ∀ f g : El X → El Y, code p f = code p g → f = g) ∧
    IsPairing kpair.{u} ∧
    (∀ p : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}, IsPairing p → IsPairing fun x y => p y x) ∧
    ∃ (f : El ({∅} : ZFSet.{u}) → El ({{∅}} : ZFSet.{u}))
      (g : El ({{∅}} : ZFSet.{u}) → El ({∅} : ZFSet.{u})),
      (∀ f', f' = f) ∧ (∀ g', g' = g) ∧
      code (fun x y => kpair y x) f ≠ code kpair f ∧
      code kpair f = code (fun x y => kpair y x) g := by
  refine ⟨fun p hp X Y => ⟨fun f => ⟨mem_code f, read_code hp f⟩, code_injective hp⟩, kuratowski,
    fun _ => reversed, fun _ => ⟨{∅}, ZFSet.mem_singleton.mpr rfl⟩,
    fun _ => ⟨∅, ZFSet.mem_singleton.mpr rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact fun f' => funext fun x => Subtype.ext (ZFSet.mem_singleton.mp (f' x).2)
  · exact fun g' => funext fun x => Subtype.ext (ZFSet.mem_singleton.mp (g' x).2)
  · rw [code_point, code_point]
    intro h
    have same : kpair {∅} ∅ = kpair.{u} ∅ {∅} :=
      ZFSet.mem_singleton.mp (h ▸ ZFSet.mem_singleton.mpr rfl)
    have zero_one : ({∅} : ZFSet.{u}) = ∅ := (kuratowski _ _ _ _ same).1
    have member : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [zero_one] at member
    exact ZFSet.notMem_empty _ member
  · rw [code_point, code_point]

end Codes

section Groups

/-- x.cat.size.all-groups. A set with a group structure on its elements. -/
structure SetGroup : Type (u + 1) where
  carrier : ZFSet.{u}
  group : Group (El carrier)

instance (G : SetGroup.{u}) : Group (El G.carrier) := G.group

/-- x.cat.size.all-groups. `m` is the operation of `G` as a set of pairs ((a, b), ab). -/
def IsTable (G : SetGroup.{u}) (m : ZFSet.{u}) : Prop :=
  ∀ z, z ∈ m ↔ ∃ a b : El G.carrier, z = kpair (kpair a.1 b.1) (a * b).1

/-- `g` is the pair of the set and the operation of `G`. -/
def Codes (g : ZFSet.{u}) (G : SetGroup.{u}) : Prop := ∃ m, IsTable G m ∧ g = kpair G.carrier m

/-- x.cat.size.all-groups.solution, part (b). The group with the single element `x`. -/
def trivialGroup (x : ZFSet.{u}) : SetGroup.{u} where
  carrier := {x}
  group :=
    have one (a b : El ({x} : ZFSet.{u})) : a = b :=
      Subtype.ext ((ZFSet.mem_singleton.mp a.2).trans (ZFSet.mem_singleton.mp b.2).symm)
    { one := ⟨x, ZFSet.mem_singleton.mpr rfl⟩
      mul := fun a _ => a
      inv := fun a => a
      mul_assoc := fun _ _ _ => one _ _
      one_mul := fun _ => one _ _
      mul_one := fun _ => one _ _
      inv_mul_cancel := fun _ => one _ _ }

theorem trivialGroup_table (x : ZFSet.{u}) : IsTable (trivialGroup x) {kpair (kpair x x) x} := by
  intro z
  rw [ZFSet.mem_singleton]
  have value (a : El (trivialGroup x).carrier) : a.1 = x := ZFSet.mem_singleton.mp a.2
  constructor
  · rintro rfl
    exact ⟨1, 1, by rw [value, value]⟩
  · rintro ⟨a, b, rfl⟩
    rw [value, value, value]

/-- x.cat.size.all-groups.solution, part (b). -/
theorem no_set_of_groups (B : ZFSet.{u}) : ¬ ∀ g G, Codes g G → g ∈ B := by
  intro h
  apply no_set_of_singletons (⋃₀ (⋃₀ B))
  intro x
  exact first_entry (h _ (trivialGroup x) ⟨_, trivialGroup_table x, rfl⟩)

/-- x.cat.size.all-groups.solution, part (c). A △ B. -/
def symm (A B : ZFSet.{u}) : ZFSet.{u} := (A \ B) ∪ (B \ A)

theorem mem_symm {A B x : ZFSet.{u}} : x ∈ symm A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  rw [symm, ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.mem_sdiff]

/-- x.cat.size.all-groups.solution, part (c). The subsets of `U` under symmetric difference. -/
def subsets (U : ZFSet.{u}) : SetGroup.{u} where
  carrier := ZFSet.powerset U
  group :=
    { one := ⟨∅, ZFSet.mem_powerset.mpr (ZFSet.empty_subset U)⟩
      mul := fun A B => ⟨symm A.1 B.1, ZFSet.mem_powerset.mpr fun _ hx =>
        (mem_symm.mp hx).elim (fun h => ZFSet.mem_powerset.mp A.2 h.1)
          fun h => ZFSet.mem_powerset.mp B.2 h.1⟩
      inv := fun A => A
      mul_assoc := fun A B C => Subtype.ext <| ZFSet.ext fun x => by
        change x ∈ symm (symm A.1 B.1) C.1 ↔ x ∈ symm A.1 (symm B.1 C.1)
        simp only [mem_symm]
        tauto
      one_mul := fun A => Subtype.ext <| ZFSet.ext fun x => by
        change x ∈ symm ∅ A.1 ↔ x ∈ A.1
        simp [mem_symm]
      mul_one := fun A => Subtype.ext <| ZFSet.ext fun x => by
        change x ∈ symm A.1 ∅ ↔ x ∈ A.1
        simp [mem_symm]
      inv_mul_cancel := fun A => Subtype.ext <| ZFSet.ext fun x => by
        change x ∈ symm A.1 A.1 ↔ x ∈ (∅ : ZFSet.{u})
        simp [mem_symm] }

/-- No map from a set to its power set is surjective, as in part (c) of the problem cited there. -/
theorem no_surjection (U : ZFSet.{u}) (φ : El U → El (ZFSet.powerset U)) :
    ¬ Function.Surjective φ := by
  intro onto
  let D : ZFSet.{u} := U.sep fun x => ∃ h : x ∈ U, x ∉ (φ ⟨x, h⟩).1
  have hD : D ⊆ U := fun _ hx => (ZFSet.mem_sep.mp hx).1
  obtain ⟨d, hd⟩ := onto ⟨D, ZFSet.mem_powerset.mpr hD⟩
  have value : (φ d).1 = D := congrArg Subtype.val hd
  apply no_negation (p := d.1 ∈ D)
  constructor
  · intro h
    obtain ⟨_, k⟩ := (ZFSet.mem_sep.mp h).2
    rwa [value] at k
  · exact fun h => ZFSet.mem_sep.mpr ⟨d.2, d.2, by rwa [value]⟩

/-- x.cat.size.all-groups.solution, part (c), the group outside. -/
theorem group_outside (U : ZFSet.{u}) (hU : Transitive U) (g : ZFSet.{u}) (hg : g ∈ U)
    (G : SetGroup.{u}) (code : Codes g G) :
    ¬ Nonempty (El (subsets U).carrier ≃* El G.carrier) := by
  classical
  rintro ⟨e⟩
  obtain ⟨m, _, rfl⟩ := code
  have single : ({G.carrier} : ZFSet.{u}) ∈ U := hU _ hg _ (mem_kpair.mpr (Or.inl rfl))
  have carrier : G.carrier ∈ U := hU _ single _ (ZFSet.mem_singleton.mpr rfl)
  have inU (A : El (ZFSet.powerset U)) : (e A).1 ∈ U := hU _ carrier _ (e A).2
  let i : El (ZFSet.powerset U) → El U := fun A => ⟨(e A).1, inU A⟩
  have inj : Function.Injective i := fun A B h =>
    e.injective (Subtype.ext (congrArg (fun x : El U => x.1) h))
  let φ : El U → El (ZFSet.powerset U) := fun v =>
    if h : ∃ A, i A = v then h.choose else ⟨∅, ZFSet.mem_powerset.mpr (ZFSet.empty_subset U)⟩
  have back (A : El (ZFSet.powerset U)) : φ (i A) = A := by
    have h : ∃ A', i A' = i A := ⟨A, rfl⟩
    have : φ (i A) = h.choose := dite_eq_left h
    rw [this]
    exact inj h.choose_spec
  exact no_surjection U φ fun A => ⟨i A, back A⟩

/-- x.cat.size.all-groups.solution, parts (a) to (c). In the first part `Ob` is any choice of groups,
in particular all of them, or those with code in `U`. -/
theorem all_groups :
    (∀ (Ob : Type (u + 1)) (G : Ob → SetGroup.{u}),
      ∃ C : CatOn (Arrow (Hom (H := fun i => El (G i).carrier))),
        (∀ i x, (C.id i).fn x = x) ∧
        ∀ i j k (f : Arrow _ i j) (g : Arrow _ j k), (C.comp f g).fn = g.fn ∘ f.fn) ∧
    (∀ B : ZFSet.{u}, ¬ ∀ g G, Codes g G → g ∈ B) ∧
    ∀ U : ZFSet.{u}, Transitive U → ∃ P : SetGroup.{u}, P.carrier = ZFSet.powerset U ∧
      ∀ g ∈ U, ∀ G, Codes g G → ¬ Nonempty (El P.carrier ≃* El G.carrier) := by
  refine ⟨fun Ob G => ?_, no_set_of_groups, fun U hU => ⟨subsets U, rfl, fun g hg G => ?_⟩⟩
  · obtain ⟨C, one, comp, _⟩ := laws (hom_concrete (H := fun i => El (G i).carrier))
    exact ⟨C, one, comp⟩
  · exact group_outside U hU g hg G

end Groups

end Arche.Lessons.Category.SizeOfCategories
