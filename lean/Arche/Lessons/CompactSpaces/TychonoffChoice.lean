import Mathlib.Topology.Compactness.Compact

/-!
# Tychonoff's theorem gives the axiom of choice

`top.compact.tychonoff-choice` is a statement of set theory without the axiom of choice. Lean has
the axiom `Classical.choice`, with which the conclusion is trivial, so a proof says something only
if it does not use this axiom. For that reason:

* Tychonoff's theorem is a hypothesis, `Tychonoff`, on all families of compact spaces.
* Mathlib's compactness (by filters) and product topology use `Classical.choice` in their very
  definitions. They are replaced here by the definitions of the textbook, `Compact` (open covers)
  and `product` (open boxes). `compact_iff` and `product_eq` show that they say the same as
  Mathlib's; these two lemmas may use choice, and the theorem does not depend on them.
* Lean derives the law of excluded middle and definitions by cases from `Classical.choice`, while
  set theory has both without the axiom of choice. They enter as the hypothesis
  `cases : ∀ p : Prop, Decidable p`, "every proposition has a truth value". It selects nothing from
  a set, and it holds in every model of set theory without choice.

`#print axioms kelley` reports `propext` only. The command after the theorem checks this at each build.
-/

namespace Arche.Lessons.CompactSpaces.TychonoffChoice
universe u v

/-! ### The definitions, free of choice -/

/-- Every open cover has a finite part that covers. Finite families are lists. -/
def Compact {X : Type u} (t : TopologicalSpace X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, t.IsOpen U) → (∀ x, ∃ U ∈ 𝒰, x ∈ U) →
    ∃ l : List (Set X), (∀ U ∈ l, U ∈ 𝒰) ∧ ∀ x, ∃ U ∈ l, x ∈ U

/-- The product topology: with each point an open set contains a box around the point that is given
by finitely many conditions `y i ∈ V` with `V` open. -/
@[instance_reducible] def product {I : Type v} {Y : I → Type u} (t : ∀ i, TopologicalSpace (Y i)) :
    TopologicalSpace (∀ i, Y i) where
  IsOpen U := ∀ x ∈ U, ∃ l : List (Σ i, Set (Y i)),
    (∀ p ∈ l, (t p.1).IsOpen p.2 ∧ x p.1 ∈ p.2) ∧ ∀ y : ∀ i, Y i, (∀ p ∈ l, y p.1 ∈ p.2) → y ∈ U
  isOpen_univ := fun _ _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ _ => trivial⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨l, h, k⟩ := hU x hx.1
    obtain ⟨l', h', k'⟩ := hV x hx.2
    refine ⟨l ++ l', fun p hp => (List.mem_append.mp hp).elim (h p) (h' p), fun y hy => ⟨?_, ?_⟩⟩
    · exact k y fun p hp => hy p (List.mem_append.mpr (Or.inl hp))
    · exact k' y fun p hp => hy p (List.mem_append.mpr (Or.inr hp))
  isOpen_sUnion s hs x := by
    rintro ⟨U, hU, hx⟩
    obtain ⟨l, h, k⟩ := hs U hU x hx
    exact ⟨l, h, fun y hy => ⟨U, hU, k y hy⟩⟩

/-- Tychonoff's theorem: every product of compact spaces is compact. -/
def Tychonoff : Prop :=
  ∀ (I : Type v) (Y : I → Type u) (t : ∀ i, TopologicalSpace (Y i)),
    (∀ i, Compact (t i)) → Compact (product t)

theorem em (cases : ∀ p : Prop, Decidable p) (p : Prop) : p ∨ ¬ p :=
  match cases p with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

/-! ### Step 1: the spaces -/

/-- `Y = X ∪ {X}`. The additional point is `none`. A set is open if it contains all points of `X`
as soon as it contains one. `four_sets` lists the open sets. -/
@[instance_reducible] def onePoint (X : Type u) : TopologicalSpace (Option X) where
  IsOpen U := ∀ a b : X, some a ∈ U → some b ∈ U
  isOpen_univ := fun _ _ _ => trivial
  isOpen_inter U V hU hV a b h := ⟨hU a b h.1, hV a b h.2⟩
  isOpen_sUnion s hs a b := by
    rintro ⟨U, hU, h⟩
    exact ⟨U, hU, hs U hU a b h⟩

/-- The open sets of `Y` are `∅`, `{X}`, `X` and `Y`. -/
theorem four_sets (cases : ∀ p : Prop, Decidable p) {X : Type u} (h : Nonempty X)
    (U : Set (Option X)) : (onePoint X).IsOpen U ↔
      U = ∅ ∨ U = {none} ∨ U = {y | ∃ a, y = some a} ∨ U = Set.univ := by
  obtain ⟨a⟩ := h
  constructor
  · intro hU
    rcases em cases (some a ∈ U) with ha | ha <;> rcases em cases (none ∈ U) with hn | hn
    rotate_right
    · refine Or.inl (Set.ext fun y => ⟨fun hy => ?_, fun hy => hy.elim⟩)
      match y with
      | none => exact hn hy
      | some b => exact ha (hU b a hy)
    · refine Or.inr (Or.inr (Or.inr (Set.ext fun y => ⟨fun _ => trivial, fun _ => ?_⟩)))
      match y with
      | none => exact hn
      | some b => exact hU a b ha
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)))
      · match y with
        | none => exact (hn hy).elim
        | some b => exact ⟨b, rfl⟩
      · obtain ⟨b, rfl⟩ := hy
        exact hU a b ha
    · refine Or.inr (Or.inl (Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩))
      · match y with
        | none => rfl
        | some b => exact (ha (hU b a hy)).elim
      · exact (show y = none from hy) ▸ hn
  · rintro (rfl | rfl | rfl | rfl) b c hb
    · exact hb.elim
    · exact nomatch (show some b = none from hb)
    · exact ⟨c, rfl⟩
    · trivial

/-- `Y` is compact. A member that contains the additional point and one that contains a point of
`X` cover. -/
theorem onePoint_compact {X : Type u} (h : Nonempty X) : Compact (onePoint X) := by
  intro 𝒰 ho cover
  obtain ⟨a⟩ := h
  obtain ⟨U, hU, hn⟩ := cover none
  obtain ⟨V, hV, ha⟩ := cover (some a)
  refine ⟨[U, V], fun W hW => ?_, fun y => ?_⟩
  · rcases List.mem_cons.mp hW with rfl | hW
    · exact hU
    · rcases List.mem_cons.mp hW with rfl | hW
      · exact hV
      · exact nomatch hW
  · match y with
    | none => exact ⟨U, List.mem_cons_self, hn⟩
    | some b => exact ⟨V, List.mem_cons_of_mem _ List.mem_cons_self, ho V hV a b ha⟩

/-- `X` as a part of `Y`. -/
def part (X : Type u) : Set (Option X) := {y | ∃ a, y = some a}

/-- `X` is closed in `Y`: the complement `{none}` is open. -/
theorem part_closed (X : Type u) : (onePoint X).IsOpen (part X)ᶜ :=
  fun a _ h => (h ⟨a, rfl⟩).elim

/-! ### Step 2: a common point -/

/-- The part of `top.tube.fip` that is used: in a compact space closed sets have a common point if
any finitely many of them have one. It is proved here again, since the certificate of that atom uses
`Classical.choice`. -/
theorem common_point (cases : ∀ p : Prop, Decidable p) {X : Type u} {t : TopologicalSpace X}
    (hc : Compact t) {I : Type v} (C : I → Set X) (closed : ∀ i, t.IsOpen (C i)ᶜ)
    (finite : ∀ l : List I, ∃ x, ∀ i ∈ l, x ∈ C i) : ∃ x, ∀ i, x ∈ C i := by
  rcases em cases (∃ x, ∀ i, x ∈ C i) with yes | no
  · exact yes
  exfalso
  have cover (x : X) : ∃ U ∈ {U | ∃ i, U = (C i)ᶜ}, x ∈ U := by
    rcases em cases (∃ i, x ∉ C i) with ⟨i, hi⟩ | h
    · exact ⟨(C i)ᶜ, ⟨i, rfl⟩, hi⟩
    · refine (no ⟨x, fun i => ?_⟩).elim
      rcases em cases (x ∈ C i) with hi | hi
      · exact hi
      · exact (h ⟨i, hi⟩).elim
  obtain ⟨l, hl, hx⟩ := hc {U | ∃ i, U = (C i)ᶜ} (by rintro _ ⟨i, rfl⟩; exact closed i) cover
  have indices : ∀ l : List (Set X), (∀ U ∈ l, ∃ i, U = (C i)ᶜ) →
      ∃ L : List I, ∀ U ∈ l, ∃ i ∈ L, U = (C i)ᶜ := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], fun _ h => nomatch h⟩
    | cons U l ih =>
      intro h
      obtain ⟨i, hi⟩ := h U List.mem_cons_self
      obtain ⟨L, hL⟩ := ih fun V hV => h V (List.mem_cons_of_mem _ hV)
      refine ⟨i :: L, fun V hV => ?_⟩
      rcases List.mem_cons.mp hV with rfl | hV
      · exact ⟨i, List.mem_cons_self, hi⟩
      · obtain ⟨j, hj, e⟩ := hL V hV
        exact ⟨j, List.mem_cons_of_mem _ hj, e⟩
  obtain ⟨L, hL⟩ := indices l hl
  obtain ⟨x, h⟩ := finite L
  obtain ⟨U, hU, hxU⟩ := hx x
  obtain ⟨i, hi, rfl⟩ := hL U hU
  exact hxU (h i hi)

/-- The sets `C_i = p_i⁻¹(X_i)` are closed in the product. -/
theorem preimage_closed {I : Type v} (X : I → Type u) (i : I) :
    (product fun i => onePoint (X i)).IsOpen {y | y i ∈ part (X i)}ᶜ := by
  intro x hx
  refine ⟨[⟨i, (part (X i))ᶜ⟩], fun p hp => ?_, fun y hy => hy _ List.mem_cons_self⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨part_closed (X i), hx⟩
  · exact nomatch hp

/-- Any finitely many of the sets `C_i` have a common point: choose elements one after the other,
and take the additional point for all other coordinates. -/
theorem finitely_many (cases : ∀ p : Prop, Decidable p) {I : Type v} (X : I → Type u)
    (h : ∀ i, Nonempty (X i)) (l : List I) :
    ∃ y : ∀ i, Option (X i), ∀ i ∈ l, y i ∈ part (X i) := by
  induction l with
  | nil => exact ⟨fun _ => none, fun _ h => nomatch h⟩
  | cons i l ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨a⟩ := h i
    refine ⟨fun j => match cases (i = j) with
      | isTrue e => some (e ▸ a)
      | isFalse _ => y j, fun j hj => ?_⟩
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · next ne _ =>
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (ne rfl).elim
      · exact hy j hj

/-- top.compact.tychonoff-choice.proof. If every product of compact spaces is compact, then the
product of every family of nonempty sets is not empty. Proved without `Classical.choice`: the only
axiom is `propext`, and `cases` stands for classical logic, which set theory has without the axiom
of choice. -/
theorem kelley (cases : ∀ p : Prop, Decidable p) (tychonoff : Tychonoff.{u, v})
    {I : Type v} (X : I → Type u) (h : ∀ i, Nonempty (X i)) : Nonempty (∀ i, X i) := by
  have compact := tychonoff I (fun i => Option (X i)) (fun i => onePoint (X i))
    fun i => onePoint_compact (h i)
  obtain ⟨y, hy⟩ := common_point cases compact (fun i => {y | y i ∈ part (X i)})
    (preimage_closed X) (finitely_many cases X h)
  have some_of (i : I) : (y i).isSome := by
    obtain ⟨a, ha⟩ := hy i
    rw [ha]
    rfl
  exact ⟨fun i => (y i).get (some_of i)⟩

/-- info: 'Arche.Lessons.CompactSpaces.TychonoffChoice.kelley' depends on axioms: [propext] -/
#guard_msgs in #print axioms kelley

/-! ### The definitions agree with those of Mathlib

These lemmas use `Classical.choice`. The theorem above does not use them. -/

theorem compact_iff {X : Type u} (t : TopologicalSpace X) : Compact t ↔ CompactSpace X := by
  classical
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  constructor
  · intro h J U ho cover
    obtain ⟨l, hl, hx⟩ := h (Set.range U) (by rintro _ ⟨j, rfl⟩; exact ho j) fun x => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
      exact ⟨U j, ⟨j, rfl⟩, hj⟩
    choose f hf using hl
    refine ⟨(l.attach.map fun V => f V.1 V.2).toFinset, fun x _ => ?_⟩
    obtain ⟨V, hV, hxV⟩ := hx x
    exact Set.mem_iUnion₂.mpr ⟨f V hV, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨⟨V, hV⟩, List.mem_attach _ _, rfl⟩), by rw [hf V hV]; exact hxV⟩
  · intro h 𝒰 ho cover
    obtain ⟨s, hs⟩ := h (fun U : 𝒰 => U.1) (fun U => ho _ U.2) fun x _ => by
      obtain ⟨U, hU, hx⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
    refine ⟨s.toList.map Subtype.val, fun U hU => ?_, fun x => ?_⟩
    · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
      exact V.2
    · obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      exact ⟨V.1, List.mem_map_of_mem (Finset.mem_toList.mpr hV), hx⟩

theorem product_eq {I : Type v} {Y : I → Type u} (t : ∀ i, TopologicalSpace (Y i)) :
    product t = Pi.topologicalSpace := by
  apply le_antisymm
  · refine le_iInf fun i U => ?_
    rintro ⟨V, hV, rfl⟩ x hx
    refine ⟨[⟨i, V⟩], fun p hp => ?_, fun y hy => hy _ List.mem_cons_self⟩
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hV, hx⟩
  · intro U hU
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨l, h, k⟩ := hU x hx
    have hall : ∀ᶠ y in nhds x, ∀ p ∈ {p | p ∈ l}, y p.1 ∈ p.2 :=
      (Filter.eventually_all_finite l.finite_toSet).mpr fun p hp =>
        (continuous_apply p.1).continuousAt.preimage_mem_nhds
          (IsOpen.mem_nhds (h p hp).1 (h p hp).2)
    exact hall.mono k

/-- Mathlib's form of Tychonoff's theorem is the hypothesis of `kelley`. -/
theorem tychonoff_iff : Tychonoff.{u, v} ↔
    ∀ (I : Type v) (Y : I → Type u) [∀ i, TopologicalSpace (Y i)],
      (∀ i, CompactSpace (Y i)) → CompactSpace (∀ i, Y i) := by
  constructor
  · intro T I Y t h
    have := (compact_iff _).mp (T I Y t fun i => (compact_iff (t i)).mpr (h i))
    rwa [product_eq] at this
  · intro T I Y t h
    rw [compact_iff, product_eq]
    exact T I Y fun i => (compact_iff (t i)).mp (h i)

end Arche.Lessons.CompactSpaces.TychonoffChoice
