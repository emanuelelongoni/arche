import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic

/-!
A relation read as "`y` can come out of `x`": the states from which `B` surely happens, and those
from which it possibly happens.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Sides.Surely

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- `R[A]`: everything that can come out of a member of `A`. -/
def image (R : X → Y → Prop) (A : Set X) : Set Y := {y | ∃ a ∈ A, R a y}

/-- `□ B`: all outcomes lie in `B`. -/
def box (R : X → Y → Prop) (B : Set Y) : Set X := {x | ∀ y, R x y → y ∈ B}

/-- `◇ B`: some outcome lies in `B`. -/
def dia (R : X → Y → Prop) (B : Set Y) : Set X := {x | ∃ y, R x y ∧ y ∈ B}

/-- `R` is a function: each `x` has exactly one outcome. -/
def IsFunction (R : X → Y → Prop) : Prop := ∀ x, ∃! y, R x y

/-! ### Part (a) -/

/-- Step 1. Both sides say that `a ∈ A` and `R a y` imply `y ∈ B`. -/
theorem image_subset_iff (R : X → Y → Prop) (A : Set X) (B : Set Y) :
    image R A ⊆ B ↔ A ⊆ box R B :=
  ⟨fun h _ ha _ hy => h ⟨_, ha, hy⟩, fun h _ ⟨_, ha, hy⟩ => h ha _ hy⟩

/-- `R[{x}]` is the set of the outcomes of `x`. -/
theorem mem_image_singleton (R : X → Y → Prop) (x : X) (y : Y) : y ∈ image R {x} ↔ R x y :=
  ⟨fun ⟨_, ha, h⟩ => Set.mem_singleton_iff.mp ha ▸ h, fun h => ⟨x, rfl, h⟩⟩

/-- Step 2. The relation `y ∈ F {x}` gives both maps back, and no other relation does. -/
theorem relation_of_pair (F : Set X → Set Y) (G : Set Y → Set X)
    (h : ∀ A B, F A ⊆ B ↔ A ⊆ G B) :
    ∃! R : X → Y → Prop, (∀ A, F A = image R A) ∧ ∀ B, G B = box R B := by
  let R : X → Y → Prop := fun x y => y ∈ F {x}
  have key : ∀ A B, F A ⊆ B ↔ image R A ⊆ B := fun A B =>
    calc F A ⊆ B ↔ A ⊆ G B := h A B
      _ ↔ ∀ a ∈ A, {a} ⊆ G B := by simp only [Set.singleton_subset_iff]; rfl
      _ ↔ ∀ a ∈ A, F {a} ⊆ B := by simp only [h]
      _ ↔ image R A ⊆ B :=
        ⟨fun k _ ⟨a, ha, hy⟩ => k a ha hy, fun k a ha _ hy => k ⟨a, ha, hy⟩⟩
  have hF : ∀ A, F A = image R A := fun A =>
    Set.Subset.antisymm ((key A _).mpr Set.Subset.rfl) ((key A _).mp Set.Subset.rfl)
  have hG' : ∀ A B, A ⊆ G B ↔ A ⊆ box R B := fun A B => by
    rw [← h, hF, image_subset_iff]
  have hG : ∀ B, G B = box R B := fun B =>
    Set.Subset.antisymm ((hG' _ B).mp Set.Subset.rfl) ((hG' _ B).mpr Set.Subset.rfl)
  refine ⟨R, ⟨hF, hG⟩, fun R' h' => ?_⟩
  funext x y
  exact propext ((mem_image_singleton R' x y).symm.trans (by rw [← h'.1]))

/-! ### Part (b) -/

/-- Step 3, first half. -/
theorem box_eq_dia {R : X → Y → Prop} (hR : IsFunction R) (B : Set Y) : box R B = dia R B := by
  ext x
  obtain ⟨y, hy, only⟩ := hR x
  exact ⟨fun h => ⟨y, hy, h y hy⟩, fun ⟨z, hz, hB⟩ t ht => by rwa [only t ht, ← only z hz]⟩

/-- The set of all `y` such that every `x` with `R x y` lies in `A`. -/
def right (R : X → Y → Prop) (A : Set X) : Set Y := {y | ∀ x, R x y → x ∈ A}

/-- Step 3, second half. Both sides say that `R x y` and `y ∈ B` imply `x ∈ A`. -/
theorem dia_subset_iff (R : X → Y → Prop) (A : Set X) (B : Set Y) :
    dia R B ⊆ A ↔ B ⊆ right R A :=
  ⟨fun h y hy _ hx => h ⟨y, hx, hy⟩, fun h _ ⟨_, hx, hy⟩ => h hy _ hx⟩

/-- Step 4. -/
theorem unions_of_right {R : X → Y → Prop} {H : Set X → Set Y}
    (h : ∀ A B, box R B ⊆ A ↔ B ⊆ H A) :
    box R ∅ = ∅ ∧ ∀ B C, box R (B ∪ C) = box R B ∪ box R C := by
  refine ⟨Set.subset_empty_iff.mp ((h ∅ ∅).mpr (Set.empty_subset _)), fun B C => ?_⟩
  have key : ∀ A, box R (B ∪ C) ⊆ A ↔ box R B ∪ box R C ⊆ A := fun A => by
    rw [h, Set.union_subset_iff, Set.union_subset_iff, h, h]
  exact Set.Subset.antisymm ((key _).mpr Set.Subset.rfl) ((key _).mp Set.Subset.rfl)

/-- Step 5. -/
theorem function_of_unions {R : X → Y → Prop} (h₀ : box R ∅ = ∅)
    (h : ∀ B C, box R (B ∪ C) = box R B ∪ box R C) : IsFunction R := by
  intro x
  have some_outcome : ∃ y, R x y := by
    by_contra none
    have : x ∈ box R ∅ := fun y hy => none ⟨y, hy⟩
    rw [h₀] at this
    exact this
  obtain ⟨y, hy⟩ := some_outcome
  refine ⟨y, hy, fun y' hy' => ?_⟩
  by_contra different
  have hx : x ∈ box R ({y} ∪ (Set.univ \ {y})) := by
    rw [Set.union_sdiff_cancel (Set.subset_univ _)]
    exact fun _ _ => Set.mem_univ _
  rw [h] at hx
  rcases hx with hx | hx
  · exact different (hx y' hy')
  · exact (hx y hy).2 rfl

/-- `cat.sides.surely.proof`. (a) `R[A] ⊆ B ↔ A ⊆ □ B`, and every pair of maps with this law comes
from exactly one relation. (b) The four conditions are equivalent: `R` is a function; `□ = ◇`; `□`
has a right adjoint; `□` respects the union of no sets and of two sets. -/
theorem surely (R : X → Y → Prop) :
    ((∀ A B, image R A ⊆ B ↔ A ⊆ box R B) ∧
      ∀ (F : Set X → Set Y) (G : Set Y → Set X), (∀ A B, F A ⊆ B ↔ A ⊆ G B) →
        ∃! R' : X → Y → Prop, (∀ A, F A = image R' A) ∧ ∀ B, G B = box R' B) ∧
    [ ∀ x, ∃! y, R x y,
      ∀ B, box R B = dia R B,
      ∃ H : Set X → Set Y, ∀ A B, box R B ⊆ A ↔ B ⊆ H A,
      box R ∅ = ∅ ∧ ∀ B C, box R (B ∪ C) = box R B ∪ box R C ].TFAE := by
  refine ⟨⟨image_subset_iff R, relation_of_pair⟩, ?_⟩
  tfae_have 1 → 2 := box_eq_dia
  tfae_have 2 → 3 := fun h => ⟨right R, fun A B => by rw [h, dia_subset_iff]⟩
  tfae_have 3 → 4 := fun ⟨_, h⟩ => unions_of_right h
  tfae_have 4 → 1 := fun h => function_of_unions h.1 h.2
  tfae_finish

/-! ### What surely happens need not possibly happen -/

/-- Step 1. One state without outcomes. -/
theorem stalemate : box (fun _ _ : Unit => False) ∅ = {()} ∧
    dia (fun _ _ : Unit => False) ∅ = ∅ :=
  ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨fun _ h => h, fun _ _ => rfl⟩,
    Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h⟩

/-- Step 2. The claim holds for the relations in which every state has an outcome. -/
theorem box_subset_dia_iff (R : X → Y → Prop) :
    (∀ B, box R B ⊆ dia R B) ↔ ∀ x, ∃ y, R x y := by
  constructor
  · intro h x
    by_contra none
    obtain ⟨_, _, no⟩ := h ∅ (show x ∈ box R ∅ from fun y hy => none ⟨y, hy⟩)
    exact no
  · intro h B x hx
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy, hx y hy⟩

/-- `cat.sides.false-possible.witness`. For the empty relation between two sets with one element
`□ ∅` is everything and `◇ ∅` is empty, so the claim is false; and the claim holds for all `B`
exactly if every state has an outcome. -/
theorem falsePossible :
    (box (fun _ _ : Unit => False) ∅ = {()} ∧ dia (fun _ _ : Unit => False) ∅ = ∅ ∧
      ¬ box (fun _ _ : Unit => False) ∅ ⊆ dia (fun _ _ : Unit => False) ∅) ∧
    ∀ (X : Type u) (Y : Type v) (R : X → Y → Prop),
      (∀ B, box R B ⊆ dia R B) ↔ ∀ x, ∃ y, R x y := by
  refine ⟨⟨stalemate.1, stalemate.2, ?_⟩, fun _ _ => box_subset_dia_iff⟩
  rw [stalemate.1, stalemate.2]
  exact fun h => h rfl

/-! ### States and outcomes -/

/-- The states `1`, `2`, `3`. -/
inductive State | one | two | three

/-- The outcomes `a`, `b`, `c`. -/
inductive Outcome | a | b | c

open State Outcome

/-- From `1` only `a` can come out, from `2` both `a` and `b`, from `3` nothing. -/
inductive Out : State → Outcome → Prop
  | one_a : Out one a
  | two_a : Out two a
  | two_b : Out two b

/-- Solution, step 1. -/
theorem table : box Out {a} = {one, three} ∧ dia Out {a} = {one, two} ∧
    box Out ∅ = {three} ∧ dia Out ∅ = ∅ ∧
    box Out ({a} ∪ {b}) = {one, two, three} ∧
    box Out {a} ∪ box Out {b} = {one, three} ∪ {three} := by
  have ha : box Out {a} = {one, three} := by
    ext x
    cases x
    · exact ⟨fun _ => .inl rfl, fun _ y hy => by cases hy; rfl⟩
    · exact ⟨fun h => (nomatch h b .two_b), fun h => by rcases h with h | h <;> cases h⟩
    · exact ⟨fun _ => .inr rfl, fun _ y hy => nomatch hy⟩
  have hb : box Out {b} = {three} := by
    ext x
    cases x
    · exact ⟨fun h => (nomatch h a .one_a), fun h => nomatch h⟩
    · exact ⟨fun h => (nomatch h a .two_a), fun h => nomatch h⟩
    · exact ⟨fun _ => rfl, fun _ y hy => nomatch hy⟩
  refine ⟨ha, ?_, ?_, ?_, ?_, by rw [ha, hb]⟩
  · ext x
    cases x
    · exact ⟨fun _ => .inl rfl, fun _ => ⟨a, .one_a, rfl⟩⟩
    · exact ⟨fun _ => .inr rfl, fun _ => ⟨a, .two_a, rfl⟩⟩
    · exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => by rcases h with h | h <;> cases h⟩
  · ext x
    cases x
    · exact ⟨fun h => (h a .one_a).elim, fun h => nomatch h⟩
    · exact ⟨fun h => (h a .two_a).elim, fun h => nomatch h⟩
    · exact ⟨fun _ => rfl, fun _ y hy => nomatch hy⟩
  · exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => h
  · ext x
    cases x
    · exact ⟨fun _ => .inl rfl, fun _ y hy => by cases hy; exact .inl rfl⟩
    · exact ⟨fun _ => .inr (.inl rfl), fun _ y hy => by
        cases hy
        · exact .inl rfl
        · exact .inr rfl⟩
    · exact ⟨fun _ => .inr (.inr rfl), fun _ y hy => nomatch hy⟩

/-- The two sides of the last two equations differ, because of the state `2`. -/
theorem table_union : box Out ({a} ∪ {b}) ≠ box Out {a} ∪ box Out {b} := by
  intro h
  have two_mem : two ∈ box Out ({a} ∪ {b}) := by
    rw [table.2.2.2.2.1]
    exact .inr (.inl rfl)
  rw [h, table.2.2.2.2.2] at two_mem
  rcases two_mem with (h | h) | h <;> cases h

/-- The pairs `(x, z)` for which there is a `y` with `R x y` and `S y z`. -/
def comp (R : X → Y → Prop) (S : Y → Z → Prop) : X → Z → Prop := fun x z => ∃ y, R x y ∧ S y z

/-- Solution, step 2. Both sides contain `x` if `R x y` and `S y z` always imply `z ∈ C`. -/
theorem box_comp (R : X → Y → Prop) (S : Y → Z → Prop) (C : Set Z) :
    box (comp R S) C = box R (box S C) := by
  ext x
  have left : x ∈ box (comp R S) C ↔ ∀ y z, R x y → S y z → z ∈ C :=
    ⟨fun h y z hy hz => h z ⟨y, hy, hz⟩, fun h z ⟨y, hy, hz⟩ => h y z hy hz⟩
  have right : x ∈ box R (box S C) ↔ ∀ y z, R x y → S y z → z ∈ C :=
    ⟨fun h y z hy hz => h y hy z hz, fun h y hy z hz => h y z hy hz⟩
  exact left.trans right.symm

/-- Solution, step 3. -/
theorem function_iff (R : X → Y → Prop) : IsFunction R ↔
    dia R Set.univ = Set.univ ∧ ∀ B C, dia R (B ∩ C) = dia R B ∩ dia R C := by
  constructor
  · intro hR
    choose r hr only using hR
    have mem : ∀ B x, x ∈ dia R B ↔ r x ∈ B := fun B x =>
      ⟨fun ⟨y, hy, hB⟩ => only x y hy ▸ hB, fun h => ⟨r x, hr x, h⟩⟩
    refine ⟨?_, fun B C => ?_⟩
    · ext x
      exact (mem _ x).trans ⟨fun _ => trivial, fun _ => trivial⟩
    · ext x
      exact (mem _ x).trans (and_congr (mem B x) (mem C x)).symm
  · rintro ⟨all, meet⟩ x
    obtain ⟨y, hy, -⟩ : x ∈ dia R Set.univ := all ▸ Set.mem_univ x
    refine ⟨y, hy, fun y' hy' => ?_⟩
    by_contra different
    have hx : x ∈ dia R {y} ∩ dia R {y'} := ⟨⟨y, hy, rfl⟩, ⟨y', hy', rfl⟩⟩
    have disjoint : ({y} ∩ {y'} : Set Y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨h, h'⟩ => different (h'.symm.trans h)
    rw [← meet, disjoint] at hx
    obtain ⟨_, _, no⟩ := hx
    exact no

/-- `x.cat.sides.outcomes.solution`. (a) The four sets of the table, and `B = {a}`, `C = {b}` with
`□(B ∪ C) ≠ □B ∪ □C`. (b) `□_T C = □_R (□_S C)`. (c) `R` is a function exactly if `◇ Y = X` and `◇`
respects the intersection of two sets. -/
theorem outcomes :
    ((box Out {a} = {one, three} ∧ dia Out {a} = {one, two} ∧
        box Out ∅ = {three} ∧ dia Out ∅ = ∅) ∧
      box Out ({a} ∪ {b}) = {one, two, three} ∧
      box Out {a} ∪ box Out {b} = {one, three} ∪ {three} ∧
      box Out ({a} ∪ {b}) ≠ box Out {a} ∪ box Out {b}) ∧
    (∀ (X : Type u) (Y : Type v) (Z : Type w) (R : X → Y → Prop) (S : Y → Z → Prop) (C : Set Z),
      box (fun x z => ∃ y, R x y ∧ S y z) C = box R (box S C)) ∧
    ∀ (X : Type u) (Y : Type v) (R : X → Y → Prop), (∀ x, ∃! y, R x y) ↔
      dia R Set.univ = Set.univ ∧ ∀ B C, dia R (B ∩ C) = dia R B ∩ dia R C :=
  ⟨⟨⟨table.1, table.2.1, table.2.2.1, table.2.2.2.1⟩, table.2.2.2.2.1, table.2.2.2.2.2,
    table_union⟩, fun _ _ _ => box_comp, fun _ _ => function_iff⟩

end Arche.Lessons.Next.N6Sides.Surely
