import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

set_option autoImplicit false

/-!
What the drill families on permutations share: the groups `S₃`, `D₄` (the symmetries of a square
with corners 1, 2, 3, 4 in order) and `A₄`, as lists of permutations, with all their subgroups,
cycle notation in LaTeX, and the printing of rows as JSON.

The points 1, 2, 3, 4 are `0, 1, 2, 3`. Products are composed right to left, as in Mathlib.
`D₄` and `A₄` are lists inside `Equiv.Perm (Fin 4)`. A coset `gH` with `g` and `H` in the smaller
group is the same set whether it is formed there or in `Equiv.Perm (Fin 4)`.
-/

namespace Arche.Drills

open Equiv

/-- Disjoint cycles, each a list of points. The empty list stands for `e`. -/
abbrev Cycles (n : ℕ) := List (List (Fin n))

/-- The permutation that a list of cycles denotes. -/
def Cycles.perm {n : ℕ} (c : Cycles n) : Perm (Fin n) := (c.map List.formPerm).prod

/-- Cycle notation in LaTeX, such as `(1\,2)(3\,4)`, with the points counted from 1. -/
def Cycles.tex {n : ℕ} (c : Cycles n) : String :=
  if c.isEmpty then "e" else
    String.join (c.map fun z => "(" ++ "\\,".intercalate (z.map fun i => toString (i.val + 1)) ++ ")")

/-- A short name for use in the name of a case, such as `12.34`. -/
def Cycles.code {n : ℕ} (c : Cycles n) : String :=
  if c.isEmpty then "e" else
    ".".intercalate (c.map fun z => String.join (z.map fun i => toString (i.val + 1)))

/-- A finite group of permutations: its elements in the order in which they are shown, and its
subgroups, given by the places of their elements in that order. -/
structure World where
  n : ℕ
  /-- The name of the world, as in `marks`. -/
  key : String
  /-- The name in LaTeX. -/
  tex : String
  table : List (Cycles n)
  places : List (List ℕ)

namespace World

/-- The elements, in the order of the table. -/
def elems (W : World) : List (Perm (Fin W.n)) := W.table.map Cycles.perm

/-- The subgroups, as lists of elements. -/
def subs (W : World) : List (List (Perm (Fin W.n))) :=
  W.places.map fun l => l.filterMap fun i => W.elems[i]?

/-- The cycles of an element: the entry of the table that denotes it. -/
def cycles (W : World) (x : Perm (Fin W.n)) : Cycles W.n :=
  (W.table.find? fun c => decide (c.perm = x)).getD []

def name (W : World) (x : Perm (Fin W.n)) : String := (W.cycles x).tex

def code (W : World) (x : Perm (Fin W.n)) : String := (W.cycles x).code

/-- The elements of a list, separated by commas. -/
def names (W : World) (l : List (Perm (Fin W.n))) : String := ", ".intercalate (l.map W.name)

def codes (W : World) (l : List (Perm (Fin W.n))) : String := ",".intercalate (l.map W.code)

/-- The notation of an element denotes that element. -/
theorem cycles_perm (W : World) {x : Perm (Fin W.n)} (hx : x ∈ W.elems) :
    W.cycles x ∈ W.table ∧ (W.cycles x).perm = x := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  unfold cycles
  cases h : W.table.find? fun d => decide (d.perm = c.perm) with
  | none => exact absurd (List.find?_eq_none.1 h c hc) (by simp)
  | some d => exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

end World

@[reducible] def S3 : World where
  n := 3
  key := "S3"
  tex := "S_3"
  table := [[], [[0, 1]], [[0, 2]], [[1, 2]], [[0, 1, 2]], [[0, 2, 1]]]
  places := [[0], [0, 1], [0, 2], [0, 3], [0, 4, 5], [0, 1, 2, 3, 4, 5]]

@[reducible] def D4 : World where
  n := 4
  key := "D4"
  tex := "D_4"
  table := [[], [[0, 2]], [[1, 3]], [[0, 1], [2, 3]], [[0, 1, 2, 3]], [[0, 2], [1, 3]],
    [[0, 3], [1, 2]], [[0, 3, 2, 1]]]
  places := [[0], [0, 1], [0, 2], [0, 3], [0, 5], [0, 6], [0, 1, 2, 5], [0, 3, 5, 6],
    [0, 4, 5, 7], [0, 1, 2, 3, 4, 5, 6, 7]]

@[reducible] def A4 : World where
  n := 4
  key := "A4"
  tex := "A_4"
  table := [[], [[0, 1, 2]], [[0, 1, 3]], [[0, 2, 1]], [[0, 2, 3]], [[0, 3, 1]], [[0, 3, 2]],
    [[1, 2, 3]], [[1, 3, 2]], [[0, 1], [2, 3]], [[0, 2], [1, 3]], [[0, 3], [1, 2]]]
  places := [[0], [0, 9], [0, 10], [0, 11], [0, 1, 3], [0, 2, 5], [0, 4, 6], [0, 7, 8],
    [0, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

def worlds : List World := [S3, D4, A4]

/-! ### The lists are the groups they are named after -/

theorem mem_S3 : ∀ x : Perm (Fin 3), x ∈ S3.elems := by decide +kernel

/-- `D₄` is the group of the permutations of the corners that take sides of the square to sides. -/
theorem mem_D4 : ∀ x : Perm (Fin 4), x ∈ D4.elems ↔
    ∀ i j : Fin 4, (j = i + 1 ∨ i = j + 1) → (x j = x i + 1 ∨ x i = x j + 1) := by decide +kernel

theorem mem_A4 : ∀ x : Perm (Fin 4), x ∈ A4.elems ↔ Perm.sign x = 1 := by decide +kernel

theorem nodup : ∀ W ∈ worlds, W.elems.Nodup := by
  simp only [worlds, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, by simp⟩ <;> decide +kernel

/-! ### The lists of subgroups -/

/-- A list that contains `1` and is closed under products and inverses. -/
def Closed {G : Type*} [Group G] (l : List G) : Prop :=
  1 ∈ l ∧ (∀ x ∈ l, ∀ y ∈ l, x * y ∈ l) ∧ ∀ x ∈ l, x⁻¹ ∈ l

instance {G : Type*} [Group G] [DecidableEq G] (l : List G) : Decidable (Closed l) := by
  unfold Closed; infer_instance

/-- The subgroup whose elements are those of a closed list. -/
def Closed.subgroup {G : Type*} [Group G] {l : List G} (h : Closed l) : Subgroup G where
  carrier := {x | x ∈ l}
  one_mem' := h.1
  mul_mem' := fun {x y} hx hy => h.2.1 x hx y hy
  inv_mem' := fun {x} hx => h.2.2 x hx

theorem Closed.mem {G : Type*} [Group G] {l : List G} (h : Closed l) (x : G) :
    x ∈ h.subgroup ↔ x ∈ l := Iff.rfl

theorem closed_elems : ∀ W ∈ worlds, Closed W.elems := by
  simp only [worlds, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, by simp⟩ <;> decide +kernel

/-- Every listed subgroup is one, and lies in its group. -/
theorem closed_subs : ∀ W ∈ worlds, ∀ l ∈ W.subs, Closed l ∧ l ⊆ W.elems := by
  simp only [worlds, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, by simp⟩ <;> decide +kernel

/-- The elements of `E` that are in `l` or are products of two elements of `l`. -/
def widen {G : Type*} [Mul G] [DecidableEq G] (E l : List G) : List G :=
  E.filter fun x => decide (x ∈ l ∨ ∃ a ∈ l, ∃ b ∈ l, a * b = x)

theorem widen_sub {G : Type*} [Group G] [DecidableEq G] (K : Subgroup G) {E l : List G}
    (h : ∀ x ∈ l, x ∈ K) : ∀ x ∈ widen E l, x ∈ K := by
  intro x hx
  rcases of_decide_eq_true (List.mem_filter.1 hx).2 with hx | ⟨a, ha, b, hb, rfl⟩
  · exact h x hx
  · exact K.mul_mem (h a ha) (h b hb)

/-- `{e}` is listed, and a listed subgroup together with one more element generates a listed one. -/
def Reaches (W : World) : Prop :=
  [1] ∈ W.subs ∧ ∀ l ∈ W.subs, ∀ g ∈ W.elems, g ∉ l →
    ∃ m ∈ W.subs, g ∈ m ∧ l ⊆ m ∧ m ⊆ widen W.elems (widen W.elems (g :: l))

instance (W : World) : Decidable (Reaches W) := by unfold Reaches; infer_instance

theorem reaches : ∀ W ∈ worlds, Reaches W := by
  simp only [worlds, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, by simp⟩ <;> decide +kernel

theorem nodup_subs : ∀ W ∈ worlds, ∀ l ∈ W.subs, l.Nodup := by
  simp only [worlds, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, by simp⟩ <;> decide +kernel

/-- No subgroup is missing from the list. -/
theorem subs_complete (W : World) (hW : W ∈ worlds) (K : Subgroup (Perm (Fin W.n)))
    (hK : ∀ x ∈ K, x ∈ W.elems) : ∃ l ∈ W.subs, ∀ x, x ∈ K ↔ x ∈ l := by
  by_contra hno
  push Not at hno
  have grow : ∀ k : ℕ, ∃ l ∈ W.subs, (∀ x ∈ l, x ∈ K) ∧ k ≤ l.length := by
    intro k
    induction k with
    | zero => exact ⟨[1], (reaches W hW).1, by simp [K.one_mem], Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨l, hl, hlK, hk⟩ := ih
      obtain ⟨g, hg⟩ := hno l hl
      have hg' : g ∈ K ∧ g ∉ l := by
        rcases hg with h | h
        · exact h
        · exact absurd (hlK g h.2) h.1
      obtain ⟨m, hm, hgm, hlm, hmw⟩ := (reaches W hW).2 l hl g (hK g hg'.1) hg'.2
      refine ⟨m, hm, fun x hx => widen_sub K (widen_sub K ?_) x (hmw hx), ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hg'.1
        · exact hlK y hy
      · have : (g :: l).Subperm m :=
          (List.nodup_cons.2 ⟨hg'.2, nodup_subs W hW l hl⟩).subperm
            (List.cons_subset.2 ⟨hgm, hlm⟩)
        have := this.length_le
        simp only [List.length_cons] at this
        omega
  obtain ⟨l, hl, hlK, hk⟩ := grow (W.elems.length + 1)
  have := ((nodup_subs W hW l hl).subperm fun x hx => hK x (hlK x hx)).length_le
  omega

/-! ### Cosets, as sets and as lists -/

/-- `gH`. -/
def leftCoset {G : Type*} [Group G] (g : G) (H : Subgroup G) : Set G := {x | ∃ h ∈ H, x = g * h}

/-- `Hg`. -/
def rightCoset {G : Type*} [Group G] (H : Subgroup G) (g : G) : Set G := {x | ∃ h ∈ H, x = h * g}

/-- `gHg⁻¹`. -/
def conjugate {G : Type*} [Group G] (g : G) (H : Subgroup G) : Set G :=
  {x | ∃ h ∈ H, x = g * h * g⁻¹}

/-! ### JSON -/

def quote (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def array (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

inductive Answer where
  | bool (b : Bool)
  | place (i : ℕ)
  | places (l : List ℕ)

def Answer.json : Answer → String
  | .bool b => toString b
  | .place i => toString i
  | .places l => array (l.map toString)

/-- One row of a bank, as the page reads it. -/
structure Row where
  case : String
  world : String
  variant : String
  slots : List (String × String)
  options : List String := []
  notes : List String := []
  answer : Answer

def Row.json (r : Row) : String :=
  let field (k v : String) := quote k ++ ": " ++ v
  let list (k : String) (l : List String) := if l.isEmpty then [] else [field k (array (l.map quote))]
  "{" ++ ", ".intercalate
    ([field "case" (quote r.case), field "world" (quote r.world), field "variant" (quote r.variant),
      field "slots" ("{" ++ ", ".intercalate (r.slots.map fun s => field s.1 (quote s.2)) ++ "}")]
      ++ list "options" r.options ++ list "notes" r.notes ++ [field "answer" r.answer.json]) ++ "}"

/-- Print rows as one JSON array, one row to a line. -/
def printRows (l : List Row) : IO Unit := do
  IO.println "["
  IO.println (",\n".intercalate (l.map Row.json))
  IO.println "]"

/-- The order of listing: by the number of points moved, then by the notation. -/
def ordered (W : World) : Bool :=
  let keys := W.table.map fun c => ((c.map List.length).sum, c.tex)
  (keys.zip keys.tail).all fun (a, b) => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

#guard worlds.all ordered

end Arche.Drills
