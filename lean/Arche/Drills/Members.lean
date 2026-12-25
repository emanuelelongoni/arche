import Arche.Drills.Perms

set_option autoImplicit false

/-!
The family `members`: mark the elements of `gH` or of `Hg`. The rows, and the theorem that their
keys are right.
-/

namespace Arche.Drills.Members

open Equiv

inductive Side where
  | left
  | right
  deriving DecidableEq

/-- What a row speaks of: a group, a subgroup of it as a list, an element, and a side. -/
structure Case where
  W : World
  H : List (Perm (Fin W.n))
  g : Perm (Fin W.n)
  side : Side

/-- The coset that is asked for: `gH` or `Hg`. -/
def Side.coset {G : Type*} [Group G] (s : Side) (g : G) (H : Subgroup G) : Set G :=
  match s with
  | .left => leftCoset g H
  | .right => rightCoset H g

/-- The two factors, in the order in which they are written. -/
def Side.factors {G : Type*} (s : Side) (g h : G) : G × G :=
  match s with
  | .left => (g, h)
  | .right => (h, g)

def cases : List Case :=
  [S3, D4].flatMap fun W =>
    (W.subs.filter fun l => decide (l.length = 2 ∨ l.length = 3)).flatMap fun H =>
      (W.elems.filter fun g => decide (g ∉ H)).flatMap fun g =>
        [Side.left, Side.right].map fun s => ⟨W, H, g, s⟩

/-- The products that the explanation lists, one for each element of `H`. -/
def products (c : Case) : List (Perm (Fin c.W.n)) :=
  c.H.map fun h => (c.side.factors c.g h).1 * (c.side.factors c.g h).2

/-- The key: the places of the options that are among the products. -/
def key (c : Case) : List ℕ :=
  (List.range c.W.elems.length).filter fun i => (c.W.elems[i]?).any fun x => decide (x ∈ products c)

def sideName : Side → String
  | .left => "left"
  | .right => "right"

def line (c : Case) (h : Perm (Fin c.W.n)) : String :=
  let f := c.side.factors c.g h
  c.W.name f.1 ++ "\\cdot " ++ c.W.name f.2 ++ " = " ++ c.W.name (f.1 * f.2)

def row (c : Case) : Row where
  case := c.W.key ++ ":" ++ c.W.codes c.H ++ ":" ++ c.W.code c.g ++ ":" ++ sideName c.side
  world := c.W.key
  variant := sideName c.side
  slots := [("G", c.W.tex), ("H", c.W.names c.H), ("g", c.W.name c.g),
    ("products", ",\\; ".intercalate (c.H.map (line c)))]
  options := c.W.elems.map fun x => "$" ++ c.W.name x ++ "$"
  answer := .places (key c)

def rows : List Row := cases.map row

def print : IO Unit := printRows rows

/-- In every group: if `l` lists the elements of `H`, then the products of `g` with the entries of
`l` are exactly the elements of the coset. -/
theorem mem_coset_iff {G : Type*} [Group G] (H : Subgroup G) (l : List G)
    (hl : ∀ x, x ∈ H ↔ x ∈ l) (g : G) (s : Side) (x : G) :
    x ∈ s.coset g H ↔ x ∈ l.map fun h => (s.factors g h).1 * (s.factors g h).2 := by
  cases s <;>
    simp only [Side.coset, Side.factors, leftCoset, rightCoset, Set.mem_ofPred_eq, List.mem_map, hl,
      eq_comm]

/-- What is true of a case: `H` is a subgroup of the group with 2 or 3 elements and `g` is an
element outside it, the products listed are exactly the elements of the coset, all of them are
among the options, and the key lists exactly the places of the options that lie in the coset. -/
def Right (c : Case) : Prop :=
  c.W ∈ [S3, D4] ∧ (c.H.length = 2 ∨ c.H.length = 3) ∧ c.H ⊆ c.W.elems ∧ c.g ∈ c.W.elems ∧
  c.g ∉ c.H ∧
  ∃ H : Subgroup (Perm (Fin c.W.n)), (∀ x, x ∈ H ↔ x ∈ c.H) ∧
    (∀ x, x ∈ c.side.coset c.g H ↔ x ∈ products c) ∧
    (∀ x ∈ c.side.coset c.g H, x ∈ c.W.elems) ∧
    ∀ i, i ∈ key c ↔ ∃ x, c.W.elems[i]? = some x ∧ x ∈ c.side.coset c.g H

theorem right_of_mem : ∀ c ∈ cases, Right c := by
  intro c hc
  simp only [cases, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨W, hW, l, hl, g, hg, s, -, rfl⟩ := hc
  obtain ⟨hl, hlen⟩ := List.mem_filter.1 hl
  obtain ⟨hg, hgl⟩ := List.mem_filter.1 hg
  have hW' : W ∈ worlds := by
    simp only [worlds, List.mem_cons, List.not_mem_nil, or_false] at hW ⊢
    tauto
  obtain ⟨hcl, hsub⟩ := closed_subs W hW' l hl
  have hmul := (closed_elems W hW').2.1
  have hco := mem_coset_iff hcl.subgroup l hcl.mem g s
  refine ⟨hW, of_decide_eq_true hlen, hsub, hg, of_decide_eq_true hgl, hcl.subgroup, hcl.mem,
    hco, ?_, ?_⟩
  · intro x hx
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 ((hco x).1 hx)
    cases s
    · exact hmul _ hg _ (hsub hh)
    · exact hmul _ (hsub hh) _ hg
  · intro i
    simp only [key, List.mem_filter, List.mem_range, Option.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨-, x, hx, hm⟩
      exact ⟨x, hx, (hco x).2 hm⟩
    · rintro ⟨x, hx, hm⟩
      exact ⟨(List.getElem?_eq_some_iff.1 hx).1, x, hx, (hco x).1 hm⟩

/-- Certificate for the family `members`: the rule in every group, and every row is made from a
case to which the rule has been applied. -/
theorem certificate :
    (∀ {G : Type*} [Group G] (H : Subgroup G) (l : List G), (∀ x, x ∈ H ↔ x ∈ l) → ∀ g x : G,
      (x ∈ leftCoset g H ↔ x ∈ l.map fun h => g * h) ∧
      (x ∈ rightCoset H g ↔ x ∈ l.map fun h => h * g)) ∧
    ∀ r ∈ rows, ∃ c ∈ cases, r = row c ∧ Right c ∧ r.answer = .places (key c) ∧
      r.options = c.W.elems.map (fun x => "$" ++ c.W.name x ++ "$") ∧
      (r.variant = "left" ↔ c.side = .left) ∧ (r.variant = "right" ↔ c.side = .right) := by
  refine ⟨fun H l hl g x =>
    ⟨mem_coset_iff H l hl g .left x, mem_coset_iff H l hl g .right x⟩, fun r hr => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  refine ⟨c, hc, rfl, right_of_mem c hc, rfl, rfl, ?_⟩
  simp only [row]
  cases c.side <;> decide

end Arche.Drills.Members
