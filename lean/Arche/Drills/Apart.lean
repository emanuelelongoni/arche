import Arche.Drills.Perms

set_option autoImplicit false

/-!
The family `apart`: which of three sets is `gH`, which is `Hg`, and which is `gHg⁻¹`? The rows, and
the theorem that their keys are right.
-/

namespace Arche.Drills.Apart

open Equiv

inductive Kind where
  | left
  | right
  | conjugate
  deriving DecidableEq

/-- The set in a group that a kind names. -/
def Kind.set {G : Type*} [Group G] (k : Kind) (g : G) (H : Subgroup G) : Set G :=
  match k with
  | .left => leftCoset g H
  | .right => rightCoset H g
  | .conjugate => Drills.conjugate g H

/-- The element of that set that comes from `h`. -/
def Kind.of {G : Type*} [Group G] (k : Kind) (g h : G) : G :=
  match k with
  | .left => g * h
  | .right => h * g
  | .conjugate => g * h * g⁻¹

/-- That set as a list, in the order of `W`. -/
def list (W : World) (H : List (Perm (Fin W.n))) (g : Perm (Fin W.n)) (k : Kind) :
    List (Perm (Fin W.n)) :=
  W.elems.filter fun x => decide (x ∈ H.map (k.of g))

/-- The orders in which the three sets can stand. -/
def orders : List (List Kind) :=
  [[.left, .right, .conjugate], [.conjugate, .left, .right], [.right, .conjugate, .left],
   [.left, .conjugate, .right], [.right, .left, .conjugate], [.conjugate, .right, .left]]

/-- What a row speaks of: a group, a subgroup of it as a list, an element, the order in which the
three sets stand, and the one that is asked for. -/
structure Case where
  W : World
  H : List (Perm (Fin W.n))
  g : Perm (Fin W.n)
  order : List Kind
  asked : Kind

/-- A group, a subgroup and an element for which the three sets are different. -/
structure Setting where
  W : World
  H : List (Perm (Fin W.n))
  g : Perm (Fin W.n)

def settings : List Setting :=
  worlds.flatMap fun W =>
    (W.subs.filter fun l => decide (l.length = 2 ∨ l.length = 3)).flatMap fun H =>
      (W.elems.filter fun g => decide (list W H g .left ≠ list W H g .right ∧
        list W H g .left ≠ list W H g .conjugate ∧
        list W H g .right ≠ list W H g .conjugate)).map fun g => ⟨W, H, g⟩

def cases : List Case :=
  settings.zipIdx.flatMap fun (s, i) =>
    [(Kind.left, 0), (Kind.right, 1), (Kind.conjugate, 2)].map fun (k, j) =>
      ⟨s.W, s.H, s.g, orders.getD ((i + 2 * j + i / 6) % 6) [.left, .right, .conjugate], k⟩

/-- The key: the place of the set that is asked for. -/
def key (c : Case) : ℕ := c.order.idxOf c.asked

def Kind.name : Kind → String
  | .left => "left"
  | .right => "right"
  | .conjugate => "conjugate"

def Kind.tex : Kind → String
  | .left => "gH"
  | .right => "Hg"
  | .conjugate => "gHg^{-1}"

def option (c : Case) (k : Kind) : String :=
  "$\\lbrace " ++ c.W.names (list c.W c.H c.g k) ++ " \\rbrace$"

def note (c : Case) (k : Kind) : String :=
  if k = c.asked then "" else "That is $" ++ k.tex ++ "$."

def row (c : Case) : Row where
  case := c.W.key ++ ":" ++ c.W.codes c.H ++ ":" ++ c.W.code c.g ++ ":" ++ c.asked.name
  world := c.W.key
  variant := c.asked.name
  slots := [("G", c.W.tex), ("H", c.W.names c.H), ("g", c.W.name c.g)]
  options := c.order.map (option c)
  notes := c.order.map (note c)
  answer := .place (key c)

def rows : List Row := cases.map row

def print : IO Unit := printRows rows

/-- In every group: if `l` lists the elements of `H`, the set of a kind is the image of `l`. -/
theorem mem_set_iff {G : Type*} [Group G] (H : Subgroup G) (l : List G)
    (hl : ∀ x, x ∈ H ↔ x ∈ l) (g : G) (k : Kind) (x : G) :
    x ∈ k.set g H ↔ x ∈ l.map (k.of g) := by
  cases k <;>
    simp only [Kind.set, Kind.of, leftCoset, rightCoset, Drills.conjugate, Set.mem_ofPred_eq,
      List.mem_map, hl, eq_comm]

/-- `gHg⁻¹` is a subgroup, in every group. -/
theorem conjugate_subgroup {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    ∃ K : Subgroup G, (K : Set G) = Drills.conjugate g H :=
  ⟨{ carrier := Drills.conjugate g H
     one_mem' := ⟨1, H.one_mem, by group⟩
     mul_mem' := by
       rintro _ _ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
       exact ⟨h * k, H.mul_mem hh hk, by group⟩
     inv_mem' := by
       rintro _ ⟨h, hh, rfl⟩
       exact ⟨h⁻¹, H.inv_mem hh, by group⟩ }, rfl⟩

/-- What is true of a case: `H` is a subgroup of the group with 2 or 3 elements, `g` is in the
group, the three sets are different, the list shown for each kind has exactly the elements of the
set of that kind, the options are the three sets in some order, and the key is the place of the one
that is asked for and of no other. -/
def Right (c : Case) : Prop :=
  c.W ∈ worlds ∧ (c.H.length = 2 ∨ c.H.length = 3) ∧ c.H ⊆ c.W.elems ∧ c.g ∈ c.W.elems ∧
  c.order.Perm [.left, .right, .conjugate] ∧
  (∀ i, c.order[i]? = some c.asked ↔ i = key c) ∧
  ∃ H : Subgroup (Perm (Fin c.W.n)), (∀ x, x ∈ H ↔ x ∈ c.H) ∧
    (∀ k x, x ∈ list c.W c.H c.g k ↔ x ∈ k.set c.g H) ∧
    ∀ k k' : Kind, k.set c.g H = k'.set c.g H → k = k'

theorem orders_perm : ∀ o ∈ orders, o.Perm [.left, .right, .conjugate] := by decide

theorem place_iff (o : List Kind) (ho : o ∈ orders) (k : Kind) (i : ℕ) :
    o[i]? = some k ↔ i = o.idxOf k := by
  have hp := orders_perm o ho
  have hnd : o.Nodup := hp.nodup_iff.2 (by decide)
  have hk : k ∈ o := hp.mem_iff.2 (by cases k <;> decide)
  constructor
  · intro h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact (hnd.idxOf_getElem i hi).symm
  · rintro rfl
    exact List.getElem?_idxOf hk

theorem right_of_mem : ∀ c ∈ cases, Right c := by
  intro c hc
  simp only [cases, List.mem_flatMap] at hc
  obtain ⟨⟨s, i⟩, hs, hc⟩ := hc
  obtain ⟨⟨k, j⟩, -, rfl⟩ := List.mem_map.1 hc
  have hs : s ∈ settings := (List.mem_zipIdx' hs).2 ▸ List.getElem_mem _
  simp only [settings, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨W, hW, l, hl, g, hg, rfl⟩ := hs
  obtain ⟨hl, hlen⟩ := List.mem_filter.1 hl
  obtain ⟨hg, hne⟩ := List.mem_filter.1 hg
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hne
  obtain ⟨hcl, hsub⟩ := closed_subs W hW l hl
  obtain ⟨-, hmul, hinv⟩ := closed_elems W hW
  have ho : orders.getD ((i + 2 * j + i / 6) % 6) [.left, .right, .conjugate] ∈ orders := by
    have : (i + 2 * j + i / 6) % 6 < orders.length := Nat.mod_lt _ (by decide)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
    exact List.getElem_mem _
  have hset := mem_set_iff hcl.subgroup l hcl.mem g
  have hlist : ∀ k x, x ∈ list W l g k ↔ x ∈ k.set g hcl.subgroup := by
    intro k x
    rw [hset k x, list, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    have hy := hsub hy
    cases k
    · exact hmul _ hg _ hy
    · exact hmul _ hy _ hg
    · exact hmul _ (hmul _ hg _ hy) _ (hinv _ hg)
  have heq : ∀ k k' : Kind, k.set g hcl.subgroup = k'.set g hcl.subgroup →
      list W l g k = list W l g k' := by
    intro k k' h
    apply List.filter_congr
    intro x _
    rw [decide_eq_decide, ← hset k x, ← hset k' x, h]
  refine ⟨hW, of_decide_eq_true hlen, hsub, hg, orders_perm _ ho, place_iff _ ho k,
    hcl.subgroup, hcl.mem, hlist, ?_⟩
  intro k k' h
  have := heq k k' h
  cases k <;> cases k' <;> first
    | rfl
    | exact absurd this h1
    | exact absurd this h2
    | exact absurd this h3
    | exact absurd this.symm h1
    | exact absurd this.symm h2
    | exact absurd this.symm h3

/-- Certificate for the family `apart`: in every group `g` is in `gH` and in `Hg`, and `gHg⁻¹` is a
subgroup and contains `e`; and every row is made from a case whose key is right. -/
theorem certificate :
    (∀ {G : Type*} [Group G] (H : Subgroup G) (g : G),
      g ∈ leftCoset g H ∧ g ∈ rightCoset H g ∧ 1 ∈ Drills.conjugate g H ∧
      ∃ K : Subgroup G, (K : Set G) = Drills.conjugate g H) ∧
    ∀ r ∈ rows, ∃ c ∈ cases, r = row c ∧ Right c ∧ r.answer = .place (key c) ∧
      r.options = c.order.map (option c) ∧ r.notes = c.order.map (note c) ∧
      r.variant = c.asked.name := by
  refine ⟨fun H g => ⟨⟨1, H.one_mem, by group⟩, ⟨1, H.one_mem, by group⟩, ⟨1, H.one_mem, by group⟩,
    conjugate_subgroup H g⟩, fun r hr => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  exact ⟨c, hc, rfl, right_of_mem c hc, rfl, rfl, rfl, rfl⟩

end Arche.Drills.Apart
