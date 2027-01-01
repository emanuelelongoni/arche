import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Examples

abbrev Roads := List (ℕ × ℕ)
abbrev Path := List ℕ

/-- The roads are undirected. -/
def neighbors (roads : Roads) (x : ℕ) : List ℕ :=
  (roads.filterMap fun (a, b) => if a = x then some b else if b = x then some a else none).eraseDups

def neighborTable (roads : Roads) (order : ℕ) : Array (List ℕ) :=
  ((List.range order).map (neighbors roads)).toArray

theorem neighborTable_exact (roads : Roads) {order v : ℕ} (h : v < order) :
    (neighborTable roads order)[v]?.getD [] = neighbors roads v := by
  simp [neighborTable, h]

/-- The choices after the fixed edge, with the length, roads, and prohibition on
revisiting any vertex checked at each step. -/
def ValidSuffix (adjacency : Array (List ℕ)) : ℕ → ℕ → Path → Path → Prop
  | 0, _, _, suffix => suffix = []
  | _ + 1, _, _, [] => False
  | fuel + 1, last, seen, x :: xs =>
    x ∈ (adjacency[last]?.getD []) ∧ x ∉ seen ∧ ValidSuffix adjacency fuel x (x :: seen) xs

def suffixes (adjacency : Array (List ℕ)) : ℕ → ℕ → Path → List Path
  | 0, _, _ => [[]]
  | fuel + 1, last, seen =>
    ((adjacency[last]?.getD [])).flatMap fun x =>
      if x ∈ seen then [] else (suffixes adjacency fuel x (x :: seen)).map (x :: ·)

theorem mem_suffixes (adjacency : Array (List ℕ)) (fuel last : ℕ) (seen suffix : Path) :
    suffix ∈ suffixes adjacency fuel last seen ↔ ValidSuffix adjacency fuel last seen suffix := by
  induction fuel generalizing last seen suffix with
  | zero => simp [suffixes, ValidSuffix]
  | succ fuel ih =>
    cases suffix with
    | nil =>
      simp only [suffixes, ValidSuffix, List.mem_flatMap, iff_false]
      rintro ⟨x, _, found⟩
      split at found <;> simp at found
    | cons h t =>
      simp only [suffixes, ValidSuffix, List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, found⟩
        split at found
        · simp at found
        · rename_i unused
          obtain ⟨tail, ht, eq⟩ := List.mem_map.mp found
          obtain ⟨rfl, rfl⟩ := List.cons.inj eq
          exact ⟨hx, unused, (ih _ _ _).1 ht⟩
      · rintro ⟨hx, unused, ht⟩
        exact ⟨h, hx, by simp only [ite_eq_right unused, List.mem_map]; exact ⟨t, (ih _ _ _).2 ht, rfl⟩⟩

def rooms (roads : Roads) (order u v : ℕ) : List Path :=
  (suffixes (neighborTable roads order) (order - 2) v [u, v]).map (fun xs => u :: v :: xs)

/-- Closing paths through all vertices, in the chosen edge orientation. -/
def cycles (roads : Roads) (order u v : ℕ) : List Path :=
  (rooms roads order u v).filter (fun p => (neighbors roads (p.getLastD v)).contains u)

theorem mem_cycles (roads : Roads) (order u v : ℕ) (xs : Path) :
    u :: v :: xs ∈ cycles roads order u v ↔
      ValidSuffix (neighborTable roads order) (order - 2) v [u, v] xs ∧ u ∈ neighbors roads ((u :: v :: xs).getLastD v) := by
  simp [cycles, rooms, mem_suffixes]

/-- Cut at an interior vertex adjacent to the end and reverse the remaining suffix. -/
def doors (roads : Roads) (p : Path) : List Path :=
  (List.range p.length).filterMap fun i =>
    if 0 < i ∧ i + 2 < p.length ∧ p[i]! ∈ neighbors roads (p.getLastD 0) then
      some (p.take (i + 1) ++ (p.drop (i + 1)).reverse)
    else none

/-- The terminal room is included. Exhausted fuel, or ambiguous forward doors, returns no trace. -/
def trace (roads : Roads) : ℕ → Option Path → Path → Option (List Path)
  | 0, _, _ => none
  | fuel + 1, previous, p =>
    match (doors roads p).filter (fun next => some next != previous) with
    | [] => some [p]
    | [next] => (trace roads fuel (some p) next).map (p :: ·)
    | _ => none

def edgeKey (roads : Roads) (p : Path) : Roads :=
  let oriented := p.zip (p.tail ++ p.take 1)
  roads.filter fun (a, b) => oriented.contains (a, b) || oriented.contains (b, a)

/-- The eight vertices of the cube are the three-bit labels, with edges between
labels differing in exactly one bit. -/
def cube : Roads :=
  [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7),
    (4, 5), (4, 6), (5, 7), (6, 7)]

/-- This predicate checks both the exact first stopping time and the other terminal cycle. -/
def stopsAtOther (roads : Roads) (closed : List Path) (fuel steps : ℕ) (p : Path) : Prop :=
  match trace roads fuel none p with
  | none => False
  | some rooms =>
    rooms.length = steps + 1 ∧ rooms.Nodup ∧
      (∃ last, rooms.getLast? = some last ∧ last ∈ closed ∧ last ≠ p)

/-- A decidable version for these finite fixed examples. -/
def certifiesStop (roads : Roads) (closed : List Path) (fuel steps : ℕ) (p : Path) : Bool :=
  match trace roads fuel none p with
  | none => false
  | some rooms =>
    decide (rooms.length = steps + 1) && decide rooms.Nodup &&
      (rooms.getLast?.any fun last => closed.contains last && last != p)

theorem certifiesStop_iff (roads : Roads) (closed : List Path) (fuel steps : ℕ) (p : Path) :
    certifiesStop roads closed fuel steps p = true ↔ stopsAtOther roads closed fuel steps p := by
  unfold certifiesStop stopsAtOther
  split
  · simp
  · rename_i rooms _
    cases rooms.getLast? <;> simp [and_assoc]

private theorem cube_check :
    (List.range 8).all (fun u =>
      (neighbors cube u).all fun v =>
        let closed := cycles cube 8 u v
        decide ((closed.map (edgeKey cube)).eraseDups.length = 4) &&
          (rooms cube 8 u v).all (fun p => decide ((doors cube p).length = 1 ↔ p ∈ closed)) &&
          closed.all (certifiesStop cube closed 3 2)) = true := by
  decide +kernel

theorem cube_certificate (u v : ℕ) (hu : u < 8) (edge : v ∈ neighbors cube u) :
    (((cycles cube 8 u v).map (edgeKey cube)).eraseDups).length = 4 ∧
    (∀ p ∈ rooms cube 8 u v, (doors cube p).length = 1 ↔ p ∈ cycles cube 8 u v) ∧
    ∀ p ∈ cycles cube 8 u v, stopsAtOther cube (cycles cube 8 u v) 3 2 p := by
  have checked := List.all_eq_true.mp (List.all_eq_true.mp cube_check u (List.mem_range.mpr hu)) v edge
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, certifiesStop_iff, and_assoc] at checked
  exact checked

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Examples
