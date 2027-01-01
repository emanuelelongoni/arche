import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Levels

abbrev Roads := List (ℕ × ℕ)
abbrev Room := List ℕ

def towns (levels : ℕ) : ℕ := 6 * levels + 4

def ports : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | j + 1 => (7 + 6 * j, 8 + 6 * j, 9 + 6 * j)

/-- Six copies of the given piece. The towns u, w, z and k are
labels 0, 1, 2 and 3. Each copy labels A through F consecutively. -/
def roads : Roads :=
  let pieces := (List.range 6).flatMap fun j =>
    let (u, w, z) := ports j
    let a := 4 + 6 * j
    let b := a + 1
    let c := a + 2
    let d := a + 3
    let e := a + 4
    let f := a + 5
    [(u, a), (w, b), (z, c), (a, b), (a, d), (b, e), (c, d), (c, f), (e, f)]
  let (u, w, z) := ports 6
  [(0, 1), (0, 2), (1, 2)] ++ pieces ++ [(u, 3), (w, 3), (z, 3)]

def neighbors (x : ℕ) : List ℕ :=
  roads.filterMap (fun (a, b) => if a = x then some b else if b = x then some a else none)

def table : Array (List ℕ) := ((List.range (towns 6)).map neighbors).toArray

theorem table_exact (x : ℕ) (h : x < towns 6) :
    table[x]?.getD [] = neighbors x := by
  simp [table, h]

/-- The starting round trip with first road u–A₁ and the closing road omitted. -/
def first : Room :=
  [0, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37,
    3, 39, 38, 35, 34, 31, 30, 27, 26, 23, 22, 19, 18, 15, 14, 11, 10, 7, 6, 2, 1]

def closes (p : Room) : Prop :=
  p.length = towns 6 ∧ p.Nodup ∧ (∀ x ∈ p, x < towns 6) ∧ p.take 2 = [0, 4] ∧
    ((p.zip (p.tail ++ p.take 1)).all fun (a, b) => (neighbors a).contains b) = true

/-- The room is stored in reverse order, and the optional town is the pivot of
the door just used. The return door has the same pivot in the new room. -/
abbrev State := Room × Option ℕ

def advance : State → Option State
  | (last :: prior :: rest, back) =>
    let room := last :: prior :: rest
    let openDoors := (table[last]?.getD []).filter
      (fun x => x != 0 && x != prior && some x != back)
    match openDoors with
    | [pivot] =>
      (room.idxOf? pivot).map fun cut =>
        ((room.take cut).reverse ++ room.drop cut, some pivot)
    | _ => none
  | _ => none

/-- If the repetition succeeds, all requested forward doors have been used. -/
def follow : ℕ → State → Option State
  | 0, state => some state
  | n + 1, state => (advance state).bind (follow n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enoughAtSix : (follow 1000 (first.reverse, none)).isSome = true := by
  decide +kernel

theorem howManyLevels :
    IsLeast {n : ℕ | 1000 ≤ (2 : ℕ) ^ n} 10 ∧ towns 10 = 64 ∧
    (2 : ℕ) ^ 9 = 512 ∧ (2 : ℕ) ^ 10 = 1024 ∧
    6 < (10 : ℕ) ∧ closes first ∧ (follow 1000 (first.reverse, none)).isSome = true := by
  refine ⟨⟨by decide, ?_⟩, by decide, by decide, by decide, by decide, ?_, enoughAtSix⟩
  · intro n hn
    by_contra h
    have low : 1000 ≤ (2 : ℕ) ^ n := hn
    have high : (2 : ℕ) ^ n ≤ 512 := (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : n ≤ 9)).trans_eq (by decide)
    omega
  · unfold closes
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro x h
    have bounded : first.all (fun i => decide (i < towns 6)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp bounded x h)

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Levels
