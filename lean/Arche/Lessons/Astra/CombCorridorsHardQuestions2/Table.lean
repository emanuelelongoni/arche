import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Table

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch


/-! The dot of the ten-step table is w,z or z,w according to its direction.
The initial vertex u is retained in each row. -/

abbrev O := Port ⊕ Fin 6
abbrev T := O ⊕ Unit
local instance : DecidableRel (old nested).Adj :=
  plugDec nested point (plugDec triangle ⟨shell.net, front⟩ triDec shellDec) pointDec

theorem cubic : Cubic (old nested) := by
  intro x
  have eq : (old nested).neighborSet x =
      ↑(Finset.univ.filter (fun y => (old nested).Adj x y)) := by ext; simp
  rw [eq, Set.ncard_coe_finset]
  clear eq
  revert x
  decide +kernel

private abbrev U : T := .inl (.inl 0)
private abbrev W : T := .inl (.inl 1)
private abbrev Z : T := .inl (.inl 2)
private abbrev A : T := .inl (.inr 0)
private abbrev B : T := .inl (.inr 1)
private abbrev C : T := .inl (.inr 2)
private abbrev D : T := .inl (.inr 3)
private abbrev E : T := .inl (.inr 4)
private abbrev F : T := .inl (.inr 5)

abbrev row0 : List T := [U, A, D, C, F, k O, E, B, W, Z]
private abbrev row1 : List T := [U, A, D, C, Z, W, B, E, k O, F]
private abbrev row2 : List T := [U, A, D, C, Z, W, B, E, F, k O]
private abbrev row3 : List T := [U, A, D, k O, F, E, B, W, Z, C]
private abbrev row4 : List T := [U, A, D, k O, F, C, Z, W, B, E]
private abbrev row5 : List T := [U, A, D, k O, E, B, W, Z, C, F]
private abbrev row6 : List T := [U, A, D, k O, E, F, C, Z, W, B]
private abbrev row7 : List T := [U, A, B, W, Z, C, F, E, k O, D]
private abbrev row8 : List T := [U, A, B, W, Z, C, D, k O, E, F]
private abbrev row9 : List T := [U, A, B, W, Z, C, D, k O, F, E]
abbrev row10 : List T := [U, A, B, E, F, k O, D, C, Z, W]

private theorem tour₀ : Tour (old nested) row0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem tour₁₀ : Tour (old nested) row10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def first : Outside nested point (.inl 0) (.inl (.inr 0)) :=
  ⟨row0, ⟨⟨tour₀, rfl⟩, rfl⟩, .inl 2, rfl⟩

def last : Outside nested point (.inl 0) (.inl (.inr 0)) :=
  ⟨row10, ⟨⟨tour₁₀, rfl⟩, rfl⟩, .inl 1, rfl⟩

private theorem door0 : Door (old nested) U row0 C row1 :=
  ⟨⟨[U, A, D], [F, k O, E, B, W, Z], rfl, rfl,
    by decide, Z, rfl, by decide +kernel⟩, by decide⟩

private theorem door1 : Door (old nested) U row1 E row2 :=
  ⟨⟨[U, A, D, C, Z, W, B], [k O, F], rfl, rfl,
    by decide, F, rfl, by decide +kernel⟩, by decide⟩

private theorem door2 : Door (old nested) U row2 D row3 :=
  ⟨⟨[U, A], [C, Z, W, B, E, F, k O], rfl, rfl,
    by decide, k O, rfl, by decide +kernel⟩, by decide⟩

private theorem door3 : Door (old nested) U row3 F row4 :=
  ⟨⟨[U, A, D, k O], [E, B, W, Z, C], rfl, rfl,
    by decide, C, rfl, by decide +kernel⟩, by decide⟩

private theorem door4 : Door (old nested) U row4 (k O) row5 :=
  ⟨⟨[U, A, D], [F, C, Z, W, B, E], rfl, rfl,
    by decide, E, rfl, by decide +kernel⟩, by decide⟩

private theorem door5 : Door (old nested) U row5 E row6 :=
  ⟨⟨[U, A, D, k O], [B, W, Z, C, F], rfl, rfl,
    by decide, F, rfl, by decide +kernel⟩, by decide⟩

private theorem door6 : Door (old nested) U row6 A row7 :=
  ⟨⟨[U], [D, k O, E, F, C, Z, W, B], rfl, rfl,
    by decide, B, rfl, by decide +kernel⟩, by decide⟩

private theorem door7 : Door (old nested) U row7 C row8 :=
  ⟨⟨[U, A, B, W, Z], [F, E, k O, D], rfl, rfl,
    by decide, D, rfl, by decide +kernel⟩, by decide⟩

private theorem door8 : Door (old nested) U row8 (k O) row9 :=
  ⟨⟨[U, A, B, W, Z, C, D], [E, F], rfl, rfl,
    by decide, F, rfl, by decide +kernel⟩, by decide⟩

private theorem door9 : Door (old nested) U row9 B row10 :=
  ⟨⟨[U, A], [W, Z, C, D, k O, F, E], rfl, rfl,
    by decide, E, rfl, by decide +kernel⟩, by decide⟩

abbrev pivots10 : List T := [C, E, D, F, k O, E, A, C, k O, B]

/-- The stay at k starts from F. Both steps pivoting at k enter from D. -/
theorem ten (t s : Port → ℕ) :
    Steps (Door (old nested) (.inl (.inl 0))) (cost nested t s)
      first.val pivots10 last.val (8 + s 2 + 2 * t 0) := by
  have walk : Steps (Door (old nested) U) (cost nested t s) row0 pivots10 row10
      (cost nested t s row0 C +
       (cost nested t s row1 E +
       (cost nested t s row2 D +
       (cost nested t s row3 F +
       (cost nested t s row4 (k O) +
       (cost nested t s row5 E +
       (cost nested t s row6 A +
       (cost nested t s row7 C +
       (cost nested t s row8 (k O) +
       (cost nested t s row9 B + 0)))))))))) := by
    refine .cons door0 ?_ (by decide)
    refine .cons door1 ?_ (by decide)
    refine .cons door2 ?_ (by decide)
    refine .cons door3 ?_ (by decide)
    refine .cons door4 ?_ (by decide)
    refine .cons door5 ?_ (by decide)
    refine .cons door6 ?_ (by decide)
    refine .cons door7 ?_ (by decide)
    refine .cons door8 ?_ (by decide)
    refine .cons door9 ?_ (by decide)
    exact .nil _
  have entry2 : entry nested row2 = 2 :=
    entry_last (H := nested) (p := 2)
      (A := [.inl 0, .inr 0, .inr 3, .inr 2, .inl 2, .inl 1, .inr 1, .inr 4, .inr 5]) rfl
  have entry4 : entry nested row4 = 0 :=
    entry_small (H := nested) (p := 0)
      (A := [.inl 0, .inr 0, .inr 3]) rfl [.inr 5, .inr 2, .inl 2, .inl 1, .inr 1, .inr 4]
  have entry8 : entry nested row8 = 0 :=
    entry_small (H := nested) (p := 0)
      (A := [.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3]) rfl [.inr 4, .inr 5]
  have h0 : cost nested t s row0 C = 1 := by
    exact cost_out (show Exterior row0 from ⟨.inl 2, rfl⟩)
  have h1 : cost nested t s row1 E = 1 := by
    exact cost_out (show Exterior row1 from ⟨.inr 5, rfl⟩)
  have h2 : cost nested t s row2 D = 1 + s 2 := by
    rw [cost_in (show row2.getLast? = some (k O) from rfl), entry2]
  have h3 : cost nested t s row3 F = 1 := by
    exact cost_out (show Exterior row3 from ⟨.inr 2, rfl⟩)
  have h4 : cost nested t s row4 (k O) = t 0 := by
    rw [cost_pass (show Exterior row4 from ⟨.inr 4, rfl⟩), entry4]
  have h5 : cost nested t s row5 E = 1 := by
    exact cost_out (show Exterior row5 from ⟨.inr 5, rfl⟩)
  have h6 : cost nested t s row6 A = 1 := by
    exact cost_out (show Exterior row6 from ⟨.inr 1, rfl⟩)
  have h7 : cost nested t s row7 C = 1 := by
    exact cost_out (show Exterior row7 from ⟨.inr 3, rfl⟩)
  have h8 : cost nested t s row8 (k O) = t 0 := by
    rw [cost_pass (show Exterior row8 from ⟨.inr 5, rfl⟩), entry8]
  have h9 : cost nested t s row9 B = 1 := by
    exact cost_out (show Exterior row9 from ⟨.inr 4, rfl⟩)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at walk
  rw [show 8 + s 2 + 2 * t 0 =
      1 + (1 + (1 + s 2 + (1 + (t 0 + (1 + (1 + (1 + (t 0 + (1 + 0))))))))) by omega]
  exact walk

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Table
