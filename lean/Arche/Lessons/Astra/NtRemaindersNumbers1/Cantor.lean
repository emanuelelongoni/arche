import Arche.Lessons.Astra.NtRemaindersNumbers1.Shared

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Cantor
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared


/-- The diagonal scheme cited in the statement, in both orientations. -/
def start (s : ℕ) := (s+1).choose 2
def number (z : Grid) := start (z.1+z.2) + z.1

theorem succ (s : ℕ) : start (s+1) = start s + s + 1 := by
  unfold start
  rw [Nat.choose_succ_succ' (s+1) 1,Nat.choose_one_right, show 1+1=2 from rfl]
  omega

theorem span (x y : ℕ) : start (x+y) ≤ number (x,y) ∧ number (x,y) < start (x+y+1) := by
  rw [succ]
  simp only [number]
  omega

theorem mono : Monotone start := fun _ _ h => Nat.choose_le_choose 2 (Nat.add_le_add_right h 1)

theorem bij : Bijective number := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ e
    have a := span x y
    have b := span u v
    rcases lt_trichotomy (x+y) (u+v) with l | q | l
    · have h : start (x+y+1) ≤ start (u+v) := mono l
      omega
    · simp only [number,q] at e
      exact Prod.ext (by dsimp;omega) (by dsimp;omega)
    · have h : start (u+v+1) ≤ start (x+y) := mono l
      omega
  · intro n
    have low (s : ℕ) : s ≤ start s := by
      induction s with
      | zero => omega
      | succ s ih => rw [succ];omega
    have ex : ∃ s, n < start (s+1) := ⟨n, low (n+1)⟩
    let s := Nat.find ex
    have hi : n < start (s+1) := Nat.find_spec ex
    have lo : start s ≤ n := by
      by_cases z : s = 0
      · rw [z]
        exact (by decide : start 0 ≤ 0).trans (Nat.zero_le _)
      · have prev : s-1 < Nat.find ex := Nat.sub_lt (by omega : 0 < s) (by decide)
        have h := not_lt.mp (Nat.find_min ex prev)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
    rw [succ] at hi
    let x := n-start s
    have lx : x ≤ s := by unfold x;omega
    refine ⟨(x,s-x),?_⟩
    simp only [number,Nat.add_sub_of_le lx]
    unfold x
    omega

def pairing : Numbering := Equiv.ofBijective number bij

theorem eval (x y : ℕ) : (pairing (x,y) : ℝ) =
    ((x:ℝ)+y)*(x+y+1)/2+x := by
  have t := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_choose_two (x+y+1))
  rw [Nat.add_sub_cancel] at t
  push_cast at t
  change ((start (x+y) + x : ℕ) : ℝ) = _
  unfold start
  push_cast
  linarith
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Cantor

