import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod

namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Board

abbrev Square := ℤ × ℤ

def jumps : Finset Square :=
  {(1,2), (1,-2), (-1,2), (-1,-2), (2,1), (2,-1), (-2,1), (-2,-1)}

def ball : ℕ → Finset Square
  | 0 => {(0,0)}
  | n+1 => ball n ∪ jumps.biUnion fun d => (ball n).image (d + ·)

def Reach (p : Square) (n : ℕ) :=
  ∃ l : List Square, (∀ d ∈ l, d ∈ jumps) ∧ l.length ≤ n ∧ l.sum = p

theorem mem_ball (p : Square) (n : ℕ) : p ∈ ball n ↔ Reach p n := by
  induction n generalizing p with
  | zero =>
    simp [ball,Reach,Prod.zero_def]
  | succ n ih =>
    rw [ball,Finset.mem_union,ih,Finset.mem_biUnion]
    constructor
    · rintro (⟨l,h,d,rfl⟩|⟨a,ha,hm⟩)
      · exact ⟨l,h,d.trans (Nat.le_succ n),rfl⟩
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨l,h,d,rfl⟩ := (ih q).mp hq
      exact ⟨a::l,by simp [ha,h],Nat.succ_le_succ d,by simp⟩
    · rintro ⟨l,h,d,rfl⟩
      cases l with
      | nil => exact Or.inl ⟨[],by simp,by simp,rfl⟩
      | cons a t =>
        refine Or.inr ⟨a,h _ (by simp),Finset.mem_image.mpr ⟨t.sum, (ih _).mpr ?_,by simp⟩⟩
        exact ⟨t, fun b hb => h b (List.mem_cons_of_mem _ hb), Nat.le_of_succ_le_succ d,rfl⟩

def depth (x y : ℤ) := match max x.natAbs y.natAbs, min x.natAbs y.natAbs with
  | 0,0 => 0
  | 1,0 => 3
  | 2,0 => 2
  | 3,0 => 3
  | 1,1 => 2
  | 2,1 => 1
  | 3,1 => 2
  | 2,2 => 4
  | 3,2 => 3
  | 3,3 => 2
  | _,_ => 5

def pos (i : Fin 7) : ℤ := i.val - (3 : ℤ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem table : ∀ i j : Fin 7,
    (pos i,pos j) ∈ ball (depth (pos i) (pos j)) ∧
    (depth (pos i) (pos j) = 0 ∨ (pos i,pos j) ∉ ball (depth (pos i) (pos j) - 1)) := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Board
