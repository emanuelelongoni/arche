import Arche.Lessons.Astra.LevelsAboveTreatises.Moves
import Arche.Lessons.Astra.LevelsAboveTreatises.CountsChain
import Arche.Lessons.Astra.LevelsAboveTreatises.CountsFork
namespace Arche.Lessons.Astra.LevelsAboveTreatises.Lengths
open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Moves

theorem series :
    (∀ n, positive (path n) = n*(n+1)/2) ∧
    ∀ r ≥ 2, positive (tri 2 2 r) = (r+2)*(r+1) := by
  constructor
  · intro n
    obtain ⟨hp,hc⟩ := CountsChain.chain n
    rw [double hp] at hc
    rw [← hc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · intro r hr
    obtain ⟨hp,hc⟩ := CountsFork.fork r (by omega)
    rw [double hp] at hc
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]

/-- A trace supplies the knot and the signed number there at each move.
Check all readings against the accumulated effects, and check the final board. -/
def valid (Q : Quiv I A) : List (I × ℤ) → (I → ℤ) → Bool
  | [], c => decide (∀ i, 0 ≤ c i)
  | (i,t)::l, c => decide (t < 0 ∧ c i = t) && valid Q l (fun j => c j - t * bill Q i j)

theorem run {Q : Quiv I A} (hc : Q.Connected) (hl : Dynkin.OnList Q)
    (l : List (I × ℤ)) (c : I → ℤ) (h : valid Q l c = true) :
    count Q (fun i => (c i : ℝ)) = l.length := by
  induction l generalizing c with
  | nil =>
    simp [valid] at h
    exact done _ (fun i => by exact_mod_cast h i)
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ht,rfl⟩,h⟩ := h
    rw [tally hc (good hl) (legal (fun i => (c i:ℝ)) i (by exact_mod_cast ht))]
    unfold afterMove
    simpa using congrArg Nat.succ (ih _ h)

theorem connected (n : Fin 3 → ℕ) : (starG n).Connected := by
  let R (i j : Option (Arm n)) := ∃ a, (starG n).src a = i ∧ (starG n).tgt a = j
  have armPath (k : Fin 3) (t : ℕ) (ht : t < n k) :
      Relation.EqvGen R (some ⟨k,⟨t,ht⟩⟩) none := by
    induction t with
    | zero => exact .rel _ _ ⟨⟨k,⟨0,ht⟩⟩,rfl,rfl⟩
    | succ t ih =>
      refine .trans _ _ _ (.rel _ _ ⟨⟨k,⟨t+1,ht⟩⟩,rfl,?_⟩) (ih (by omega))
      simp [starG]
  have all (i) : Relation.EqvGen R i none := by
    rcases i with _|⟨k,t,h⟩
    · exact .refl _
    · exact armPath k t h
  exact ⟨⟨none⟩,fun i j => .trans _ _ _ (all i) (.symm _ _ (all j))⟩

theorem exceptional (n : Fin 3 → ℕ) (hl : Dynkin.OnList (starG n))
    (l : List (Option (Arm n) × ℤ)) (h : valid (starG n) l (fun _ => -1) = true) :
    positive (starG n) = l.length := by
  simpa only [Int.cast_neg,Int.cast_one,start] using run (connected n) hl l _ h

theorem selfIso {X Y : Type} (G : Quiv X Y) : GIso G G :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => Or.inl ⟨rfl,rfl⟩⟩

end Arche.Lessons.Astra.LevelsAboveTreatises.Lengths

