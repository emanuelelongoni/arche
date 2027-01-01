import Mathlib
import Arche.Developments.HundredBoxes.Claim7

namespace Arche.Lessons.Astra.PermutationsBoxesAndNails3.Relabel

open Finset Equiv Function Arche.Developments.HundredBoxes.Claim7
open scoped Classical

variable {n : ℕ}

def Short (m : ℕ) (s : Perm (Fin n)) : Prop :=
  ∀ x, (Finset.univ.filter (fun y => s.SameCycle x y)).card ≤ m

def Wins (π : Perm (Fin n)) (m : ℕ) (s : Perm (Fin n)) : Prop :=
  ∀ p, ∃ i < m, s (opened s π p i) = p

/-- Indices begin at zero. The first return occurs at the length of the
cycle through the player, whether or not the number of boxes is even. -/
theorem first (π s : Perm (Fin n)) (p : Fin n) :
    ∃ i, i + 1 = #(cyc (s * π) p) ∧ s (opened s π p i) = p ∧
      ∀ j < i, s (opened s π p j) ≠ p := by
  have hp := cyc_pos (s * π) p
  rw [card_cyc] at hp ⊢
  refine ⟨minimalPeriod (s * π) p - 1, by omega, ?_, fun j hj h => ?_⟩
  · rw [found, Nat.sub_add_cancel hp]
    exact iterate_minimalPeriod
  · rw [found] at h
    have := IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j) h
    omega

theorem certificate (π : Perm (Fin n)) (m : ℕ) :
    (∀ (s : Perm (Fin n)) (p : Fin n), ∃ i, i+1 = #(cyc (s*π) p) ∧
      s (opened s π p i) = p ∧ ∀ j < i, s (opened s π p j) ≠ p) ∧
    (∀ s, Wins π m s ↔ Short m (s * π)) ∧
    #(univ.filter (Wins π m)) = #(univ.filter (Short (n:=n) m)) := by
  have win (s) : Wins π m s ↔ Short m (s * π) := by
    refine forall_congr' fun p => ?_
    change (∃ i < m, s (opened s π p i) = p) ↔ #(cyc (s * π) p) ≤ m
    obtain ⟨i,hi,ret,earlier⟩ := first π s p
    constructor
    · rintro ⟨j,hj,h⟩
      have : i ≤ j := le_of_not_gt fun hji => earlier j hji h
      omega
    · exact fun h => ⟨i, by omega, ret⟩
  refine ⟨first π, win, card_bij (fun s _ => s * π) ?_ ?_ ?_⟩
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (win s).mp (mem_filter.mp hs).2⟩
  · exact fun _ _ _ _ h => mul_right_cancel h
  · intro t ht
    refine ⟨t * π⁻¹, mem_filter.mpr ⟨mem_univ _, (win _).mpr ?_⟩, by simp⟩
    simpa using (mem_filter.mp ht).2

/-- A cycle longer than n−1 covers all points, including the fixed witness p. -/
theorem share (hn : 2 ≤ n) :
    (#(univ.filter (Short (n:=n) (n-1))) : ℝ) / n.factorial = 1 - 1/(n:ℝ) := by
  let p : Fin n := ⟨0,by omega⟩
  have bad : (univ.filter (fun s : Perm (Fin n) => ¬Short (n-1) s)) =
      (univ.filter (fun s : Perm (Fin n) => #(cyc s p) = n)) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,Short,not_forall,not_le]
    change (∃ x, n-1 < #(cyc s x)) ↔ _
    constructor
    · rintro ⟨x,hx⟩
      have hle : #(cyc s x) ≤ n := by simpa using card_le_univ (cyc s x)
      have hpos := cyc_pos s p
      have h : s.SameCycle p x := same s (by rw [Fintype.card_fin]; omega)
      rw [(cyc_eq_iff s p x).mpr h]
      omega
    · exact fun h => ⟨p, by omega⟩
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Perm (Fin n))))
    (Short (n-1))
  rw [bad, uniform p (by omega) (by simp), card_univ, Fintype.card_perm, Fintype.card_fin] at split
  have hs := congrArg (Nat.cast (R := ℝ)) split
  push_cast at hs
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast (Nat.factorial_pos n)
  have eq : (n:ℝ) * (n-1).factorial = n.factorial := by
    exact_mod_cast Nat.mul_factorial_pred (show n ≠ 0 by omega)
  field_simp
  nlinarith [congrArg (fun x : ℝ => (n:ℝ) * x) hs]

end Arche.Lessons.Astra.PermutationsBoxesAndNails3.Relabel
