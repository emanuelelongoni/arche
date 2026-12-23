import Mathlib
import Arche.Lessons.Partitions.Basic

import Arche.Lessons.Partitions.Coins
namespace Arche.Lessons.Partitions.Nuggets
noncomputable section

open Coins

def buy (n : ℤ) := ∃ z : ℤ, 0 ≤ z ∧ buys 6 9 (n-20*z)

lemma little (n : ℤ) : buys 6 9 n ↔ 0 ≤ n ∧ n % 3 = 0 ∧ n ≠ 3 := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    omega
  · rintro ⟨hn,r,h⟩
    by_cases zero : n=0
    · exact ⟨0,0,by decide,by decide,by omega⟩
    have cop : IsCoprime (2 : ℤ) 3 := ⟨-1,1,by norm_num⟩
    obtain ⟨x,y,hx,hy,e⟩ := above (by decide : (0:ℤ)<2) (by decide) cop
      (show 2*3-2-3 < n/3 by omega)
    exact ⟨x,y,hx,hy,by omega⟩

lemma reduce (n : ℤ) : buy n ↔ ∃ z : ℤ, 0 ≤ z ∧ z < 3 ∧ buys 6 9 (n-20*z) := by
  constructor
  · rintro ⟨z,hz,x,y,hx,hy,e⟩
    exact ⟨z%3,by omega,by omega,x+10*(z/3),y,by omega,hy,by omega⟩
  · rintro ⟨z,hz,_,e⟩
    exact ⟨z,hz,e⟩

/-- x.comb.partitions.nuggets.solution -/
theorem nuggets : IsGreatest {n : ℤ | ¬ buy n} 43 := by
  constructor
  · change ¬ buy 43
    rw [reduce]
    rintro ⟨z,hz,l,g⟩
    rw [little] at g
    omega
  · intro n hn
    by_contra! gt
    apply hn
    rw [reduce]
    by_cases h : n%3=0
    · exact ⟨0,by decide,by decide,(little _).mpr (by omega)⟩
    by_cases r : n%3=2
    · exact ⟨1,by decide,by decide,(little _).mpr (by omega)⟩
    exact ⟨2,by decide,by decide,(little _).mpr (by omega)⟩
