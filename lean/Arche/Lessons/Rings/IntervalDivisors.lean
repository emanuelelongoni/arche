import Mathlib
import Arche.Lessons.Rings.RadicalUnits

namespace Arche.IntervalDivisors
open Arche.RadicalUnits
abbrev I := Set.Icc (0 : ℝ) 3

def a : C(I, ℝ) := ⟨fun t => max (1-t.val) 0 + max (t.val-2) 0, by fun_prop⟩
def b : C(I, ℝ) := ⟨fun t => max (1-t.val) 0 - max (t.val-2) 0, by fun_prop⟩
def c : C(I, ℝ) := ⟨fun t => max (-1) (min 1 (3-2*t.val)), by fun_prop⟩

theorem pieces (t : I) :
    (t.val ≤ 1 → a t = 1-t.val ∧ b t = 1-t.val ∧ c t = 1) ∧
    (1 ≤ t.val → t.val ≤ 2 → a t = 0 ∧ b t = 0 ∧ c t = 3-2*t.val) ∧
    (2 ≤ t.val → a t = t.val-2 ∧ b t = 2-t.val ∧ c t = -1) := by
  simp only [a,b,c,ContinuousMap.coe_mk]
  refine ⟨fun h => ?_, fun h k => ?_, fun k => ?_⟩
  · rw [max_eq_left (show 0 ≤ 1-t.val by linarith), max_eq_right (show t.val-2 ≤ 0 by linarith),
        min_eq_left (show 1 ≤ 3-2*t.val by linarith), max_eq_right (show (-1:ℝ) ≤ 1 by norm_num)]
    simp
  · rw [max_eq_right (show 1-t.val ≤ 0 by linarith), max_eq_right (show t.val-2 ≤ 0 by linarith),
        min_eq_right (show 3-2*t.val ≤ 1 by linarith), max_eq_right (show -1 ≤ 3-2*t.val by linarith)]
    simp
  · rw [max_eq_right (show 1-t.val ≤ 0 by linarith), max_eq_left (show 0 ≤ t.val-2 by linarith),
        min_eq_right (show 3-2*t.val ≤ 1 by linarith), max_eq_left (show 3-2*t.val ≤ -1 by linarith)]
    exact ⟨by ring, by ring, rfl⟩

theorem swap (t : I) : c t * a t = b t ∧ c t * b t = a t := by
  simp only [a,b,c,ContinuousMap.coe_mk]
  by_cases h : t.val ≤ 1
  · rw [max_eq_right (show t.val - 2 ≤ 0 by linarith),
        min_eq_left (show 1 ≤ 3 - 2*t.val by linarith),
        max_eq_right (show (-1:ℝ) ≤ 1 by norm_num)]
    simp
  by_cases k : t.val ≤ 2
  · rw [max_eq_right (show 1 - t.val ≤ 0 by linarith),
        max_eq_right (show t.val - 2 ≤ 0 by linarith)]
    simp
  rw [max_eq_right (show 1 - t.val ≤ 0 by linarith),
      min_eq_right (show 3 - 2*t.val ≤ 1 by linarith),
      max_eq_left (show 3 - 2*t.val ≤ -1 by linarith)]
  simp

theorem examplePair :
    c*a = b ∧ c*b = a ∧ c ⟨3/2, by constructor <;> norm_num⟩ = 0 ∧
    a ∣ b ∧ b ∣ a ∧ ¬ related a b := by
  have ha : c*a = b := ContinuousMap.ext fun t => (swap t).1
  have hb : c*b = a := ContinuousMap.ext fun t => (swap t).2
  refine ⟨ha,hb,by norm_num [c],⟨c,ha.symm.trans (mul_comm _ _)⟩,
    ⟨c,hb.symm.trans (mul_comm _ _)⟩,?_⟩
  rintro ⟨u,hu,e⟩
  let l : I := ⟨1/2, by constructor <;> norm_num⟩
  let r : I := ⟨5/2, by constructor <;> norm_num⟩
  have hl := DFunLike.congr_fun e l
  have hr := DFunLike.congr_fun e r
  norm_num [a,b,l,r] at hl hr
  have ul : u l = 1 := by unfold l; linarith
  have ur : u r = -1 := by unfold r; linarith
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ r) (Set.mem_univ l) u.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (u r) (u l) by rw [ul,ur]; constructor <;> norm_num)
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have hz := DFunLike.congr_fun hv t
  simp [ht] at hz

end Arche.IntervalDivisors
