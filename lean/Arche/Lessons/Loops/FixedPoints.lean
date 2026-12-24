import Mathlib
import Arche.Lessons.Loops.Degree
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.FixedPoints
open Degree Lifting
variable (f : C(Circle,Circle))

lemma trapped (a : C(I,ℝ)) (h : ∀ s (k : ℤ), a s ≠ k) :
    ∃ k : ℤ, ∀ s, (k:ℝ) < a s ∧ a s < (k:ℝ)+1 := by
  let k := ⌊a 0⌋
  have l : (k:ℝ) < a 0 := (Int.floor_le _).lt_of_ne (h 0 k).symm
  have u : a 0 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have pc := isPreconnected_range a.continuous
  refine ⟨k,fun s => ⟨?_,?_⟩⟩
  · by_contra! hle
    obtain ⟨t,ht⟩ := pc.Icc_subset (Set.mem_range_self s) (Set.mem_range_self 0)
      (show (k:ℝ) ∈ Set.Icc (a s) (a 0) from ⟨hle,l.le⟩)
    exact h t k ht
  · by_contra! hle
    obtain ⟨t,ht⟩ := pc.Icc_subset (Set.mem_range_self 0) (Set.mem_range_self s)
      (show (k:ℝ)+1 ∈ Set.Icc (a 0) (a s) from ⟨u.le,hle⟩)
    exact h t (k+1) (by push_cast; exact ht)

lemma free (hf : ∀ z, f z ≠ z) : degree f = 1 := by
  let g : C(Circle,Circle) := ⟨fun z => f z / z,by fun_prop⟩
  have avoid (z) : g z ≠ 1 := fun h => hf z (div_eq_one.mp h)
  have noInt (s) (k : ℤ) (h : angle g s = k) : False :=
    avoid _ ((angle_spec g s).symm.trans (integral.mpr ⟨k,h⟩))
  obtain ⟨k,hk⟩ := trapped (angle g) noInt
  have bound : |(degree g : ℝ)| < 1 := by
    rw [← delta,abs_lt]
    constructor <;> linarith [(hk 0).1,(hk 0).2,(hk 1).1,(hk 1).2]
  have bd : |degree g| < 1 := by exact_mod_cast bound
  have zero : degree g = 0 := by rw [abs_lt] at bd; omega
  have lift := compute f (a := fun s => s.val + angle g s) (by fun_prop)
    (fun s => by rw [eadd,angle_spec]; change lap s * (f (lap s) / lap s) = _; rw [mul_div_cancel])
  have d := delta g
  rw [zero,Int.cast_zero] at d
  change 1 + angle g 1 - (0 + angle g 0) = (degree f:ℝ) at lift
  have : (degree f:ℝ) = 1 := by linarith
  exact_mod_cast this

def rot (c : Circle) : C(Circle,Circle) := ⟨fun z => c*z,by fun_prop⟩

/-- x.top.loops.fixed-points.solution -/
theorem solution :
    ((∀ z, f z ≠ z) → degree f = 1) ∧
    (∀ c : Circle, c ≠ 1 → (∀ z, rot c z ≠ z) ∧ degree (rot c) = 1) ∧
    degree (ContinuousMap.id Circle) = 1 ∧ (∀ z, ContinuousMap.id Circle z = z) := by
  refine ⟨free f,?_,?_,fun _ => rfl⟩
  · intro c hc
    have H (z) : rot c z ≠ z := fun eq => hc (mul_right_cancel (eq.trans (one_mul z).symm))
    exact ⟨H,free _ H⟩
  have D := compute (ContinuousMap.id Circle) (a := fun s => s.val)
    continuous_subtypeVal (fun _ => rfl)
  simpa using D.symm


