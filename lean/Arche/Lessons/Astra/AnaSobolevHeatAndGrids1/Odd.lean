import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Mirror
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSide

/-! Step 1. The odd extension is harmonic in the sense of distributions. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Odd

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Mirror TestSide
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {F u φ : Scalar} {g : Vector} {p n a : Plane} {r : ℝ}

def odd (U : Set Plane) (p n : Plane) (u : Scalar) : Scalar :=
  U.indicator u - U.indicator u ∘ mirror p n

lemma odd_mem (o : IsOpen U) (hu : HasGrad0 U 2 u g) (p n : Plane) :
    MemLp (odd U p n u) 2 volume := by
  have m := (memLp_indicator_iff_restrict o.measurableSet.nullMeasurableSet).mpr hu.fun_mem
  exact m.sub (m.comp_measurePreserving (mirror_pres p n))

lemma odd_mirror (hn : ‖n‖ = 1) (p x : Plane) (u : Scalar) :
    odd U p n u (mirror p n x) = -odd U p n u x := by
  simp [odd, mirror_twice hn, neg_sub]

lemma odd_inside (hn : ‖n‖ = 1) (pos : ∀ x ∈ U, 0 < height p n x) (u : Scalar) :
    EqOn (odd U p n u) u U := by
  intro x hx
  have h : mirror p n x ∉ U := by
    intro hy
    have := pos _ hy
    rw [mirror_height hn] at this
    linarith [pos _ hx]
  simp [odd, hx, h]

lemma substitute (o : IsOpen U) (hu : HasGrad0 U 2 u g)
    (hn : ‖n‖ = 1) (ha : height p n a = 0) (t : IsTest (ball a r) φ) :
    (∫ x in ball a r, odd U p n u x * lap φ x) =
      ∫ x in U, u x * lap (φ - φ ∘ mirror p n) x := by
  let v := U.indicator u
  let s := mirror p n
  have m : MemLp v 2 volume :=
    (memLp_indicator_iff_restrict o.measurableSet.nullMeasurableSet).mpr hu.fun_mem
  have mp : MeasurePreserving s volume volume := mirror_pres p n
  have a1 : MemLp (lap φ) 2 volume := (lap_test t).memLp _
  have i : Integrable (fun x => v x * lap φ x) := m.integrable_mul a1
  have j : Integrable (fun x => v (s x) * lap φ x) :=
    (m.comp_measurePreserving mp).integrable_mul a1
  have k : Integrable (fun x => v x * lap φ (s x)) :=
    m.integrable_mul (a1.comp_measurePreserving mp)
  have sw : (∫ x, v (s x) * lap φ x) = ∫ x, v x * lap φ (s x) := by
    have h := mp.integral_comp (mirror_embed hn p) (fun x => v x * lap φ (s x))
    simpa only [s, mirror_twice hn] using h
  have a2 : lap (φ ∘ s) = lap φ ∘ s := lap_frame t.smooth _ _
  have a3 := (mirror_test hn ha t).smooth
  rw [(lap_test t).setIntegral, ← integral_indicator o.measurableSet]
  have z : U.indicator (fun x => u x * lap (φ - φ ∘ s) x) =
      fun x => v x * (lap φ x - lap φ (s x)) := by
    ext x
    rw [lap_sub t.smooth a3, a2]
    by_cases h : x ∈ U <;> simp [v, h]
  change (∫ x, (v x - v (s x)) * lap φ x) =
    ∫ x, U.indicator (fun y => u y * lap (φ - φ ∘ s) y) x
  rw [z]
  simp only [sub_mul, mul_sub]
  rw [integral_sub i j, integral_sub i k, sw]

theorem odd_weak (o : IsOpen U) (b : Bornology.IsBounded U)
    (hu : HasGrad0 U 2 u g) (e : WeakEq U F g)
    (hn : ‖n‖ = 1) (ha : height p n a = 0) (pos : ∀ x ∈ U, 0 < height p n x)
    (edge : ∀ x ∈ ball a r, x ∈ frontier U → height p n x = 0)
    (load : ∀ x ∈ ball a r, F x = 0) (t : IsTest (ball a r) φ) :
    (∫ x in ball a r, odd U p n u x * lap φ x) = 0 := by
  rw [substitute o hu hn ha t]
  have T := SobolevSpaces.Shared.IsTest.sub t (mirror_test hn ha t)
  exact test_vanish o b hu e hn pos (T.mono (subset_univ _))
    (fun x hx => by simp [mirror_fixed hn hx])
    (fun x hx h => edge x (T.supp h) hx) (fun x hx => load x (T.supp hx))

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Odd
