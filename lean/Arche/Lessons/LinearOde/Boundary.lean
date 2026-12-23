import Mathlib

namespace Arche.Lessons.LinearOde.Boundary
open Set MeasureTheory intervalIntegral
noncomputable section
local notation "J" => Icc (0 : ℝ) 1

def G (x s : ℝ) := min x s * (1 - max x s)
def u (f : ℝ → ℝ) (x : ℝ) := ∫ s in (0:ℝ)..1, G x s * f s

def Sol (f y : ℝ → ℝ) := y 0 = 0 ∧ y 1 = 0 ∧ ∃ v : ℝ → ℝ, ∀ t ∈ J,
  HasDerivWithinAt y (v t) J t ∧ HasDerivWithinAt v (-f t) J t

private lemma same {y z v : ℝ → ℝ}
    (h : ∀ t ∈ J, HasDerivWithinAt y (v t) J t)
    (k : ∀ t ∈ J, HasDerivWithinAt z (v t) J t)
    (e : y 0 = z 0) : EqOn y z J := by
  have U := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
  apply (convex_Icc (0:ℝ) 1).eqOn_of_fderivWithin_eq
    (fun t ht => (h t ht).differentiableWithinAt)
    (fun t ht => (k t ht).differentiableWithinAt) U _ (by simp) e
  intro t ht
  exact ((h t ht).hasFDerivWithinAt.fderivWithin (U t ht)).trans
    ((k t ht).hasFDerivWithinAt.fderivWithin (U t ht)).symm

private lemma unique {f y z : ℝ → ℝ} (h : Sol f y) (k : Sol f z) : EqOn y z J := by
  obtain ⟨a,b,v,hv⟩ := h
  obtain ⟨c,d,w,hw⟩ := k
  let m := v 0 - w 0
  have slope : EqOn (fun t => v t - w t) (fun _ => m) J := by
    refine same (v := fun _ => 0) ?_ ?_ rfl
    · intro t ht
      simpa only [sub_self] using! ((hv t ht).2.sub (hw t ht).2)
    · exact fun t _ => hasDerivWithinAt_const _ _ _
  have line : EqOn (fun t => y t - z t) (fun t => t * m) J := by
    apply same (v := fun _ => m) _ _ (by simp [a,c])
    · intro t ht
      rw [← show v t - w t = m from slope ht]
      exact (hv t ht).1.sub (hw t ht).1
    · intro t ht
      simpa using (hasDerivAt_id' t).mul_const m |>.hasDerivWithinAt (s := J)
  have hm := line (show (1:ℝ) ∈ J by simp)
  simp [b,d] at hm
  intro t ht
  exact sub_eq_zero.mp (by simpa [← hm] using line ht)

/-- ana.ode.boundary.proof. Green's integral solves the Dirichlet problem uniquely. -/
theorem string (f : ℝ → ℝ) (hf : ContinuousOn f J) :
    Sol f (u f) ∧ (∀ y, Sol f y → EqOn y (u f) J) ∧
    ((∀ t ∈ J, 0 ≤ f t) → ∀ t ∈ J, 0 ≤ u f t) := by
  let F := fun t => f (max 0 (min 1 t))
  have C : Continuous F := hf.comp_continuous (by fun_prop)
    (fun t => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩)
  have E : EqOn F f J := fun t ht => by simp [F, min_eq_right ht.2, max_eq_right ht.1]
  let A := fun x => ∫ s in (0:ℝ)..x, s * F s
  let B := fun x => ∫ s in x..(1:ℝ), (1-s) * F s
  have ca : Continuous (fun s => s * F s) := by fun_prop
  have cb : Continuous (fun s => (1-s) * F s) := by fun_prop
  have split : EqOn (u f) (fun x => (1-x)*A x + x*B x) J := by
    intro x hx
    have cg : Continuous (fun s => G x s * F s) := by unfold G; fun_prop
    unfold u
    rw [integral_congr (g := fun s => G x s * F s) (by
      rw [uIcc_of_le zero_le_one]
      exact fun s hs => congrArg (G x s * ·) (E hs).symm),
      ← integral_add_adjacent_intervals (cg.intervalIntegrable 0 x) (cg.intervalIntegrable x 1)]
    dsimp [A,B]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    · apply integral_congr
      rw [uIcc_of_le hx.1]
      intro s hs
      simp only [G, min_eq_right hs.2, max_eq_left hs.2]
      ring
    · apply integral_congr
      rw [uIcc_of_le hx.2]
      intro s hs
      simp only [G, min_eq_left hs.1, max_eq_right hs.1]
      ring
  have sol : Sol f (u f) := by
    refine ⟨?_, ?_, fun x => -A x + B x, ?_⟩
    · rw [split (by simp : (0:ℝ) ∈ J)]
      simp [A]
    · rw [split (by simp : (1:ℝ) ∈ J)]
      simp [B]
    intro x hx
    have da : HasDerivAt A (x * F x) x := integral_hasDerivAt_right
      (ca.intervalIntegrable 0 x) (ca.stronglyMeasurableAtFilter _ _) ca.continuousAt
    have db : HasDerivAt B (-((1-x)*F x)) x := integral_hasDerivAt_left
      (cb.intervalIntegrable x 1) (cb.stronglyMeasurableAtFilter _ _) cb.continuousAt
    constructor
    · apply HasDerivWithinAt.congr _ split (split hx)
      convert ((((hasDerivAt_id' x).const_sub 1).mul da).add
        ((hasDerivAt_id' x).mul db)).hasDerivWithinAt (s := J) using 1
      ring
    · convert (da.neg.add db).hasDerivWithinAt (s := J) using 1
      rw [E hx]
      ring
  refine ⟨sol, fun _ h => unique h sol, ?_⟩
  intro pos x hx
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  exact mul_nonneg (mul_nonneg (le_min hx.1 hs.1)
    (sub_nonneg.mpr (max_le hx.2 hs.2))) (pos s hs)
end
end Arche.Lessons.LinearOde.Boundary
