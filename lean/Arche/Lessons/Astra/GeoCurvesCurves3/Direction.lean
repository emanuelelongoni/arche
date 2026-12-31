import Arche.Lessons.Astra.GeoCurvesCurves3.Shared

/-! The two normal displacements strictly decrease and increase the original radius. This proves the side statement at every regular parameter, with no regularity assumption at a cusp. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoCurvesCurves3.Direction

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory Bornology Arche.Lessons.SecondProofs.Curves Shared
open scoped Classical
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

lemma inverse_abs (F : Axis) (x) : |F.e.symm x| = F.e.symm |x| := by
  rcases le_total 0 x with h|h
  · have a : 0 ≤ F.e.symm x := F.e.le_symm_apply.mpr (by rwa [F.zero])
    rw [abs_of_nonneg a,abs_of_nonneg h]
  · have a : F.e.symm x ≤ 0 := F.e.symm_apply_le.mpr (by rwa [F.zero])
    rw [abs_of_nonpos a,abs_of_nonpos h]
    apply F.e.injective
    rw [F.neg,F.e.apply_symm_apply,F.e.apply_symm_apply]

lemma back (F : Axis) {x y : ℝ} (h : x^2 < y^2) : F.e.symm x ^ 2 < F.e.symm y ^ 2 := by
  rw [sq_lt_sq,inverse_abs,inverse_abs]
  exact F.e.symm.strictMono (sq_lt_sq.mp h)

lemma shift (F : Axis) (x v : ℝ) (a : v = 0 ∨ 0 < x*v) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (F.e.symm (x-h*v))^2 ≤ (F.e.symm x)^2 ∧
      (F.e.symm x)^2 ≤ (F.e.symm (x+h*v))^2 ∧
      (v ≠ 0 → (F.e.symm (x-h*v))^2 < (F.e.symm x)^2 ∧
        (F.e.symm x)^2 < (F.e.symm (x+h*v))^2) := by
  rcases a with rfl|a
  · simp
  have c : Continuous (fun t : ℝ => 2*x*v-t*v^2) := by fun_prop
  have m : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < 2*x*v-h*v^2 :=
    (c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (lt_mem_nhds (by dsimp; nlinarith))
  filter_upwards [m,self_mem_nhdsWithin] with h b hp
  have hp' : 0 < h := hp
  have l := back F (show (x-h*v)^2 < x^2 by nlinarith only [mul_pos hp' b])
  have r := back F (show x^2 < (x+h*v)^2 by nlinarith only [mul_pos hp' a,sq_nonneg (h*v)])
  exact ⟨l.le,r.le,fun _ => ⟨l,r⟩⟩

def Turns (z v : ℂ) := (v.im = 0 ∨ 0 < z.re * v.im) ∧ (-v.re = 0 ∨ 0 < z.im * (-v.re))

lemma inward (F G : Axis) {z v : ℂ} (e : radius F G z = 1) (p : Turns z v) (n : v ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      z + Complex.I * h * v ∈ inner F G ∧ z - Complex.I * h * v ∈ outer F G := by
  filter_upwards [shift F _ _ p.1,shift G _ _ p.2] with h x y
  let a := z + Complex.I * h * v
  let b := z - Complex.I * h * v
  have ar : a.re = z.re - h*v.im := by simp [a,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  have ai : a.im = z.im - h*(-v.re) := by simp [a,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  have br : b.re = z.re + h*v.im := by simp [b,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  have bi : b.im = z.im + h*(-v.re) := by simp [b,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  change radius F G a < 1 ∧ 1 < radius F G b
  rw [← e,← sq_lt_sq₀ (show 0 ≤ radius F G a from norm_nonneg _)
      (show 0 ≤ radius F G z from norm_nonneg _),
    ← sq_lt_sq₀ (show 0 ≤ radius F G z from norm_nonneg _)
      (show 0 ≤ radius F G b from norm_nonneg _),radius_sq,radius_sq,radius_sq,ar,ai,br,bi]
  by_cases k : v.im = 0
  · have g := y.2.2 (fun r => n (Complex.ext (neg_eq_zero.mp r) k))
    exact ⟨add_lt_add_of_le_of_lt x.1 g.1,add_lt_add_of_le_of_lt x.2.1 g.2⟩
  have g := x.2.2 k
  exact ⟨add_lt_add_of_lt_of_le g.1 y.1,add_lt_add_of_lt_of_le g.2 y.2.1⟩

lemma left (F G : Axis) (k : ∀ t, Turns (path F G t) (deriv (path F G) t)) :
    Left (path F G) (inner F G) (outer F G) := by
  intro t n
  exact inward F G (by rw [radius,path,comp_apply,Homeomorph.symm_apply_apply,norm_circle]) (k t) n

end Arche.Lessons.Astra.GeoCurvesCurves3.Direction
