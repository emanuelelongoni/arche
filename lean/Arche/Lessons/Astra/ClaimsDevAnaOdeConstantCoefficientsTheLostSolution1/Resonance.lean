import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Resonance

open Real
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position and velocity, with no restriction on the initial conditions. -/
def Solves (f y v : ℝ → E) : Prop :=
  ∀ t, HasDerivAt y (v t) t ∧ HasDerivAt v (f t - y t) t

/-- Subtract a particular solution, then undo the rotation of the homogeneous
oscillator. The two resulting coordinates have derivative zero. -/
lemma difference {f y v p q : ℝ → E} (h : Solves f y v) (k : Solves f p q) (t : ℝ) :
    y t = p t + cos t • (y 0 - p 0) + sin t • (v 0 - q 0) := by
  let u := y - p
  let w := v - q
  have du (s : ℝ) : HasDerivAt u (w s) s := (h s).1.sub (k s).1
  have dw (s : ℝ) : HasDerivAt w (-u s) s := by
    convert (h s).2.sub (k s).2 using 1
    simp [u]
  have da (s : ℝ) : HasDerivAt (cos • u - sin • w) 0 s := by
    convert ((hasDerivAt_cos s).smul (du s)).sub ((hasDerivAt_sin s).smul (dw s)) using 1
    module
  have db (s : ℝ) : HasDerivAt (sin • u + cos • w) 0 s := by
    convert ((hasDerivAt_sin s).smul (du s)).add ((hasDerivAt_cos s).smul (dw s)) using 1
    module
  have a := is_const_of_deriv_eq_zero (fun s => (da s).differentiableAt) (fun s => (da s).deriv) t 0
  have b := is_const_of_deriv_eq_zero (fun s => (db s).differentiableAt) (fun s => (db s).deriv) t 0
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply',cos_zero,sin_zero,one_smul,zero_smul,
    sub_zero,zero_add] at a b
  change y t = p t + cos t • u 0 + sin t • w 0
  rw [← a,← b]
  calc
    _ = p t + (sin t ^ 2 + cos t ^ 2) • u t := by simp [sin_sq_add_cos_sq,u]
    _ = _ := by module

def res (t : ℝ) := t/2 * sin t

def speed (t : ℝ) := 1/2 * sin t + t/2 * cos t

lemma resonant (a : E) :
    Solves (fun t => cos t • a) (fun t => res t • a) (fun t => speed t • a) := by
  intro t
  have one : HasDerivAt res (speed t) t := by
    convert ((hasDerivAt_id' t).div_const 2).mul (hasDerivAt_sin t) using 1 <;> rfl
  have two : HasDerivAt speed (cos t - res t) t := by
    convert ((hasDerivAt_sin t).const_mul (1/2 : ℝ)).add
      (((hasDerivAt_id' t).div_const 2).mul (hasDerivAt_cos t)) using 1
    · rfl
    · unfold res; ring
  exact ⟨one.smul_const a, by simpa [sub_smul] using two.smul_const a⟩

lemma off (a : E) (w : ℝ) (hw : 0 < w) (hne : w ≠ 1) :
    Solves (fun t => cos (w*t) • a) (fun t => (cos (w*t) / (1-w^2)) • a)
      (fun t => (-sin (w*t) * w / (1-w^2)) • a) := by
  intro t
  have hn : 1 - w^2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with h|h
    · exact hne h
    · linarith
  have dw := (hasDerivAt_id' t).const_mul w
  have one := (dw.cos.div_const (1-w^2)).smul_const a
  have two := ((dw.sin.neg.mul_const w).div_const (1-w^2)).smul_const a
  constructor
  · simpa only [mul_one] using one
  · rw [← sub_smul]
    convert two using 2
    field_simp
    ring

