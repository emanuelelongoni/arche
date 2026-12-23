import Mathlib

noncomputable section
open Real Set
open scoped ContDiff
namespace Arche.Lessons.Forms.FalseExact

abbrev Plane := ℝ × ℝ
def U : Set Plane := {0}ᶜ
def P (z : Plane) := -z.2 / (2 * π * (z.1^2 + z.2^2))
def Q (z : Plane) := z.1 / (2 * π * (z.1^2 + z.2^2))
def α (z v : Plane) := P z * v.1 + Q z * v.2

lemma radius {z : Plane} (hz : z ∈ U) : 0 < z.1^2 + z.2^2 := by
  by_contra! h
  apply hz
  show z = 0
  ext <;> simp <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

lemma smooth : ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ Q U := by
  have hn : ∀ z ∈ U, 2 * π * (z.1^2 + z.2^2) ≠ 0 :=
    fun z hz => mul_ne_zero (by positivity) (radius hz).ne'
  unfold P Q
  constructor <;> apply ContDiffOn.div <;> first | exact hn | fun_prop

lemma closed (z : Plane) (hz : z ∈ U) :
    deriv (fun x => Q (x,z.2)) z.1 = deriv (fun y => P (z.1,y)) z.2 := by
  have hn := mul_ne_zero (show 2 * π ≠ 0 by positivity) (radius hz).ne'
  have dx := (hasDerivAt_id' z.1).div
    ((((hasDerivAt_id' z.1).pow 2).add_const (z.2^2)).const_mul (2*π)) hn
  have dy := (hasDerivAt_id' z.2).neg.div
    ((((hasDerivAt_id' z.2).pow 2).const_add (z.1^2)).const_mul (2*π)) hn
  refine dx.deriv.trans (Eq.trans ?_ dy.deriv.symm)
  simp only [Pi.pow_apply, Pi.neg_apply]
  ring

def γ (t : ℝ) : Plane := (cos (2*π*t), sin (2*π*t))
def velocity (t : ℝ) : Plane := (-sin (2*π*t)*(2*π), cos (2*π*t)*(2*π))

lemma tangent (t : ℝ) : HasDerivAt γ (velocity t) t := by
  have h := (hasDerivAt_id' t).const_mul (2*π)
  unfold γ velocity
  simpa only [mul_one] using h.cos.prodMk h.sin

lemma avoids (t : ℝ) : γ t ∈ U := by
  change γ t ≠ 0
  intro h
  have e : (γ t).1^2 + (γ t).2^2 = 1 := cos_sq_add_sin_sq _
  simp [h] at e

lemma unitValue (t : ℝ) : α (γ t) (velocity t) = 1 := by
  simp only [α, P, Q, γ, velocity, cos_sq_add_sin_sq, mul_one]
  field_simp
  nlinarith [cos_sq_add_sin_sq (2*π*t)]

lemma period : (∫ t in (0:ℝ)..1, α (γ t) (velocity t)) = 1 := by
  simp [unitValue]

/-- ana.forms.false-exact.witness — smooth closed angular form with no primitive. -/
theorem witness : IsOpen U ∧ ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ Q U ∧
    (∀ z ∈ U, deriv (fun x => Q (x,z.2)) z.1 = deriv (fun y => P (z.1,y)) z.2) ∧
    (∫ t in (0:ℝ)..1, α (γ t) (velocity t)) = 1 ∧
    ¬ ∃ f : Plane → ℝ, ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, ∀ v, fderiv ℝ f z v = α z v := by
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  refine ⟨ho, smooth.1, smooth.2, closed, period, ?_⟩
  rintro ⟨f,hf,hdf⟩
  have pull (t : ℝ) : HasDerivAt (f ∘ γ) (α (γ t) (velocity t)) t := by
    have d := (hf.contDiffAt (ho.mem_nhds (avoids t))).differentiableAt (by simp)
    rw [← hdf _ (avoids t)]
    exact d.hasFDerivAt.comp_hasDerivAt t (tangent t)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => pull t) (a := 0) (b := 1) (by simp [unitValue])
  have ends : γ 1 = γ 0 := by simp [γ]
  rw [period, Function.comp_apply, Function.comp_apply, ends, sub_self] at ft
  exact one_ne_zero ft

end Arche.Lessons.Forms.FalseExact
