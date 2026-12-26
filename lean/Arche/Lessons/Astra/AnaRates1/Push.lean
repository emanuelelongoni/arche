import Arche.Lessons.Astra.AnaRates1.Swing

namespace Arche.Lessons.Astra.AnaRates1.Push

open Swing Real
noncomputable section

def drive (ω t : ℝ) := cos (ω*t)
def regular (w ω t : ℝ) := (cos (ω*t) - cos (w*t)) / (w^2 - ω^2)
def resonant (w t : ℝ) := t * sin (w*t) / (2*w)

variable {w ω : ℝ}

lemma unique (hw : 0 < w) {p v : ℝ} {f x y : ℝ → ℝ}
    (hx : Solves w p v f x) (hy : Solves w p v f y) : y = x := by
  have du (t) : HasDerivAt (y - x) (deriv y t - deriv x t) t :=
    (hy.2.2 t).1.sub (hx.2.2 t).1
  have he : deriv (y - x) = deriv y - deriv x := funext fun t => (du t).deriv
  have hh : Solves w 0 0 0 (y-x) := by
    unfold Solves
    rw [he]
    refine ⟨by simp [hy.1,hx.1], by simp [hy.2.1,hx.2.1], fun t => ⟨du t, ?_⟩⟩
    refine ((hy.2.2 t).2.sub (hx.2.2 t).2).congr_deriv ?_
    simp only [Pi.zero_apply, Pi.sub_apply]
    ring
  have hz := ((Swing.certificate hw 0 0).1 _).mp hh
  exact sub_eq_zero.mp (hz.trans (by ext; simp [motion]))

lemma regular_solution (hw : 0 < w) (ho : 0 < ω) (hn : ω ≠ w) :
    Solves w 0 0 (drive ω) (regular w ω) := by
  have h : w^2 - ω^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hn.symm)
  let y (t : ℝ) := (-sin (ω*t)*ω - -sin (w*t)*w)/(w^2 - ω^2)
  have d (r t : ℝ) : HasDerivAt (fun z => r*z) r t := by
    simpa using (hasDerivAt_id' t).const_mul r
  have dh (t : ℝ) : HasDerivAt (regular w ω) (y t) t :=
    (((d ω t).cos.sub (d w t).cos).div_const _)
  have e : deriv (regular w ω) = y := funext fun t => (dh t).deriv
  unfold Solves
  rw [e]
  refine ⟨by simp [regular], by simp [y], fun t => ⟨dh t,?_⟩⟩
  have a (r : ℝ) := ((d r t).sin.neg.mul_const r)
  refine (((a ω).sub (a w)).div_const (w^2-ω^2)).congr_deriv ?_
  unfold drive regular
  field_simp
  ring

lemma resonant_solution (hw : 0 < w) :
    Solves w 0 0 (drive w) (resonant w) := by
  let y (t : ℝ) := (sin (w*t) + w*t*cos (w*t))/(2*w)
  have d (t : ℝ) : HasDerivAt (fun z => w*z) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  have dh (t : ℝ) : HasDerivAt (resonant w) (y t) t := by
    refine (((hasDerivAt_id' t).mul (d t).sin).div_const (2*w)).congr_deriv ?_
    unfold y
    ring
  have e : deriv (resonant w) = y := funext fun t => (dh t).deriv
  unfold Solves
  rw [e]
  refine ⟨by simp [resonant], by simp [y], fun t => ⟨dh t,?_⟩⟩
  refine (((d t).sin.add ((d t).mul (d t).cos)).div_const (2*w)).congr_deriv ?_
  unfold drive resonant
  field_simp
  ring

lemma peak (hw : 0 < w) (k : ℕ) :
    let t := (4*(k:ℝ)+1)*π/(2*w)
    resonant w t = t/(2*w) := by
  intro t
  have h : w*t = π/2 + k*(2*π) := by unfold t; field_simp; ring
  rw [resonant,h,sin_add_nat_mul_two_pi,sin_pi_div_two,mul_one]

lemma unbounded (hw : 0 < w) (B : ℝ) : ∃ t > 0, B < resonant w t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B*w^2 / π)
  refine ⟨(4*(k:ℝ)+1)*π/(2*w), by positivity, ?_⟩
  rw [peak hw k, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ pi_pos] at hk
  linarith [pi_pos]

theorem certificate (hw : 0 < w) (ho : 0 < ω) :
    (ω ≠ w →
      (∀ x, Solves w 0 0 (drive ω) x ↔ x = regular w ω) ∧
      ∀ t, |regular w ω t| ≤ 2 / |w^2 - ω^2|) ∧
    (ω = w →
      (∀ x, Solves w 0 0 (drive ω) x ↔ x = resonant w) ∧
      (∀ k : ℕ, let t := (4*(k:ℝ)+1)*π/(2*w)
                resonant w t = t/(2*w)) ∧
      ∀ B : ℝ, ∃ t > 0, B < resonant w t) := by
  constructor
  · intro hn
    have h := regular_solution hw ho hn
    refine ⟨fun x => ⟨unique hw h,fun he => he.symm ▸ h⟩,fun t => ?_⟩
    rw [regular, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith [neg_one_le_cos (ω*t),cos_le_one (ω*t),neg_one_le_cos (w*t),cos_le_one (w*t)]
  · intro heq
    subst ω
    have h := resonant_solution hw
    exact ⟨fun x => ⟨unique hw h,fun he => he.symm ▸ h⟩,peak hw,unbounded hw⟩

end
end Arche.Lessons.Astra.AnaRates1.Push
