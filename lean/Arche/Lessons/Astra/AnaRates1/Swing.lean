import Mathlib

namespace Arche.Lessons.Astra.AnaRates1.Swing

open Real Set
noncomputable section

/-- Twice differentiable, with the given initial data and forcing. -/
def Solves (ω p v : ℝ) (f x : ℝ → ℝ) : Prop :=
  x 0 = p ∧ deriv x 0 = v ∧
  ∀ t, HasDerivAt x (deriv x t) t ∧ HasDerivAt (deriv x) (f t - ω^2 * x t) t

def motion (ω p v t : ℝ) := p * cos (ω*t) + v/ω * sin (ω*t)
def radius (ω p v : ℝ) := √(p^2 + v^2/ω^2)

variable {ω p v : ℝ}

lemma solution (hw : 0 < ω) (p v : ℝ) : Solves ω p v 0 (motion ω p v) := by
  let y (t : ℝ) := -p*ω*sin (ω*t) + v*cos (ω*t)
  have d (t : ℝ) := (hasDerivAt_id' t).const_mul ω
  have dh (t : ℝ) : HasDerivAt (motion ω p v) (y t) t := by
    refine (((d t).cos.const_mul p).add ((d t).sin.const_mul (v/ω))).congr_deriv ?_
    unfold y
    field_simp
  have e : deriv (motion ω p v) = y := funext fun t => (dh t).deriv
  unfold Solves
  rw [e]
  refine ⟨by simp [motion], by simp [y], fun t => ⟨dh t, ?_⟩⟩
  refine (((d t).sin.const_mul (-p*ω)).add ((d t).cos.const_mul v)).congr_deriv ?_
  simp only [motion, Pi.zero_apply]
  field_simp
  ring

lemma unique (hw : 0 < ω) {x y : ℝ → ℝ} (hx : Solves ω p v 0 x) (hy : Solves ω p v 0 y) :
    y = x := by
  let u := y - x
  let w := deriv y - deriv x
  let E := fun t => w t ^ 2 + ω^2 * u t ^ 2
  have de (t : ℝ) : HasDerivAt E 0 t := by
    have du : HasDerivAt u (w t) t := (hy.2.2 t).1.sub (hx.2.2 t).1
    have dw : HasDerivAt w (-ω^2 * u t) t := by
      refine ((hy.2.2 t).2.sub (hx.2.2 t).2).congr_deriv ?_
      simp only [u,Pi.sub_apply,Pi.zero_apply]
      ring
    refine ((dw.pow 2).add ((du.pow 2).const_mul (ω^2))).congr_deriv ?_
    norm_num
    ring
  have h0 : E 0 = 0 := by simp [E,u,w,hx.1,hy.1,hx.2.1,hy.2.1]
  ext t
  have h : E t = 0 := (is_const_of_deriv_eq_zero
    (fun z => (de z).differentiableAt) (fun z => (de z).deriv) t 0).trans h0
  by_contra hn
  have hp : 0 < u t ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (w t))
    (mul_pos (sq_pos_of_pos hw) hp))) h

lemma phase (ω p v : ℝ) :
    ∃ φ, p = radius ω p v * cos φ ∧ v/ω = radius ω p v * sin φ ∧
      ∀ t, motion ω p v t = radius ω p v * cos (ω*t - φ) := by
  let z : ℂ := ⟨p,v/ω⟩
  have hr : radius ω p v = ‖z‖ := by
    simp [radius,z,Complex.norm_def,Complex.normSq_apply,← sq, div_pow]
  have hc : radius ω p v * cos z.arg = p := hr.symm ▸ Complex.norm_mul_cos_arg z
  have hs : radius ω p v * sin z.arg = v/ω := hr.symm ▸ Complex.norm_mul_sin_arg z
  refine ⟨z.arg,hc.symm,hs.symm,fun t => ?_⟩
  rw [motion,cos_sub,mul_add,mul_left_comm _ (cos _),mul_left_comm _ (sin _), hc,hs]
  ring

lemma spacing (hw : 0 < ω) {f : ℝ → ℝ} {R φ : ℝ} (hr : R ≠ 0)
    (hf : ∀ t, f t = R * cos (ω*t - φ)) :
    IsLeast {P | 0 < P ∧ Function.Periodic f P} (2*π/ω) ∧
    (∀ t, f t = 0 ↔ ∃ k : ℤ, ω*t - φ = (2*k + 1)*π/2) ∧
    (∀ t, f t = 0 → IsLeast {u | t < u ∧ f u = 0} (t + π/ω)) := by
  have zeros (t) : f t = 0 ↔ ∃ k : ℤ, ω*t - φ = (2*k + 1)*π/2 := by
    rw [hf, mul_eq_zero, or_iff_right hr,cos_eq_zero_iff]
  refine ⟨⟨⟨by positivity,?_⟩,?_⟩, zeros, ?_⟩
  · intro t
    rw [hf,hf,show ω*(t + 2*π/ω) - φ = (ω*t - φ) + 2*π by field_simp; ring,
      cos_periodic]
  · rintro P ⟨hp,hfP⟩
    have h := hfP (φ/ω)
    rw [hf,hf,show ω*(φ/ω + P)-φ = ω*P by field_simp; ring,
      mul_div_cancel₀ _ hw.ne',sub_self,cos_zero] at h
    have hc := mul_left_cancel₀ hr h
    rw [div_le_iff₀ hw,mul_comm P]
    by_contra! hlt
    have eq := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos,mul_pos hw hp]) hlt).mp hc
    exact (mul_pos hw hp).ne' eq
  · intro t ht
    obtain ⟨k,hk⟩ := (zeros t).mp ht
    refine ⟨⟨lt_add_of_pos_right _ (by positivity), (zeros _).mpr ⟨k+1,?_⟩⟩, ?_⟩
    · rw [mul_add,mul_div_cancel₀ _ hw.ne']
      push_cast
      linarith
    · rintro u ⟨hu,hz⟩
      obtain ⟨l,hl⟩ := (zeros u).mp hz
      have hkl : (k : ℝ) < l := by
        apply lt_of_mul_lt_mul_right _ pi_pos.le
        linarith [mul_lt_mul_of_pos_left hu hw]
      have hkl' : k + 1 ≤ l := Int.add_one_le_of_lt (by exact_mod_cast hkl)
      have hr' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl'
      rw [← le_sub_iff_add_le', div_le_iff₀ hw]
      linarith [mul_le_mul_of_nonneg_right hr' pi_pos.le]

theorem certificate (hw : 0 < ω) (p v : ℝ) :
    (∀ y : ℝ → ℝ, Solves ω p v 0 y ↔ y = motion ω p v) ∧
    ∃ φ, p = radius ω p v * cos φ ∧ v/ω = radius ω p v * sin φ ∧
      (∀ t, motion ω p v t = radius ω p v * cos (ω*t - φ)) ∧
      ((p ≠ 0 ∨ v ≠ 0) →
        IsLeast {P | 0 < P ∧ Function.Periodic (motion ω p v) P} (2*π/ω) ∧
        (∀ t, motion ω p v t = 0 ↔ ∃ k : ℤ, ω*t - φ = (2*k + 1)*π/2) ∧
        ∀ t, motion ω p v t = 0 →
          IsLeast {u | t < u ∧ motion ω p v u = 0} (t + π/ω)) := by
  obtain ⟨φ,hc,hs,h⟩ := phase ω p v
  refine ⟨fun y => ⟨unique hw (solution hw p v), fun he => he.symm ▸ solution hw p v⟩,
    φ,hc,hs,h, fun hn => spacing hw ?_ h⟩
  intro hz
  rw [hz,zero_mul] at hc hs
  exact hn.elim (fun h => h hc) (fun h => div_ne_zero h hw.ne' hs)

end
end Arche.Lessons.Astra.AnaRates1.Swing
