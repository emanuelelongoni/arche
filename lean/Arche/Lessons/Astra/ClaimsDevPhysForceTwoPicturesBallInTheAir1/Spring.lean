import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Spring

open Real
noncomputable section

/-- Position and velocity have the specified derivatives at every real time. -/
def Solution (ω : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (deriv x t) t ∧ HasDerivAt (deriv x) (-(ω^2) * x t) t

def motion (ω a v t : ℝ) := a * cos (ω*t) + v / ω * sin (ω*t)

lemma initial {ω : ℝ} (hω : 0 < ω) (a v : ℝ) :
    Solution ω (motion ω a v) ∧ motion ω a v 0 = a ∧ deriv (motion ω a v) 0 = v := by
  let speed (t : ℝ) := -a * ω * sin (ω*t) + v * cos (ω*t)
  have first (t : ℝ) : HasDerivAt (motion ω a v) (speed t) t := by
    have d := (hasDerivAt_id' t).const_mul ω
    convert (d.cos.const_mul a).add (d.sin.const_mul (v / ω)) using 1
    · rfl
    simp [speed]
    field_simp
    ring
  have eq : deriv (motion ω a v) = speed := funext fun t => (first t).deriv
  refine ⟨?_, by simp [motion], by simp [eq, speed]⟩
  intro t
  rw [eq]
  refine ⟨first t, ?_⟩
  have d := (hasDerivAt_id' t).const_mul ω
  convert (d.sin.const_mul (-a * ω)).add (d.cos.const_mul v) using 1 <;>
    simp [motion] <;> field_simp <;> ring
/-- Energy of the difference stays zero when the two initial states agree. -/
lemma unique {ω : ℝ} (hω : 0 < ω) {x y : ℝ → ℝ} (hx : Solution ω x)
    (hy : Solution ω y) (a : x 0 = y 0) (v : deriv x 0 = deriv y 0) : x = y := by
  let E (t : ℝ) := (ω * (x t - y t))^2 + (deriv x t - deriv y t)^2
  have d (t : ℝ) : HasDerivAt E 0 t := by
    have p := ((hx t).1.sub (hy t).1).const_mul ω
    have q := (hx t).2.sub (hy t).2
    convert (p.pow 2).add (q.pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  funext t
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  have z : (ω * (x t - y t))^2 = 0 := by
    simp only [E, a, v, sub_self, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, add_zero] at c
    nlinarith [sq_nonneg (deriv x t - deriv y t)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp z)).resolve_left hω.ne')

lemma formula {ω a : ℝ} {x : ℝ → ℝ} (hω : 0 < ω) (hx : Solution ω x) (h : x 0 = a) :
    x = motion ω a (deriv x 0) := by
  obtain ⟨hm,h0,hv⟩ := initial hω a (deriv x 0)
  exact unique hω hx hm (h.trans h0.symm) hv.symm


theorem certificate (ω T : ℝ) (hω : 0 < ω) (hT : 0 < T) :
    (T < π/ω → sin (ω*T) ≠ 0) ∧
    (sin (ω*T) ≠ 0 → ∀ a b : ℝ, ∃! x : ℝ → ℝ, Solution ω x ∧ x 0 = a ∧ x T = b) ∧
    (sin (ω*T) = 0 → ∀ a b : ℝ,
      (b ≠ a * cos (ω*T) → ¬ ∃ x : ℝ → ℝ, Solution ω x ∧ x 0 = a ∧ x T = b) ∧
      (b = a * cos (ω*T) → ∀ v, ∃! x : ℝ → ℝ,
        Solution ω x ∧ x 0 = a ∧ x T = b ∧ deriv x 0 = v)) := by
  refine ⟨fun h => (sin_pos_of_pos_of_lt_pi (mul_pos hω hT) ?_).ne', ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hω).mp h
  · intro hs a b
    let v := (b - a * cos (ω*T)) * ω / sin (ω*T)
    obtain ⟨hm,h0,hv⟩ := initial hω a v
    have endpt : motion ω a v T = b := by
      unfold motion v
      field_simp
      ring
    refine ⟨motion ω a v, ⟨hm,h0,endpt⟩, ?_⟩
    rintro x ⟨hx,ha,hb⟩
    have e := (congrFun (formula hω hx ha) T).symm.trans (hb.trans endpt.symm)
    exact unique hω hx hm (ha.trans h0.symm)
      (((div_left_inj₀ hω.ne').mp (mul_right_cancel₀ hs (add_left_cancel e))).trans hv.symm)
  · intro hs a b
    constructor
    · rintro ne ⟨x,hx,ha,hb⟩
      apply ne
      rw [← hb,formula hω hx ha]
      simp [motion, hs]
    · rintro rfl v
      obtain ⟨hm,h0,hv⟩ := initial hω a v
      refine ⟨motion ω a v, ⟨hm,h0,by simp [motion, hs],hv⟩, ?_⟩
      rintro x ⟨hx,ha,_,hd⟩
      exact unique hω hx hm (ha.trans h0.symm) (hd.trans hv.symm)

end
end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Spring
