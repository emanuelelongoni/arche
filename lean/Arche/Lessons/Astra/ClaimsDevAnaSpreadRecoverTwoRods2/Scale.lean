import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods2.Scale
open Real
noncomputable section

def K (x t : ℝ) := exp (-(x^2)/(4*t)) / √(4*π*t)

def Warmest (x T : ℝ) := 0 < T ∧ ∀ t : ℝ, 0 < t → t ≠ T → K x t < K x T

lemma square (x t : ℝ) (ht : 0 < t) :
    K x t ^ 2 = exp (-(x^2/2)/t) / (4*π*t) := by
  unfold K
  rw [div_pow, sq_sqrt (by positivity), sq, ← exp_add]
  congr 2
  ring

/-- Squaring reduces the comparison to r < exp (r - 1), for r = T/t ≠ 1. -/
lemma peak {x : ℝ} (hx : 0 < x) : Warmest x (x^2/2) := by
  let T := x^2/2
  have hp : 0 < T := by unfold T; positivity
  refine ⟨hp, ?_⟩
  intro t ht h
  change K x t < K x T
  have ne : T/t - 1 ≠ 0 := sub_ne_zero.mpr (fun e => h ((div_eq_one_iff_eq ht.ne').mp e).symm)
  have e : T/t < exp (T/t - 1) := by linarith [add_one_lt_exp ne]
  have k : exp (-T/t) * (T/t) < exp (-1) := by
    calc
      _ < exp (-T/t) * exp (T/t - 1) := mul_lt_mul_of_pos_left e (exp_pos _)
      _ = _ := by rw [← exp_add]; congr 1; ring
  have d : K x t ^ 2 < K x T ^ 2 := by
    rw [square x t ht, square x T hp]
    change exp (-T/t) / (4*π*t) < exp (-T/T) / (4*π*T)
    rw [show -T / T = -1 by rw [neg_div, div_self hp.ne'], div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_div_assoc, div_lt_iff₀ ht] at k
    linarith [mul_lt_mul_of_pos_left k pi_pos]
  by_contra! hh
  exact d.not_ge (pow_le_pow_left₀ (by unfold K; positivity) hh 2)

lemma when_peak {x t : ℝ} (hx : 0 < x) : Warmest x t ↔ t = x^2/2 := by
  constructor
  · intro h
    by_contra ne
    exact (h.2 _ (peak hx).1 (Ne.symm ne)).not_ge ((peak hx).2 _ h.1 ne).le
  · rintro rfl
    exact peak hx

lemma height {x : ℝ} (hx : 0 < x) : K x (x^2/2) = K 1 (1/2) / x := by
  have e : -(x^2)/(4*(x^2/2)) = -(1:ℝ)^2/(4*(1/2)) := by field_simp
  have r : 4*π*(x^2/2) = (4*π*(1/2))*x^2 := by ring
  unfold K
  rw [e, r, sqrt_mul (by positivity), sqrt_sq hx.le]
  field_simp

theorem waiting :
    (∀ x : ℝ, 0 < x → Warmest x (x^2/2) ∧ K x (x^2/2) = K 1 (1/2) / x) ∧
    Warmest 1 (1/2) ∧ Warmest 3 (9/2) ∧
    (∀ x : ℝ, 0 < x → (Warmest x 2 ↔ x = 2)) ∧
    Warmest 4 8 ∧ K 4 8 / K 1 (1/2) = 1/4 ∧
    (∀ x : ℝ, x ≠ 0 → K x 2 < K 0 2) := by
  refine ⟨fun _ hx => ⟨peak hx, height hx⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [when_peak (by norm_num)]; norm_num
  · rw [when_peak (by norm_num)]; norm_num
  · intro x hx
    rw [when_peak hx]
    constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num
  · rw [when_peak (by norm_num)]; norm_num
  · have e := height (x := 4) (by norm_num)
    rw [show (4:ℝ)^2/2 = 8 by norm_num] at e
    rw [e]
    have p : 0 < K 1 (1/2) := by unfold K; positivity
    field_simp
  · intro x hx
    unfold K
    apply div_lt_div_of_pos_right _ (by positivity)
    rw [exp_lt_exp]
    norm_num
    nlinarith [sq_pos_of_ne_zero hx]

def DT (u : ℝ → ℝ → ℝ) (x t : ℝ) := deriv (u x) t
def DXX (u : ℝ → ℝ → ℝ) (x t : ℝ) :=
  deriv (fun y => deriv (fun z => u z t) y) x
def Heat (u : ℝ → ℝ → ℝ) : Prop := ∀ x t : ℝ, 0 < t →
  ∃ (d : ℝ) (dx : ℝ → ℝ), HasDerivAt (u x) d t ∧
    (∀ y, HasDerivAt (fun z => u z t) (dx y) y) ∧ HasDerivAt dx d x

lemma compute (u : ℝ → ℝ → ℝ) (x t dt dxx : ℝ) (dx : ℝ → ℝ)
    (ht : HasDerivAt (u x) dt t)
    (hx : ∀ y, HasDerivAt (fun z => u z t) (dx y) y)
    (hxx : HasDerivAt dx dxx x) : DT u x t = dt ∧ DXX u x t = dxx := by
  unfold DT DXX
  rw [show (fun y => deriv (fun z => u z t) y) = dx from funext fun y => (hx y).deriv]
  exact ⟨ht.deriv, hxx.deriv⟩

def wave (x t : ℝ) := exp (-2*t) * sin (2*x)

lemma wave_values (x t : ℝ) : DT wave x t = -2 * wave x t ∧ DXX wave x t = -4 * wave x t := by
  apply compute _ _ _ _ _ (fun y => exp (-2*t) * (cos (2*y) * 2))
  · unfold wave
    convert (((hasDerivAt_id' t).const_mul (-2)).exp.mul_const (sin (2*x))) using 1
    ring
  · intro y
    unfold wave
    convert (((hasDerivAt_id' y).const_mul 2).sin.const_mul (exp (-2*t))) using 1
    ring
  · unfold wave
    convert ((((hasDerivAt_id' x).const_mul 2).cos.mul_const 2).const_mul (exp (-2*t))) using 1
    ring

theorem solutions :
    Heat (fun x t => x^2 + 2*t) ∧ Heat (fun x t => exp (x+t)) ∧
    ¬ Heat wave ∧ Heat (fun x t => x^3 + 6*x*t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t _
    refine ⟨2, fun y => 2*y, ?_, ?_, ?_⟩
    · simpa using (((hasDerivAt_id' t).const_mul 2).const_add (x^2))
    · intro y
      simpa using (((hasDerivAt_id' y).pow 2).add_const (2*t))
    · simpa using ((hasDerivAt_id' x).const_mul 2)
  · intro x t _
    refine ⟨exp (x+t), fun y => exp (y+t), ?_, ?_, ?_⟩
    · simpa using ((hasDerivAt_id' t).const_add x).exp
    · intro y
      simpa using ((hasDerivAt_id' y).add_const t).exp
    · simpa using ((hasDerivAt_id' x).add_const t).exp
  · intro h
    obtain ⟨d,dx,dt,hx,hxx⟩ := h (π/4) 1 one_pos
    have both := compute wave (π/4) 1 d d dx dt hx hxx
    have e := both.1.trans both.2.symm
    rw [(wave_values _ _).1, (wave_values _ _).2] at e
    unfold wave at e
    rw [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, mul_one] at e
    linarith [exp_pos (-2 * (1:ℝ))]
  · intro x t _
    refine ⟨6*x, fun y => 3*y^2 + 6*t, ?_, ?_, ?_⟩
    · convert (((hasDerivAt_id' t).const_mul (6*x)).const_add (x^3)) using 1
      ring
    · intro y
      have d := hasDerivAt_id' y
      convert (d.pow 3).add ((d.const_mul 6).mul_const t) using 1
      norm_num
    · convert ((((hasDerivAt_id' x).pow 2).const_mul 3).add_const (6*t)) using 1
      norm_num
      ring

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods2.Scale
