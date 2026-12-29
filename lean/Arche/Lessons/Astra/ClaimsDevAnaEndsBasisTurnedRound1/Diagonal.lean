import Mathlib

open Real Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Diagonal

def p (x : ℝ) := 1/7+x
def t (x : ℝ) := log (1+7*x)
def r (x : ℝ) := log 8 - t x

abbrev J := Icc (0:ℝ) 1

private lemma pp {x} (hx : x ∈ J) : 0 < p x := by
  unfold p
  linarith [hx.1]

private lemma lp : 0 < log 8 := log_pos (by norm_num)

private lemma dt {x} (hx : x ∈ J) : HasDerivAt t (p x)⁻¹ x := by
  have h : 1+7*x ≠ 0 := by linarith [hx.1]
  convert! (((hasDerivAt_id' x).const_mul 7).const_add 1).log h using 1
  rw [show p x = (1+7*x)/7 by unfold p; ring]
  field_simp

private lemma flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
    (d : ∀ x ∈ J, HasDerivWithinAt u 0 J x) {x} (hx : x ∈ J) : u x = u 0 := by
  apply (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun y hy => (d y hy).differentiableWithinAt) _ hx (by simp)
  intro y hy
  rw [(d y hy).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one y hy)]
  ext
  simp

/-- Here v is the flux p u'. -/
def Homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : ℝ → E) :=
  ∀ x ∈ J, HasDerivWithinAt u ((p x)⁻¹ • v x) J x ∧ HasDerivWithinAt v 0 J x

private lemma noZero (u v : ℝ → ℂ) (h : Homogeneous u v) (l : u 0 = 0) (b : u 1 = 0) :
    ∀ x ∈ J, u x = 0 := by
  have F : ∀ x ∈ J, HasDerivWithinAt (fun y => u y - t y • v 0) 0 J x := by
    intro x hx
    have eq := flat (u := v) (fun y hy => (h y hy).2) hx
    simpa [eq] using ((h x hx).1.fun_sub (((dt hx).smul_const (v 0)).hasDerivWithinAt (s := J)))
  have one := flat F (x := 1) (by simp [J])
  have hv : v 0 = 0 := by
    have z : log 8 • v 0 = 0 := by simpa only [b,l,t, mul_one,mul_zero, add_zero, log_one, zero_smul,sub_zero, zero_sub, neg_eq_zero, show (1:ℝ)+7=8 by norm_num] using one
    exact (smul_eq_zero.mp z).resolve_left lp.ne'
  intro x hx
  simpa [hv,l] using flat F hx

/-- Green's two-solution formula, with c = p (t' r - t r'). -/
def G (x s : ℝ) := if x ≤ s then t x * r s / log 8 else t s * r x / log 8

private lemma diag (x : ℝ) : G x x = t x * (log 8 - t x) / log 8 := by simp [G,r]

private def primitive (x : ℝ) :=
  p x * (log 8 * (t x - 1) - (t x ^ 2 - 2*t x + 2)) / log 8

private lemma area : (∫ x in (0:ℝ)..1, G x x) = 9/7 - 2/log 8 := by
  have d (x : ℝ) (hx : x ∈ J) : HasDerivAt primitive (G x x) x := by
    have dp : HasDerivAt p 1 x := (hasDerivAt_id' x).const_add (1/7)
    have h := dt hx
    rw [diag]
    convert! (dp.mul (((h.sub_const 1).const_mul (log 8)).sub
      ((((h.pow 2).sub (h.const_mul 2))).add_const 2))).div_const (log 8) using 1
    have hpx := pp hx
    have hl := lp
    norm_num
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive)
    (fun x hx => d x (by simpa [uIcc_of_le zero_le_one] using hx))]
  · have hl := lp
    norm_num [primitive,p,t]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp_rw [diag]
    have c := (dt hx).continuousAt
    exact ((c.mul (continuousAt_const.sub c)).div_const _).continuousWithinAt

theorem certificate :
    (∀ x ∈ J, 0 < p x) ∧
    (∀ u v : ℝ → ℂ, Homogeneous u v → u 0 = 0 → u 1 = 0 → ∀ x ∈ J, u x = 0) ∧
    t 0 = 0 ∧ r 1 = 0 ∧ t 1 ≠ 0 ∧ r 0 ≠ 0 ∧
    Homogeneous t (fun _ => 1) ∧ Homogeneous r (fun _ => -1) ∧
    (∀ x ∈ J, p x * (deriv t x * r x - t x * deriv r x) = log 8) ∧ 0 < log 8 ∧
    (∀ x, G x x = t x * (log 8 - t x) / log 8) ∧
    (∫ x in (0:ℝ)..1, G x x) = 9/7 - 2/log 8 ∧
    0.3239 < 9/7 - 2/log 8 ∧ 9/7 - 2/log 8 < 0.3240 := by
  refine ⟨fun _ => pp,noZero,by norm_num [t],by norm_num [r,t],by norm_num [t,lp.ne'],
    by norm_num [r,t,lp.ne'],?_,?_,?_,lp,diag,area,?_⟩
  · intro x hx
    exact ⟨by simpa using (dt hx).hasDerivWithinAt (s := J),
      (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt⟩
  · intro x hx
    exact ⟨by unfold r; simpa using ((dt hx).const_sub (log 8)).hasDerivWithinAt (s := J),
      (hasDerivAt_const x (-1:ℝ)).hasDerivWithinAt⟩
  · intro x hx
    have hr : HasDerivAt r (-(p x)⁻¹) x := (dt hx).const_sub _
    rw [(dt hx).deriv, hr.deriv, r]
    have hp := pp hx
    field_simp
    ring
  · have eq : log 8 = 3 * log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
    have hl := lp
    constructor <;> field_simp <;> linarith [log_two_gt_d9,log_two_lt_d9]

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Diagonal
