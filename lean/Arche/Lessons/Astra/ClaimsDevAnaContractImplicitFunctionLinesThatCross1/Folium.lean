import Mathlib

open Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Folium

def F (x y : ℝ) := x^3 + y^3 - 3*x*y
def a := (2 : ℝ) ^ (1/3 : ℝ)
def b := (4 : ℝ) ^ (1/3 : ℝ)

private lemma cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3 : ℝ))^3 = x := by
  simpa only [one_div, Nat.cast_ofNat] using rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)

private lemma critical (x y : ℝ) :
    (deriv (fun t => F t y) x = 0 ∧ deriv (F x) y = 0) ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  have dx : HasDerivAt (fun t => F t y) (3*x^2 - 3*y) x := by
    unfold F
    convert ((hasDerivAt_pow 3 x).add_const (y^3)).sub
      (((hasDerivAt_id' x).const_mul 3).mul_const y) using 1
    norm_num
  have dy : HasDerivAt (F x) (3*y^2 - 3*x) y := by
    unfold F
    convert ((hasDerivAt_pow 3 y).const_add (x^3)).sub
      ((hasDerivAt_id' y).const_mul (3*x)) using 1
    norm_num
  rw [dx.deriv,dy.deriv]
  constructor
  · rintro ⟨h,k⟩
    have yy : y = x^2 := by linarith
    rw [yy] at k
    have e : x * (x-1) * (x^2+x+1) = 0 := by linear_combination k/3
    have p : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne') with z|z
    · left; simp [yy,z]
    · right; simp [yy,sub_eq_zero.mp z]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

theorem certificate :
    (∀ x y, (deriv (fun t => F t y) x = 0 ∧ deriv (F x) y = 0) ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) ∧
    F 0 0 = 0 ∧ F 1 1 = -1 ∧ (∀ t, F t t = 2*t^3 - 3*t^2 ∧ F t (-t) = 3*t^2) ∧
    0 < a ∧ 0 < b ∧ F a b = 0 ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F x y = 0 → y ≤ b ∧ (y = b → x = a) := by
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ca : a^3 = 2 := cube (by norm_num)
  have cb : b^3 = 4 := cube (by norm_num)
  refine ⟨critical, by norm_num [F], by norm_num [F], fun t => by unfold F; constructor <;> ring,
    ha,hb,?_,?_⟩
  · have e : a*b = 2 := by
      refine (pow_left_inj₀ ?_ ?_ (by decide : (3:ℕ) ≠ 0)).mp ?_ <;> try positivity
      rw [mul_pow, ca, cb]
      norm_num
    unfold F
    linarith
  intro x y hx hy hf
  have eq : x^3 + y^3 = 3*x*y := sub_eq_zero.mp hf
  -- The sharp two-variable bound, with equality only at the optimal ratio.
  have id : (2*x^3-y^3)^2 * (x^3+4*y^3) = 27*x^3*y^3*(4-y^3) := by
    calc _ = 4*(x^3+y^3)^3 - 27*x^3*(y^3)^2 := by ring
         _ = _ := by rw [eq]; ring
  constructor
  · by_cases h : x = 0
    · rw [h] at eq
      have : y^3 = 0 := by simpa using eq
      exact (eq_zero_of_pow_eq_zero this).le.trans hb.le
    by_cases g : y = 0
    · exact g.le.trans hb.le
    have p : 0 < 27*x^3*y^3 := by positivity
    have le := nonneg_of_mul_nonneg_right (show 0 ≤ 27*x^3*y^3*(4-y^3) by
      rw [← id]; positivity) p
    exact (pow_le_pow_iff_left₀ hy hb.le (by decide : (3:ℕ) ≠ 0)).mp (by linarith)
  · intro yy
    have yp : 0 < y := yy.symm ▸ hb
    have p : 0 < x^3+4*y^3 := by positivity
    have z : (2*x^3-y^3)^2 = 0 := by
      apply (mul_eq_zero.mp (show (2*x^3-y^3)^2 * (x^3+4*y^3) = 0 by
        rw [id]; simp [yy,cb])).resolve_right p.ne'
    exact (pow_left_inj₀ hx ha.le (by decide : (3:ℕ) ≠ 0)).mp (by linarith [eq_zero_of_pow_eq_zero z, show y^3 = 4 by rw [yy,cb]])

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Folium
