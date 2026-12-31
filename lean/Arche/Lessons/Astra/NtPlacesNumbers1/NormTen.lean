import Arche.Lessons.Astra.NtPlacesNumbers1.Shared

namespace Arche.Lessons.Astra.NtPlacesNumbers1.NormTen
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers1 Shared

def U : E := ⟨109,60,33⟩
def V : E := ⟨1,-6,3⟩

lemma product : mul U V = ⟨1,0,0⟩ := by ext <;> decide

def realPart (t : ℝ) (u : E) := (u.a:ℝ) + u.b*t + u.c*t^2

lemma real_mul {t : ℝ} (e : t^3 = 6) (u v : E) :
    realPart t (mul u v) = realPart t u * realPart t v := by
  simp only [realPart,mul]
  push_cast
  linear_combination -(u.b*v.c+u.c*v.b+t*u.c*v.c : ℝ) * e

def radius (t : ℝ) (v : E) :=
  (((v.a : ℝ)-v.b*t)^2 + (v.b*t-v.c*t^2)^2 + (v.c*t^2-v.a)^2)/2

lemma radius_nn (t : ℝ) (v : E) : 0 ≤ radius t v := by unfold radius; positivity

lemma norm_real {t : ℝ} (e : t^3 = 6) (v : E) :
    realPart t v * radius t v = (N v:ℝ) := by
  simp only [realPart,radius,N]
  push_cast
  linear_combination ((v.b:ℝ)^3 + (t^3+6)*(v.c:ℝ)^3 - 3*v.a*v.b*v.c)*e

lemma conj_est (t : ℝ) (v : E) : realPart t v ^ 2 + 2 * radius t v =
    3*((v.a:ℝ)^2 + (v.b*t)^2 + (v.c*t^2)^2) := by
  unfold realPart radius
  ring

def bad (u : E) : Prop := N u = 10 ∧ 3 ∣ u.c

lemma stable {u v : E} (h : bad u) (n : N v = 1) (b : 3 ∣ v.b) (c : 3 ∣ v.c) :
    bad (mul u v) := by
  exact ⟨by rw [N_mul,h.1,n,mul_one],
    dvd_add (dvd_add (dvd_mul_of_dvd_left h.2 _) (dvd_mul_of_dvd_right b _))
      (dvd_mul_of_dvd_right c _)⟩

lemma scale {t : ℝ} (e : t^3 = 6) {u : E} (h : bad u) (k : ℤ) :
    ∃ v, bad v ∧ realPart t v = realPart t u * realPart t U ^ k := by
  have inv : realPart t U * realPart t V = 1 := by rw [← real_mul e,product]; simp [realPart]
  have z : realPart t U ≠ 0 := left_ne_zero_of_mul_eq_one inv
  induction k using Int.induction_on with
  | zero => exact ⟨u,h,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,eq⟩ := ih
    refine ⟨mul v U,stable hv (by decide) (by decide) (by decide),?_⟩
    rw [real_mul e,eq,zpow_add₀ z,zpow_one,mul_assoc]
  | pred n ih =>
    obtain ⟨v,hv,eq⟩ := ih
    refine ⟨mul v V,stable hv (by decide) (by decide) (by decide),?_⟩
    rw [real_mul e,eq,zpow_sub₀ z,zpow_one,div_eq_mul_inv,← inv_eq_of_mul_eq_one_right inv,mul_assoc]

lemma reduce {u : E} (h : bad u) (t : ℝ) (e : t^3 = 6) (tl : 1.8 < t) (th : t < 1.9) :
    ∃ v, bad v ∧ 1/19 ≤ realPart t v ∧ realPart t v ≤ 19 := by
  have pos : 0 < realPart t u := by
    have H := norm_real e u
    rw [h.1] at H
    by_contra! H'
    have := mul_nonpos_of_nonpos_of_nonneg H' (radius_nn t u)
    norm_num [H] at this
  have up : realPart t U ≤ 361 := by
    norm_num [realPart,U]
    nlinarith
  have low : 1 < realPart t U := by
    norm_num [realPart,U]
    nlinarith
  obtain ⟨k,a,b⟩ := exists_mem_Ico_zpow (show 0 < 19*realPart t u by positivity) low
  obtain ⟨v,hv,eq⟩ := scale e h (-k)
  refine ⟨v,hv,?_⟩
  rw [eq,zpow_neg,← div_eq_mul_inv]
  have r : 0 < realPart t U := by linarith
  have rz : 0 < realPart t U ^ k := by positivity
  rw [le_div_iff₀ rz,div_le_iff₀ rz]
  rw [zpow_add₀ r.ne',zpow_one] at b
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_left up rz.le]

set_option maxHeartbeats 0 in
private lemma box : ∀ i : Fin 33, ∀ j : Fin 19, ∀ k : Fin 11,
    ¬bad ⟨i.val- (16:ℤ),j.val-(9:ℤ),k.val-(5:ℤ)⟩ := by
  unfold bad
  decide +kernel

/-- All norm-ten elements have a nonzero quadratic coefficient modulo
three. Multiplying by the explicit unit or its inverse preserves this
condition, so a single bounded box settles the question. -/
theorem obstruction (u : E) : ¬bad u := by
  intro h
  let t : ℝ := 6^((3:ℝ)⁻¹)
  have e : t^3 = 6 := by
    unfold t
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  have tl : 1.8 < t := by
    by_contra! a
    have := pow_le_pow_left₀ (show 0 ≤ t by unfold t; positivity) a 3
    linarith
  have th : t < 1.9 := by
    by_contra! a
    have := pow_le_pow_left₀ (by norm_num) a 3
    linarith
  obtain ⟨v,hv,l,r⟩ := reduce h t e tl th
  have R : radius t v ≤ 190 := by
    have w := norm_real e v
    rw [hv.1] at w
    push_cast at w
    linarith [mul_le_mul_of_nonneg_right l (radius_nn t v)]
  have sum : (v.a:ℝ)^2 + (v.b*t)^2 + (v.c*t^2)^2 ≤ 247 := by
    linarith [conj_est t v, pow_le_pow_left₀ (by linarith : 0 ≤ realPart t v) r 2]
  have bb : (1.8:ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) tl.le 2
  have cc := pow_le_pow_left₀ (by norm_num) bb 2
  rw [mul_pow,mul_pow] at sum
  have q := mul_le_mul_of_nonneg_left bb (sq_nonneg (v.b:ℝ))
  have p := mul_le_mul_of_nonneg_left cc (sq_nonneg (v.c:ℝ))
  have a : v.a^2 ≤ 247 := by
    exact_mod_cast (show (v.a:ℝ)^2 ≤ 247 by
      linarith [sq_nonneg (v.b:ℝ),sq_nonneg (v.c:ℝ)])
  have b : v.b^2 ≤ 81 := by
    exact_mod_cast (show (v.b:ℝ)^2 ≤ 81 by
      linarith [sq_nonneg (v.a:ℝ),sq_nonneg (v.c:ℝ)])
  have c : v.c^2 ≤ 25 := by
    exact_mod_cast (show (v.c:ℝ)^2 ≤ 25 by
      linarith [sq_nonneg (v.a:ℝ),sq_nonneg (v.b:ℝ)])
  have aa : -16 ≤ v.a ∧ v.a ≤ 16 := by constructor <;> nlinarith
  have ab : -9 ≤ v.b ∧ v.b ≤ 9 := by constructor <;> nlinarith
  have ac : -5 ≤ v.c ∧ v.c ≤ 5 := by constructor <;> nlinarith
  have d := box ⟨(v.a+16).toNat,by omega⟩ ⟨(v.b+9).toNat,by omega⟩
    ⟨(v.c+5).toNat,by omega⟩
  apply d
  rwa [show (((v.a+16).toNat:ℤ)-16) = v.a by omega,
    show (((v.b+9).toNat:ℤ)-9) = v.b by omega,show (((v.c+5).toNat:ℤ)-5) = v.c by omega]

end
end Arche.Lessons.Astra.NtPlacesNumbers1.NormTen
