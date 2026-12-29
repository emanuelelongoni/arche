import Arche.Lessons.Astra.NtPlacesNumbers3.Order

namespace Arche.Lessons.Astra.NtPlacesNumbers3.UnitClasses
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared
open Arche.Lessons.Astra.NtPlacesNumbers3.Order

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

lemma uv : U*V = 1 := product
lemma nu : N U = 1 := by decide
lemma nv : N V = 1 := by decide

/-- Representatives of the units modulo cubes. -/
def good (x : E) := ∃ i : ℕ, i < 3 ∧ ∃ y : E, x = V^i * y^3

lemma nextV {x : E} (h : good x) : good (x*V) := by
  obtain ⟨i,hi,y,rfl⟩ := h
  by_cases b : i + 1 = 3
  · have : i = 2 := by omega
    subst i
    exact ⟨0,by decide,V*y,by ring⟩
  exact ⟨i+1,by omega,y,by ring⟩

lemma nextU {x : E} (h : good x) : good (x*U) := by
  obtain ⟨i,hi,y,rfl⟩ := h
  cases i with
  | zero =>
    refine ⟨2,by decide,U*y,?_⟩
    calc
      _ = (U*V)^2 * (y^3 * U) := by rw [uv]; ring
      _ = _ := by ring
  | succ i =>
    refine ⟨i,by omega,y,?_⟩
    rw [pow_succ]
    calc
      _ = V^i*y^3*(U*V) := by ring
      _ = _ := by rw [uv,mul_one]

lemma scale {t : ℝ} (e : t^3 = 6) {u : E} (h : N u = 1) (k : ℤ) :
    ∃ v, N v = 1 ∧ (good v → good u) ∧ realPart t v = realPart t u * realPart t U ^ k := by
  have inv : realPart t U * realPart t V = 1 := by rw [← real_mul e,product]; simp [realPart]
  have z : realPart t U ≠ 0 := left_ne_zero_of_mul_eq_one inv
  induction k using Int.induction_on with
  | zero => exact ⟨u,h,id,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,g,eq⟩ := ih
    refine ⟨Shared.mul v U,by rw [N_mul,hv,nu,mul_one],?_,?_⟩
    · intro a
      apply g
      have b : good (v*U*V) := nextV a
      rwa [mul_assoc,uv,mul_one] at b
    rw [real_mul e,eq,zpow_add₀ z,zpow_one,mul_assoc]
  | pred n ih =>
    obtain ⟨v,hv,g,eq⟩ := ih
    refine ⟨Shared.mul v V,by rw [N_mul,hv,nv,mul_one],?_,?_⟩
    · intro a
      apply g
      have b : good (v*V*U) := nextU a
      rwa [mul_assoc,mul_comm V U,uv,mul_one] at b
    rw [real_mul e,eq,zpow_sub₀ z,zpow_one,div_eq_mul_inv,← inv_eq_of_mul_eq_one_right inv,mul_assoc]

lemma reduce {u : E} (h : N u = 1) (t : ℝ) (e : t^3 = 6) (tl : 1.8 < t) (th : t < 1.9) :
    ∃ v, N v = 1 ∧ (good v → good u) ∧ 1/19 ≤ realPart t v ∧ realPart t v ≤ 19 := by
  have pos : 0 < realPart t u := by
    have H := norm_real e u
    rw [h] at H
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
  obtain ⟨v,hv,g,eq⟩ := scale e h (-k)
  refine ⟨v,hv,g,?_⟩
  rw [eq,zpow_neg,← div_eq_mul_inv]
  have r : 0 < realPart t U := by linarith
  have rz : 0 < realPart t U ^ k := by positivity
  rw [le_div_iff₀ rz,div_le_iff₀ rz]
  rw [zpow_add₀ r.ne',zpow_one] at b
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_left up rz.le]

set_option maxHeartbeats 0 in
private lemma box : ∀ i : Fin 25, ∀ j : Fin 15, ∀ k : Fin 9,
    let v : E := ⟨i.val-(12:ℤ),j.val-(7:ℤ),k.val-(4:ℤ)⟩
    N v = 1 → v.a = 1 ∧ ((v.b = 0 ∧ v.c = 0) ∨ (v.b = -6 ∧ v.c = 3)) := by
  decide +kernel

/-- Multiply by a power of the unit U = ε⁻¹ to put the real embedding
in [1/19,19]. The two complex embeddings now have squared modulus
at most 19, so only a small box of triples remains. -/
theorem normOne {u : E} (h : N u = 1) : good u := by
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
  obtain ⟨v,hv,g,l,r⟩ := reduce h t e tl th
  have R : radius t v ≤ 19 := by
    have w := norm_real e v
    rw [hv] at w
    push_cast at w
    linarith [mul_le_mul_of_nonneg_right l (radius_nn t v)]
  have sum : (v.a:ℝ)^2 + (v.b*t)^2 + (v.c*t^2)^2 ≤ 133 := by
    linarith [conj_est t v, pow_le_pow_left₀ (by linarith : 0 ≤ realPart t v) r 2]
  have bb : (1.8:ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) tl.le 2
  have cc := pow_le_pow_left₀ (by norm_num) bb 2
  rw [mul_pow,mul_pow] at sum
  have q := mul_le_mul_of_nonneg_left bb (sq_nonneg (v.b:ℝ))
  have p := mul_le_mul_of_nonneg_left cc (sq_nonneg (v.c:ℝ))
  have a : v.a^2 ≤ 133 := by
    exact_mod_cast (show (v.a:ℝ)^2 ≤ 133 by
      linarith [sq_nonneg (v.b:ℝ),sq_nonneg (v.c:ℝ)])
  have b : v.b^2 ≤ 49 := by
    exact_mod_cast (show (v.b:ℝ)^2 ≤ 49 by
      linarith [sq_nonneg (v.a:ℝ),sq_nonneg (v.c:ℝ)])
  have c : v.c^2 ≤ 16 := by
    exact_mod_cast (show (v.c:ℝ)^2 ≤ 16 by
      linarith [sq_nonneg (v.a:ℝ),sq_nonneg (v.b:ℝ)])
  have aa : -12 ≤ v.a ∧ v.a ≤ 12 := by constructor <;> nlinarith
  have ab : -7 ≤ v.b ∧ v.b ≤ 7 := by constructor <;> nlinarith
  have ac : -4 ≤ v.c ∧ v.c ≤ 4 := by constructor <;> nlinarith
  apply g
  have d := box ⟨(v.a+12).toNat,by omega⟩ ⟨(v.b+7).toNat,by omega⟩
    ⟨(v.c+4).toNat,by omega⟩
  dsimp only at d
  rw [show (((v.a+12).toNat:ℤ)-12) = v.a by omega,
    show (((v.b+7).toNat:ℤ)-7) = v.b by omega,show (((v.c+4).toNat:ℤ)-4) = v.c by omega] at d
  rcases d hv with ⟨ha,⟨hb,hc⟩ | ⟨hb,hc⟩⟩
  · have eq : v = 1 := E.ext ha hb hc
    exact ⟨0,by decide,1,by simp [eq]⟩
  have eq : v = V := E.ext ha hb hc
  exact ⟨1,by decide,1,by simp [eq]⟩

lemma unit_of_norm {x : E} (h : (N x).natAbs = 1) : IsUnit x := by
  rcases (show N x = 1 ∨ N x = -1 from by omega) with a|a
  · exact isUnit_iff_dvd_one.mpr ⟨adj x,by rw [cofactor x,a,Int.cast_one]⟩
  exact isUnit_iff_dvd_one.mpr ⟨-adj x,by rw [mul_neg,cofactor x,a]; simp⟩

/-- Include negative norms by absorbing the sign in the cube. -/
theorem classes {u : E} (h : (N u).natAbs = 1) :
    ∃ i : ℕ, i < 3 ∧ ∃ x : E, IsUnit x ∧ u = V^i * x^3 := by
  have g : good u := by
    rcases (show N u = 1 ∨ N u = -1 from by omega) with a|a
    · exact normOne a
    obtain ⟨i,b,y,e⟩ := normOne (u := -u) (by rw [negN,a]; norm_num)
    refine ⟨i,b,-y,?_⟩
    linear_combination -e
  obtain ⟨i,b,y,e⟩ := g
  refine ⟨i,b,y,unit_of_norm ?_,e⟩
  have power : N (V^i) = 1 := by
    clear e b
    induction i with
    | zero => rw [pow_zero,one]; decide
    | succ i ih => rw [pow_succ,nm,ih,nv,mul_one]
  rw [e,nm,power,one_mul,pow_succ,sq,nm,nm,Int.natAbs_mul,Int.natAbs_mul] at h
  exact Nat.eq_one_of_dvd_one (h ▸ dvd_mul_left _ _ : (N y).natAbs ∣ 1)

end
end Arche.Lessons.Astra.NtPlacesNumbers3.UnitClasses
