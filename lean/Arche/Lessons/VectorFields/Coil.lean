import Arche.Lessons.VectorFields.Linking
noncomputable section
open Set Real
namespace Arche.Lessons.VectorFields.Coil
open Squares Charts Linking

/-- The coil with `n` turns around the circle. -/
def coil (n : ℕ) (s : ℝ) : V :=
  ![(2+cos (n*s))*cos s,(2+cos (n*s))*sin s,sin (n*s)]

/-- The circle. -/
def circle (t : ℝ) : V := ![2*cos t,2*sin t,0]

lemma coilD (n : ℕ) (s : ℝ) : deriv (coil n) s =
    ![-n*sin (n*s)*cos s-(2+cos (n*s))*sin s,-n*sin (n*s)*sin s+(2+cos (n*s))*cos s,n*cos (n*s)] := by
  have m : HasDerivAt (fun s : ℝ => n*s) n s := by simpa using (hasDerivAt_id' s).const_mul (n:ℝ)
  have c := (m.cos).const_add 2
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact (c.mul (hasDerivAt_cos s)).congr_deriv (by simp; ring)
  · exact (c.mul (hasDerivAt_sin s)).congr_deriv
      (by change _ = -n*sin (n*s)*sin s+(2+cos (n*s))*cos s; ring)
  · exact m.sin.congr_deriv (by simp; ring)

lemma circleD (t : ℝ) : deriv circle t = ![-2*sin t,2*cos t,0] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((hasDerivAt_cos t).const_mul 2).congr_deriv (by simp)
  · exact ((hasDerivAt_sin t).const_mul 2).congr_deriv (by simp)
  · exact hasDerivAt_const t 0

/-- The projections agree only for `cos ns = 0` and `t = s` up to multiples of `2π`. -/
lemma meet {n : ℕ} {s t : ℝ} (h0 : coil n s 0 = circle t 0) (h1 : coil n s 1 = circle t 1) :
    cos (n*s) = 0 ∧ cos s = cos t ∧ sin s = sin t := by
  simp only [coil,circle,Matrix.cons_val] at h0 h1
  have p : (2+cos (n*s))^2 = 4 := by
    have a := sin_sq_add_cos_sq s
    have b := sin_sq_add_cos_sq t
    have a0 : ((2+cos (n*s))*cos s)^2 = (2*cos t)^2 := by rw [h0]
    have a1 : ((2+cos (n*s))*sin s)^2 = (2*sin t)^2 := by rw [h1]
    linear_combination a0+a1-(2+cos (n*s))^2*a+4*b
  have c : cos (n*s) = 0 := by nlinarith [neg_one_le_cos (n*s),cos_le_one (n*s)]
  rw [c] at h0 h1
  exact ⟨c,by linarith,by linarith⟩

lemma curves (n : ℕ) : Curves (2*π) (2*π) (coil n) circle where
  apos := two_pi_pos
  bpos := two_pi_pos
  smooth1 := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp only [coil,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,Fin.mk_one] <;> fun_prop
  smooth2 := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp only [circle,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,Fin.mk_one] <;> fun_prop
  period1 s := by
    have a : (n:ℝ)*(s+2*π) = n*s+n*(2*π) := by ring
    simp [coil,a]
  period2 t := by simp [circle]
  disjoint s t h := by
    obtain ⟨c,-,-⟩ := meet (congrFun h 0) (congrFun h 1)
    have z : sin (n*s) = 0 := congrFun h 2
    have := sin_sq_add_cos_sq (n*s)
    rw [c,z] at this
    norm_num at this

lemma tangents {n : ℕ} {p : P} (hp : p ∈ Cross (coil n) circle) :
    det2 (pr (deriv (coil n) p.1)) (pr (deriv circle p.2)) = -2*n*sin (n*p.1) := by
  obtain ⟨c,a,b⟩ := meet (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  rw [coilD,circleD]
  simp only [det2,pr,Matrix.cons_val,← a,← b,c]
  linear_combination -2*n*sin (n*p.1)*sin_sq_add_cos_sq p.1

/-- x.top.intersections.coil.solution, step 1. -/
theorem number {n : ℕ} (hn : 1 ≤ n) : lk (2*π) (2*π) (coil n) circle = -n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have pp := pi_pos
  have gen : ∀ p ∈ Cross (coil n) circle,
      LinearIndependent ℝ ![pr (deriv (coil n) p.1),pr (deriv circle p.2)] := by
    intro p hp
    rw [indep_iff,tangents hp]
    obtain ⟨c,-,-⟩ := meet (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    have := sin_sq_add_cos_sq (n*p.1)
    have : sin (n*p.1) ≠ 0 := by intro z; rw [c,z] at this; norm_num at this
    simp [this,n0.ne']
  rw [(partc (curves n) gen).2.2]
  let e (j : ℕ) : P := ((π/2+j*(2*π))/n,(π/2+j*(2*π))/n)
  have ne (j : ℕ) : n*(e j).1 = π/2+j*(2*π) := by simp only [e]; field_simp
  have one (j : ℕ) : sin (n*(e j).1) = 1 ∧ cos (n*(e j).1) = 0 := by rw [ne]; simp
  have cr (j : ℕ) : e j ∈ Cross (coil n) circle := by
    change (coil n (e j).1 0,coil n (e j).1 1) = (circle (e j).1 0,circle (e j).1 1)
    simp only [coil,circle,Matrix.cons_val,(one j).2,add_zero]
  have ab (j : ℕ) : circle (e j).2 2 < coil n (e j).1 2 := by
    simp only [coil,circle,Matrix.cons_val,(one j).1]; norm_num
  have B : BijOn e (Finset.range n : Set ℕ)
      (Cross (coil n) circle ∩ Above (coil n) circle ∩ box (2*π) (2*π)) := by
    refine ⟨fun j hj => ⟨⟨cr j,ab j⟩,?_⟩,fun j _ k _ h => ?_,?_⟩
    · have hj : j+1 ≤ n := by simpa using hj
      have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      have i : (π/2+j*(2*π))/n ∈ Ico 0 (2*π) := by
        refine ⟨by positivity,?_⟩
        rw [div_lt_iff₀ n0]
        nlinarith
      exact ⟨i,i⟩
    · have := congrArg (fun p : P => n*p.1) h
      simp only [ne] at this
      have : (j:ℝ) = k := by
        have := add_left_cancel this
        exact mul_right_cancel₀ (by positivity) this
      exact_mod_cast this
    · rintro ⟨s,t⟩ ⟨⟨h,u⟩,⟨s0,s1⟩,t0,t1⟩
      simp only at s0 s1 t0 t1
      obtain ⟨c,a,b⟩ := meet (congrArg Prod.fst h) (congrArg Prod.snd h)
      simp only at c a b
      have u : 0 < sin (n*s) := u
      have st : s = t := by
        have : cos (s-t) = 1 := by rw [cos_sub,a,b]; nlinarith [sin_sq_add_cos_sq t]
        have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp this
        linarith
      have si : sin (n*s) = 1 := by
        have := sin_sq_add_cos_sq (n*s)
        rw [c] at this
        nlinarith
      obtain ⟨k,hk⟩ := sin_eq_one_iff.mp si
      have l1 : n*s < n*(2*π) := mul_lt_mul_of_pos_left s1 n0
      have l0 : 0 ≤ n*s := by positivity
      have k0 : -1 < k := by
        by_contra! q
        have : (k:ℝ) ≤ -1 := by exact_mod_cast q
        nlinarith
      have k1 : k < n := by
        by_contra! q
        have : (n:ℝ) ≤ k := by exact_mod_cast q
        nlinarith
      lift k to ℕ using by omega
      have es : (π/2+(k:ℝ)*(2*π))/n = s := by
        rw [div_eq_iff n0.ne']; push_cast at hk; linarith
      exact ⟨k,by simpa using k1,Prod.ext es (es.trans st)⟩
  have C := count_bij (v := fun _ => -1) (w := sgn (coil n) circle) e B fun j _ => by
    rw [sgn,ite_eq_left (ab j),tangents (cr j),(one j).1,sign_neg (by norm_num),
      sign_neg (by nlinarith)]
  rw [← C,count,finsum_mem_coe_finset]
  simp

/-- x.top.intersections.coil.solution, both parts. The deformations in (b) are families of closed
curves with the period `2π` that avoid the circle and are twice continuously differentiable. -/
theorem solution :
    (∀ n : ℕ, 1 ≤ n → lk (2*π) (2*π) (coil n) circle = -n) ∧
    ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → n ≠ n' → ¬ ∃ Γ : ℝ → ℝ → V,
      (∀ u ∈ Icc (0:ℝ) 1, ContDiff ℝ 2 (Γ u) ∧ Function.Periodic (Γ u) (2*π) ∧
        ∀ s t, Γ u s ≠ circle t) ∧
      ContinuousOn (fun x : P => Γ x.1 x.2) (Icc 0 1 ×ˢ univ) ∧
      ContinuousOn (fun x : P => deriv (Γ x.1) x.2) (Icc 0 1 ×ˢ univ) ∧
      Γ 0 = coil n ∧ Γ 1 = coil n' := by
  refine ⟨fun n hn => number hn,fun n n' hn hn' ne => ?_⟩
  rintro ⟨Γ,h,c,c',e0,e1⟩
  have K := curves n
  have H := partb (δ := fun _ => circle) (fun u hu => ⟨K.apos,K.bpos,(h u hu).1,K.smooth2,(h u hu).2.1,
    K.period2,(h u hu).2.2⟩) c c' (K.smooth2.continuous.comp continuous_snd).continuousOn
    ((K.smooth2.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn
    0 (by simp) 1 (by simp)
  rw [e0,e1,number hn,number hn'] at H
  exact ne (by exact_mod_cast neg_injective H)

end Arche.Lessons.VectorFields.Coil
