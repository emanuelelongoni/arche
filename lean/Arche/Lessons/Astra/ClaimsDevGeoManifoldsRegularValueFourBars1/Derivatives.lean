import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Derivatives
open Shared Real

variable {a b c d t u : ℝ}

private theorem dt (a c d t u : ℝ) :
    deriv (fun x => G a c d x u) t =
    2*a*((d+c*cos u)*sin t - c*sin u*cos t) := by
  have h := ((((hasDerivAt_cos t).const_mul a).sub_const (d+c*cos u)).pow 2).add
    ((((hasDerivAt_sin t).const_mul a).sub_const (c*sin u)).pow 2)
  rw [show deriv (fun x => G a c d x u) t = _ from h.deriv]
  ring

private theorem du (a c d t u : ℝ) :
    deriv (G a c d t) u =
    2*c*((a*cos t-d)*sin u - a*sin t*cos u) := by
  have h := (((((hasDerivAt_cos u).const_mul c).const_add d).const_sub (a*cos t)).pow 2).add
    ((((hasDerivAt_sin u).const_mul c).const_sub (a*sin t)).pow 2)
  rw [show deriv (G a c d t) u = _ from h.deriv]
  ring

def Parallel (x y v : ℝ) : Prop := ∃ r : ℝ, x = r*cos v ∧ y = r*sin v

private theorem parallel (x y v : ℝ) : Parallel x y v ↔ x*sin v - y*cos v = 0 := by
  constructor
  · rintro ⟨r,rfl,rfl⟩
    ring
  · intro h
    refine ⟨x*cos v + y*sin v, ?_, ?_⟩
    · linear_combination sin v * h - x * sin_sq_add_cos_sq v
    · linear_combination -cos v * h - y * sin_sq_add_cos_sq v

theorem partials (ha : 0 < a) (hc : 0 < c) (d t u : ℝ) :
    let x := a*cos t - (d+c*cos u)
    let y := a*sin t - c*sin u
    (deriv (fun z => G a c d z u) t = 0 ↔ Parallel x y t) ∧
    (deriv (G a c d t) u = 0 ↔ Parallel x y u) := by
  dsimp only
  rw [dt, du, parallel, parallel, mul_eq_zero, mul_eq_zero (a := 2*c),
    or_iff_right (by positivity : 2*a ≠ 0), or_iff_right (by positivity : 2*c ≠ 0)]
  constructor
  · constructor <;> intro h <;> linear_combination -h
  · constructor <;> intro h <;> linear_combination h

private theorem straight (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : G a c d t u = b^2) (ht : deriv (fun z => G a c d z u) t = 0)
    (hu : deriv (G a c d t) u = 0) :
    sin t = 0 ∧ sin u = 0 ∧ (cos t = 1 ∨ cos t = -1) ∧
    (-cos u = 1 ∨ -cos u = -1) ∧
    ∃ j : ℝ, (j = 1 ∨ j = -1) ∧ cos t*a + j*b + -cos u*c = d := by
  let x := a*cos t - (d+c*cos u)
  let y := a*sin t - c*sin u
  have et : x*sin t - y*cos t = 0 := (parallel ..).mp ((partials ha hc d t u).1.mp ht)
  have eu : x*sin u - y*cos u = 0 := (parallel ..).mp ((partials ha hc d t u).2.mp hu)
  have hy : y = 0 := by
    apply (mul_eq_zero.mp (show -d * y = 0 from ?_)).resolve_left (neg_ne_zero.mpr hd.ne')
    unfold x y at *
    linear_combination a * et - c * eu
  change x^2 + y^2 = b^2 at h
  rw [hy, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have hx : x ≠ 0 := fun he => by rw [he] at h; nlinarith
  rw [hy, zero_mul, sub_zero] at et eu
  have st := (mul_eq_zero.mp et).resolve_left hx
  have su := (mul_eq_zero.mp eu).resolve_left hx
  refine ⟨st, su, ?_, ?_, ?_⟩
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    nlinarith [sin_sq_add_cos_sq t]
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    nlinarith [sin_sq_add_cos_sq u]
  · unfold x at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩

theorem regular (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ns : ¬ Signed a b c d) (h : G a c d t u = b^2) :
    deriv (fun x => G a c d x u) t ≠ 0 ∨ deriv (G a c d t) u ≠ 0 := by
  by_contra! hzero
  obtain ⟨_,_,hi,hk,j,hj,e⟩ := straight ha hb hc hd h hzero.1 hzero.2
  exact ns ⟨_, _, _, hi, hj, hk, e⟩

private theorem angle {i : ℝ} (hi : i = 1 ∨ i = -1) :
    ∃ t : ℝ, cos t = i ∧ sin t = 0 := by
  rcases hi with rfl|rfl
  · exact ⟨0, cos_zero, sin_zero⟩
  · exact ⟨π, cos_pi, sin_pi⟩

theorem m1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ t u, G a c d t u = b^2 →
      let x := a*cos t - (d+c*cos u)
      let y := a*sin t - c*sin u
      (deriv (fun z => G a c d z u) t = 0 ↔ Parallel x y t) ∧
      (deriv (G a c d t) u = 0 ↔ Parallel x y u)) ∧
    ((∃ t u, G a c d t u = b^2 ∧ deriv (fun z => G a c d z u) t = 0 ∧
      deriv (G a c d t) u = 0) ↔ Signed a b c d) := by
  refine ⟨fun t u _ => partials ha hc d t u, ?_⟩
  constructor
  · rintro ⟨t,u,h,ht,hu⟩
    by_contra ns
    exact (regular ha hb hc hd ns h).elim (· ht) (· hu)
  · rintro ⟨i,j,k,hi,hj,hk,e⟩
    obtain ⟨t,ct,st⟩ := angle hi
    obtain ⟨u,cu,su⟩ := angle (i := -k) (by rcases hk with rfl|rfl <;> simp)
    refine ⟨t,u,?_,by simp [dt,st,su],by simp [du,st,su]⟩
    have ex : a*i - (d+c*(-k)) = -(j*b) := by linarith
    rw [G, ct, cu, st, su, ex]
    rcases hj with rfl|rfl <;> ring

noncomputable def hessian (a c d t u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun v => deriv (fun z => G a c d z u) v) t,
     deriv (fun v => deriv (fun z => G a c d z v) t) u;
     deriv (fun v => deriv (G a c d v) u) t,
     deriv (fun v => deriv (G a c d t) v) u]

set_option maxHeartbeats 600000 in
private theorem detStraight (a c d : ℝ) (st : sin t = 0) (su : sin u = 0) :
    (hessian a c d t u).det = 4*a*c*d*cos t*cos u*(a*cos t-c*cos u-d) := by
  have tt := (((hasDerivAt_sin t).const_mul (d+c*cos u)).sub
    ((hasDerivAt_cos t).const_mul (c*sin u))).const_mul (2*a)
  have tu := (((((hasDerivAt_cos u).const_mul c).const_add d).mul_const (sin t)).sub
    (((hasDerivAt_sin u).const_mul c).mul_const (cos t))).const_mul (2*a)
  have ut := (((((hasDerivAt_cos t).const_mul a).sub_const d).mul_const (sin u)).sub
    (((hasDerivAt_sin t).const_mul a).mul_const (cos u))).const_mul (2*c)
  have uu := (((hasDerivAt_sin u).const_mul (a*cos t-d)).sub
    ((hasDerivAt_cos u).const_mul (a*sin t))).const_mul (2*c)
  simp only [hessian, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dt, du]
  simp only [Pi.sub_apply] at tt tu ut uu
  rw [tt.deriv, tu.deriv, ut.deriv, uu.deriv, st, su]
  ring

/-- Count the positive signs in i*a + j*b + k*c - d = 0. -/
noncomputable def plus (i j k : ℝ) : ℕ :=
  (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 1 else 0)

private theorem classify {i j k v : ℝ} (hi : i = 1 ∨ i = -1)
    (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1) (hv : 0 < v) (hp : plus i j k ≠ 0) :
    v*i*j*k ≠ 0 ∧ (v*i*j*k < 0 ↔ plus i j k = 2) ∧
    (0 < v*i*j*k ↔ plus i j k = 1 ∨ plus i j k = 3) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    norm_num [plus, hv, hv.ne', not_lt.mpr hv.le]
  norm_num [plus] at hp

theorem m6 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : G a c d t u = b^2) (ht : deriv (fun z => G a c d z u) t = 0)
    (hu : deriv (G a c d t) u = 0) :
    let D := (hessian a c d t u).det
    sin t = 0 ∧ sin u = 0 ∧ D ≠ 0 ∧
    ∃ i j k : ℝ, (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧ (k = 1 ∨ k = -1) ∧
      i = cos t ∧ k = -cos u ∧ i*a + j*b + k*c = d ∧
      D = 4*a*b*c*d*i*j*k ∧ (D < 0 ↔ plus i j k = 2) ∧
      (0 < D ↔ plus i j k = 1 ∨ plus i j k = 3) := by
  intro D
  obtain ⟨st,su,hi,hk,j,hj,e⟩ := straight ha hb hc hd h ht hu
  have he : D = 4*a*b*c*d*cos t*j*(-cos u) := by
    unfold D
    rw [detStraight a c d st su]
    linear_combination 4*a*c*d*cos t*cos u * e
  have hp : plus (cos t) j (-cos u) ≠ 0 := by
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hk with hk|hk <;>
      rw [hi, hj, hk] at e ⊢ <;> norm_num [plus]
    linarith
  obtain ⟨hn,hn',hp'⟩ := classify hi hj hk (show 0 < 4*a*b*c*d by positivity) hp
  rw [he]
  exact ⟨st,su,hn,_,_,_,hi,hj,hk,rfl,rfl,e,rfl,hn',hp'⟩

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Derivatives
