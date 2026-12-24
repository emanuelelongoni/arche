import Arche.Lessons.VectorFields.Linking
import Arche.Lessons.Quaternions.Hopf
noncomputable section
open Set Real Quaternion
open scoped ContDiff
namespace Arche.Lessons.VectorFields.HopfFibres
open Squares Charts Linking
open Quaternions.Hopf (turn act fiber unitSq turnUnit Axis)

/-- The stereographic projection from `1`. -/
def stereo (x : ℍ) : V := ![x.imI/(1-x.re),x.imJ/(1-x.re),x.imK/(1-x.re)]

/-- The quaternion unit `i`; so `act q i = q i q̄` is the Hopf map and `turn i s = e^{is}`. -/
abbrev i : ℍ := Quaternions.Hopf.I

lemma axis : Axis i := by
  refine ⟨rfl,?_⟩
  rw [unitSq,normSq_def']; norm_num [Quaternions.Hopf.I]

lemma turn_add (s t : ℝ) : turn i (s+t) = turn i s*turn i t := by
  ext <;> simp [turn,Quaternions.Hopf.I,cos_add,sin_add] <;> ring

/-- The number `√(1+|w|²)` for `w = a + bi`. -/
def N (w : P) : ℝ := √(1+w.1^2+w.2^2)

lemma Nsq (w : P) : N w^2 = 1+w.1^2+w.2^2 := sq_sqrt (by positivity)
lemma Npos (w : P) : 0 < N w := sqrt_pos.mpr (by positivity)

/-- The point `(w+j)/√(1+|w|²)` for `w = a + bi`. -/
def pt (w : P) : ℍ := (N w)⁻¹ • (⟨w.1,w.2,1,0⟩ : ℍ)

/-- The denominator of the projected fibre. -/
def D (w : P) (s : ℝ) : ℝ := N w-(w.1*cos s-w.2*sin s)

lemma Dpos (w : P) (s : ℝ) : 0 < D w s := by
  have h : (w.1*cos s-w.2*sin s)^2 < N w^2 := by
    rw [Nsq]
    nlinarith [sq_nonneg (w.1*sin s+w.2*cos s),sin_sq_add_cos_sq s]
  exact sub_pos.mpr (lt_of_pow_lt_pow_left₀ 2 (Npos w).le h)

/-- The projection of the fibre of `w`. -/
def C (w : P) (s : ℝ) : V :=
  ![(w.1*sin s+w.2*cos s)/D w s,cos s/D w s,-sin s/D w s]

lemma pt_turn (w : P) (s : ℝ) : pt w*turn i s =
    ⟨(N w)⁻¹*(w.1*cos s-w.2*sin s),(N w)⁻¹*(w.1*sin s+w.2*cos s),(N w)⁻¹*cos s,-(N w)⁻¹*sin s⟩ := by
  ext <;> simp [pt,turn,Quaternions.Hopf.I] <;> ring

lemma project (w : P) (s : ℝ) : stereo (pt w*turn i s) = C w s := by
  have n := (Npos w).ne'
  have d := (Dpos w s).ne'
  have e : 1-(N w)⁻¹*(w.1*cos s-w.2*sin s) = (N w)⁻¹*D w s := by rw [D]; field_simp
  rw [pt_turn]
  ext k
  fin_cases k <;> simp only [stereo,C,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,Fin.mk_one,e] <;>
    field_simp

/-- top.intersections.hopf-invariant.proof, step 1, existence of `w` and `τ`. -/
lemma param {p : ℍ} (hp : ‖p‖ = 1) (h : act p i ≠ act 1 i) : ∃ w τ, p = pt w*turn i τ := by
  have u := (unitSq p).mp hp
  rw [normSq_def'] at u
  have pos : 0 < p.imJ^2+p.imK^2 := by
    by_contra! k
    have y : p.imJ = 0 := by nlinarith [sq_nonneg p.imJ,sq_nonneg p.imK]
    have z : p.imK = 0 := by nlinarith [sq_nonneg p.imJ,sq_nonneg p.imK]
    obtain ⟨t,a,b⟩ := Quaternions.Hopf.circle (x := p.re) (y := p.imI) (by rw [y,z] at u; linarith)
    refine h ((fiber hp (by simp)).mpr ⟨t,?_⟩)
    ext <;> simp [turn,Quaternions.Hopf.I,a,b,y,z]
  set r := √(p.imJ^2+p.imK^2) with hr
  have r2 : r^2 = p.imJ^2+p.imK^2 := sq_sqrt pos.le
  have r0 : 0 < r := sqrt_pos.mpr pos
  obtain ⟨t,a,b⟩ := Quaternions.Hopf.circle (x := p.imJ/r) (y := -p.imK/r) (by field_simp; linarith)
  -- w = z₁/z₂ with z₁ = p₀ + p₁i and z₂ = p₂ - p₃i
  let w : P := ((p.re*p.imJ-p.imI*p.imK)/r^2,(p.imI*p.imJ+p.re*p.imK)/r^2)
  have n : N w = r⁻¹ := by
    have : N w^2 = (r⁻¹)^2 := by
      rw [Nsq]
      simp only [w]
      field_simp
      linear_combination (r^2+p.imJ^2+p.imK^2-1)*r2+(p.imJ^2+p.imK^2)*u
    exact (pow_left_inj₀ (Npos w).le (inv_pos.mpr r0).le (by norm_num)).mp this
  refine ⟨w,t,?_⟩
  rw [pt_turn,n,a,b]
  ext <;> simp only [w] <;> field_simp
  · linear_combination p.re*r2
  · linear_combination p.imI*r2

/-- Points with the same `w` lie in the same fibre. -/
lemma same (w : P) (τ τ' : ℝ) : act (pt w*turn i τ) i = act (pt w*turn i τ') i := by
  have n := (Npos w).ne'
  have u : ‖pt w‖ = 1 := by
    rw [unitSq,normSq_def']
    simp [pt]
    field_simp
    linear_combination -Nsq w
  have l (t : ℝ) : ‖pt w*turn i t‖ = 1 := by rw [norm_mul,u,turnUnit axis,one_mul]
  refine (fiber (l τ) (l τ')).mpr ⟨τ-τ',?_⟩
  rw [mul_assoc,← turn_add]
  congr 2; ring

lemma smoothJoint : ContDiff ℝ ∞ fun x : P × ℝ => C x.1 x.2 := by
  have n : ContDiff ℝ ∞ fun x : P × ℝ => N x.1 := by
    refine ContDiff.sqrt (by fun_prop) fun x => ?_
    positivity
  have d : ContDiff ℝ ∞ fun x : P × ℝ => D x.1 x.2 := by
    unfold D
    fun_prop
  have d0 : ∀ x : P × ℝ, D x.1 x.2 ≠ 0 := fun x => (Dpos _ _).ne'
  refine contDiff_pi.mpr fun k => ?_
  fin_cases k
  · exact ContDiff.div (by fun_prop) d d0
  · exact ContDiff.div (by fun_prop) d d0
  · exact ContDiff.div (by fun_prop) d d0

seal C in
lemma smoothC (w : P) : ContDiff ℝ ∞ (C w) :=
  smoothJoint.comp (g := fun x : P × ℝ => C x.1 x.2) (contDiff_prodMk_right w)

seal C in
lemma derivJoint : Continuous fun x : P × ℝ => deriv (C x.1) x.2 := by
  have e (x : P × ℝ) : deriv (C x.1) x.2 = fderiv ℝ (fun x : P × ℝ => C x.1 x.2) x (0,1) := by
    have h := (smoothJoint.differentiable (by simp) x).hasFDerivAt
    exact (h.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv
  simp only [e]
  exact (smoothJoint.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Different points of the plane have disjoint fibres. -/
lemma apart {w w' : P} (h : w ≠ w') (s t : ℝ) : C w s ≠ C w' t := by
  intro e
  have d := Dpos w s
  have d' := Dpos w' t
  have e0 : (w.1*sin s+w.2*cos s)/D w s = (w'.1*sin t+w'.2*cos t)/D w' t := congrFun e 0
  have e1 : cos s/D w s = cos t/D w' t := congrFun e 1
  have e2 : -sin s/D w s = -sin t/D w' t := congrFun e 2
  rw [div_eq_div_iff d.ne' d'.ne'] at e0 e1 e2
  have dd : D w s = D w' t := by
    have : D w' t^2 = D w s^2 := by
      have a := sin_sq_add_cos_sq s
      have b := sin_sq_add_cos_sq t
      have c1 := congrArg (·^2) e1
      have c2 := congrArg (·^2) e2
      linear_combination c1+c2-D w' t^2*a+D w s^2*b
    exact ((pow_left_inj₀ d'.le d.le (by norm_num)).mp this).symm
  rw [dd] at e0 e1 e2
  have c : cos s = cos t := mul_right_cancel₀ d'.ne' e1
  have z : sin s = sin t := neg_injective (mul_right_cancel₀ d'.ne' e2)
  have m := mul_right_cancel₀ d'.ne' e0
  rw [c,z] at m
  have q (w : P) : 2*D w t*(w.1*cos t-w.2*sin t) = 1+(w.1*sin t+w.2*cos t)^2-D w t^2 := by
    have : N w = D w t+(w.1*cos t-w.2*sin t) := by rw [D]; ring
    have k := Nsq w
    rw [this] at k
    linear_combination k-(w.1^2+w.2^2)*sin_sq_add_cos_sq t
  have dd' : D w t = D w' t := by rw [← dd,D,D,c,z]
  have r : w.1*cos t-w.2*sin t = w'.1*cos t-w'.2*sin t := by
    have a := q w
    rw [dd',m,← q w'] at a
    exact mul_left_cancel₀ (by positivity) a
  have o := sin_sq_add_cos_sq t
  exact h (Prod.ext (by linear_combination cos t*r+sin t*m-(w.1-w'.1)*o)
    (by linear_combination cos t*m-sin t*r-(w.2-w'.2)*o))

lemma pair {w w' : P} (h : w ≠ w') : Curves (2*π) (2*π) (C w) (C w') where
  apos := two_pi_pos
  bpos := two_pi_pos
  smooth1 := (smoothC w).of_le (by simp)
  smooth2 := (smoothC w').of_le (by simp)
  period1 s := by simp [C,D]
  period2 s := by simp [C,D]
  disjoint := apart h

/-- Pairs of different points of `ℂ` are joined by the maps `w ↦ e^{uz}w + uβ`. -/
lemma move {w w' v v' : P} (h : w ≠ w') (k : v ≠ v') : ∃ a b : ℝ → P,
    Continuous a ∧ Continuous b ∧ (∀ u, a u ≠ b u) ∧ a 0 = w ∧ a 1 = v ∧ b 0 = w' ∧ b 1 = v' := by
  let cx (w : P) : ℂ := ⟨w.1,w.2⟩
  let re (z : ℂ) : P := (z.re,z.im)
  have rc (w : P) : re (cx w) = w := rfl
  have ne {w w' : P} (h : w ≠ w') : cx w-cx w' ≠ 0 := fun e => h (by
    rw [← rc w,← rc w',sub_eq_zero.mp e])
  obtain ⟨z,β,e1,e2⟩ : ∃ z β : ℂ, Complex.exp z*cx w+β = cx v ∧ Complex.exp z*cx w'+β = cx v' := by
    have α0 : (cx v-cx v')/(cx w-cx w') ≠ 0 := div_ne_zero (ne k) (ne h)
    have ea : (cx v-cx v')/(cx w-cx w')*(cx w-cx w') = cx v-cx v' := div_mul_cancel₀ _ (ne h)
    generalize (cx v-cx v')/(cx w-cx w') = α at α0 ea
    refine ⟨Complex.log α,cx v-α*cx w,?_,?_⟩ <;> rw [Complex.exp_log α0]
    · ring
    · linear_combination -ea
  have cp (w : P) : Continuous fun u : ℝ => re (Complex.exp (u*z)*cx w+u*β) := by
    generalize cx w = y
    have : Continuous fun u : ℝ => Complex.exp (u*z)*y+u*β := by fun_prop
    exact (Complex.continuous_re.comp this).prodMk (Complex.continuous_im.comp this)
  refine ⟨_,_,cp w,cp w',fun u e => ?_,?_,?_,?_,?_⟩
  · have : Complex.exp (u*z)*cx w+u*β = Complex.exp (u*z)*cx w'+u*β :=
      Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact ne h (sub_eq_zero.mpr (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_right_cancel this)))
  · simp [rc]
  · simp only [Complex.ofReal_one,one_mul,e1,rc]
  · simp [rc]
  · simp only [Complex.ofReal_one,one_mul,e2,rc]

seal C in
/-- top.intersections.hopf-invariant.proof, step 2. -/
lemma allPairs {w w' v v' : P} (h : w ≠ w') (k : v ≠ v') :
    lk (2*π) (2*π) (C w) (C w') = lk (2*π) (2*π) (C v) (C v') := by
  obtain ⟨a,b,ca,cb,dis,rfl,rfl,rfl,rfl⟩ := move h k
  have c {a : ℝ → P} (ca : Continuous a) : Continuous fun x : P => ((a x.1,x.2) : P × ℝ) :=
    (ca.comp continuous_fst).prodMk continuous_snd
  exact partb (γ := fun u => C (a u)) (δ := fun u => C (b u))
    (fun u _ => pair (dis u))
    (smoothJoint.continuous.comp (c ca)).continuousOn (derivJoint.comp (c ca)).continuousOn
    (smoothJoint.continuous.comp (c cb)).continuousOn (derivJoint.comp (c cb)).continuousOn
    0 (by simp) 1 (by simp)

/-- top.intersections.hopf-invariant.proof, step 3, for `w = a = cot φ` and `w' = 0`. -/
lemma special {a : ℝ} (ha : 0 < a) : lk (2*π) (2*π) (C (a,0)) (C (0,0)) = 1 := by
  have ne : ((a,0) : P) ≠ (0,0) := fun e => ha.ne' (congrArg Prod.fst e)
  have n2 : N (a,0)^2 = 1+a^2 := by simpa using Nsq (a,0)
  have n0 := Npos (a,0)
  have n1 : 1 < N (a,0) := by nlinarith
  have na : a < N (a,0) := by nlinarith
  have D0 (t : ℝ) : D (0,0) t = 1 := by simp [D,N]
  have Da (s : ℝ) : D (a,0) s = N (a,0)-a*cos s := by simp [D]
  -- the crossings
  have cr {p : P} (hp : p ∈ Cross (C (a,0)) (C (0,0))) :
      sin p.1 = 0 ∧ cos p.1 = -1 ∧ cos p.2 = -(N (a,0)+a)⁻¹ := by
    have e0 : (a*sin p.1+0*cos p.1)/D (a,0) p.1 = (0*sin p.2+0*cos p.2)/D (0,0) p.2 := congrArg Prod.fst hp
    have e1 : cos p.1/D (a,0) p.1 = cos p.2/D (0,0) p.2 := congrArg Prod.snd hp
    rw [D0] at e0 e1
    have z : sin p.1 = 0 := by
      have := (Dpos (a,0) p.1).ne'
      field_simp at e0
      simpa [ha.ne'] using e0
    have q : cos p.1 = 1 ∨ cos p.1 = -1 := sin_eq_zero_iff_cos_eq.mp z
    rw [Da] at e1
    rcases q with q | q
    · exfalso
      rw [q,div_one,mul_one] at e1
      have : 1 < 1/(N (a,0)-a) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      linarith [cos_le_one p.2]
    · refine ⟨z,q,?_⟩
      rw [q,div_one] at e1
      rw [← e1,show N (a,0)-a*(-1) = N (a,0)+a by ring,neg_div,one_div]
  have dC (s : ℝ) (z : sin s = 0) (q : cos s = -1) :
      pr (deriv (C (a,0)) s) = (-a/(N (a,0)+a),0) := by
    have d := (Dpos (a,0) s).ne'
    have hD : HasDerivAt (D (a,0)) (a*sin s) s := by
      have := (((hasDerivAt_cos s).const_mul a).sub ((hasDerivAt_sin s).const_mul 0)).const_sub (N (a,0))
      exact this.congr_deriv (by ring)
    have h := hasDerivAt_pi.mp ((smoothC (a,0)).differentiable (by simp) s).hasDerivAt
    have h0 := (((hasDerivAt_sin s).const_mul a).add ((hasDerivAt_cos s).const_mul 0)).div hD d
    have h1 := (hasDerivAt_cos s).div hD d
    refine Prod.ext ((h 0).unique (h0.congr_deriv ?_)) ((h 1).unique (h1.congr_deriv ?_))
    · rw [z,q]
      have e : D (a,0) s = N (a,0)+a := by rw [Da,q]; ring
      rw [e] at d ⊢
      field_simp
      ring
    · rw [z]; simp
  have d0 (t : ℝ) : pr (deriv (C (0,0)) t) = (0,-sin t) := by
    have h := hasDerivAt_pi.mp ((smoothC (0,0)).differentiable (by simp) t).hasDerivAt
    have e0 : (fun t => C (0,0) t 0) = fun _ => 0 := by ext t; simp [C]
    have e1 : (fun t => C (0,0) t 1) = cos := by ext t; simp [C,D0]
    have h0 := h 0
    have h1 := h 1
    rw [e0] at h0
    rw [e1] at h1
    exact Prod.ext (h0.unique (hasDerivAt_const t 0)) (h1.unique (hasDerivAt_cos t))
  have det {p : P} (hp : p ∈ Cross (C (a,0)) (C (0,0))) :
      det2 (pr (deriv (C (a,0)) p.1)) (pr (deriv (C (0,0)) p.2)) = a/(N (a,0)+a)*sin p.2 := by
    obtain ⟨z,q,_⟩ := cr hp
    rw [dC _ z q,d0,det2]
    ring
  let κ := (N (a,0)+a)⁻¹
  have κ0 : 0 < κ := by positivity
  have κ1 : κ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have gen : ∀ p ∈ Cross (C (a,0)) (C (0,0)),
      LinearIndependent ℝ ![pr (deriv (C (a,0)) p.1),pr (deriv (C (0,0)) p.2)] := by
    intro p hp
    rw [indep_iff,det hp]
    refine mul_ne_zero (by positivity) fun z => ?_
    have := sin_sq_add_cos_sq p.2
    rw [z,(cr hp).2.2] at this
    change 0^2+(-κ)^2 = 1 at this
    nlinarith
  let e : P := (π,arccos (-κ))
  have pp := pi_pos
  have ce : cos e.2 = -κ := cos_arccos (by linarith) (by linarith)
  have se : 0 < sin e.2 := by
    refine sin_pos_of_pos_of_lt_pi (arccos_pos.mpr (by linarith)) ((arccos_le_pi _).lt_of_ne fun k => ?_)
    have : cos e.2 = -1 := by rw [show e.2 = π from k,cos_pi]
    linarith
  have mem : e ∈ Cross (C (a,0)) (C (0,0)) := by
    refine Prod.ext ?_ ?_
    · change (a*sin π+0*cos π)/D (a,0) π = (0*sin e.2+0*cos e.2)/D (0,0) e.2
      simp
    · change cos π/D (a,0) π = cos e.2/D (0,0) e.2
      rw [ce,D0,Da,cos_pi]
      simp only [κ]
      ring_nf
  have third (p : P) : C (0,0) p.2 2 < C (a,0) p.1 2 ↔ sin p.1/D (a,0) p.1 < sin p.2 := by
    change -sin p.2/D (0,0) p.2 < -sin p.1/D (a,0) p.1 ↔ _
    rw [D0,div_one,neg_div,neg_lt_neg_iff]
  have up : C (0,0) e.2 2 < C (a,0) e.1 2 := by
    refine (third e).mpr ?_
    change sin π/_ < _
    rw [sin_pi,zero_div]
    exact se
  have one : Cross (C (a,0)) (C (0,0)) ∩ Above (C (a,0)) (C (0,0)) ∩ box (2*π) (2*π) = {e} := by
    ext p
    constructor
    · rintro ⟨⟨h,k⟩,⟨s0,s1⟩,t0,t1⟩
      obtain ⟨z,q,r⟩ := cr h
      have k := (third p).mp k
      rw [z,zero_div] at k
      have hs : p.1 = π := by
        have : cos (p.1-π) = 1 := by rw [cos_sub_pi,q,neg_neg]
        have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp this
        linarith
      have tp : p.2 ≤ π := by
        by_contra! l
        have := sin_nonneg_of_nonneg_of_le_pi (x := p.2-π) (by linarith) (by linarith)
        rw [sin_sub_pi] at this
        linarith
      refine Prod.ext hs ?_
      change p.2 = arccos (-κ)
      rw [← r,arccos_cos t0 tp]
    · rintro rfl
      exact ⟨⟨mem,up⟩,⟨pp.le,by change π < 2*π; linarith⟩,arccos_nonneg _,
        (arccos_le_pi _).trans_lt (by linarith)⟩
  rw [(partc (pair ne) gen).2.2,one,count,finsum_mem_singleton,sgn,ite_eq_left up,det mem,
    sign_pos (by positivity)]
  simp

seal C in
lemma smoothShift (w : P) (τ : ℝ) : ContDiff ℝ ∞ fun s => C w (s+τ) :=
  (smoothC w).comp (g := C w) (f := fun s => s+τ) (by fun_prop)

lemma not1 (w : P) (s : ℝ) : pt w*turn i s ≠ 1 := by
  intro c
  rw [pt_turn] at c
  have n := inv_ne_zero (Npos w).ne'
  have a : (N w)⁻¹*cos s = 0 := congrArg (fun x : ℍ => x.imJ) c
  have b : -(N w)⁻¹*sin s = 0 := congrArg (fun x : ℍ => x.imK) c
  have a := (mul_eq_zero.mp a).resolve_left n
  have b := (mul_eq_zero.mp b).resolve_left (neg_ne_zero.mpr n)
  have := sin_sq_add_cos_sq s
  rw [a,b] at this
  norm_num at this

/-- Reduction to `q = 1`. -/
lemma reduce {p p' q : ℍ} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hq : ‖q‖ = 1)
    (h : act p i ≠ act p' i) (k : act q i ≠ act p i) (k' : act q i ≠ act p' i) :
    ∃ w w' : P, ∃ τ τ' : ℝ, w ≠ w' ∧ (∀ s, q⁻¹*(p*turn i s) = pt w*turn i (s+τ)) ∧
      ∀ s, q⁻¹*(p'*turn i s) = pt w'*turn i (s+τ') := by
  have q0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have qi : ‖q⁻¹‖ = 1 := by rw [norm_inv,hq,inv_one]
  have back {x y : ℍ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (e : act (q⁻¹*x) i = act (q⁻¹*y) i) :
      act x i = act y i := by
    obtain ⟨t,ht⟩ := (fiber (by rw [norm_mul,qi,hx,one_mul]) (by rw [norm_mul,qi,hy,one_mul])).mp e
    refine (fiber hx hy).mpr ⟨t,?_⟩
    rw [mul_assoc] at ht
    exact mul_left_cancel₀ (inv_ne_zero q0) ht
  have away {x : ℍ} (hx : ‖x‖ = 1) (e : act q i ≠ act x i) : act (q⁻¹*x) i ≠ act 1 i := fun c =>
    e (back hx hq (by rw [inv_mul_cancel₀ q0]; exact c)).symm
  obtain ⟨w,τ,e⟩ := param (p := q⁻¹*p) (by rw [norm_mul,qi,hp,one_mul]) (away hp k)
  obtain ⟨w',τ',e'⟩ := param (p := q⁻¹*p') (by rw [norm_mul,qi,hp',one_mul]) (away hp' k')
  have ne : w ≠ w' := by
    rintro rfl
    exact h (back hp hp' (by rw [e,e']; exact same w τ τ'))
  have f (s : ℝ) : q⁻¹*(p*turn i s) = pt w*turn i (s+τ) := by
    rw [← mul_assoc,e,mul_assoc,← turn_add,add_comm]
  have f' (s : ℝ) : q⁻¹*(p'*turn i s) = pt w'*turn i (s+τ') := by
    rw [← mul_assoc,e',mul_assoc,← turn_add,add_comm]
  exact ⟨w,w',τ,τ',ne,f,f'⟩

seal C in
/-- top.intersections.hopf-invariant.proof. The curves `σ(q⁻¹ p e^{is})` and `σ(q⁻¹ p' e^{it})`. -/
theorem hopfInvariant (p p' q : ℍ) (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hq : ‖q‖ = 1)
    (h : act p i ≠ act p' i) (k : act q i ≠ act p i) (k' : act q i ≠ act p' i) :
    let γ := fun s : ℝ => stereo (q⁻¹*(p*turn i s))
    let δ := fun t : ℝ => stereo (q⁻¹*(p'*turn i t))
    (∀ s, q⁻¹*(p*turn i s) ≠ 1) ∧ (∀ t, q⁻¹*(p'*turn i t) ≠ 1) ∧
    ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ δ ∧
    Function.Periodic γ (2*π) ∧ Function.Periodic δ (2*π) ∧
    (∀ s t, γ s ≠ δ t) ∧ lk (2*π) (2*π) γ δ = 1 := by
  intro γ δ
  obtain ⟨w,w',τ,τ',ne,f,f'⟩ := reduce hp hp' hq h k k'
  have g : γ = fun s => C w (s+τ) := by ext1 s; simp only [γ,f,project]
  have g' : δ = fun s => C w' (s+τ') := by ext1 s; simp only [δ,f',project]
  have K := (pair ne).shift τ τ'
  refine ⟨fun s => by rw [f]; exact not1 _ _,fun s => by rw [f']; exact not1 _ _,?_,?_,?_,?_,?_,?_⟩
  · rw [g]; exact smoothShift w τ
  · rw [g']; exact smoothShift w' τ'
  · rw [g]; exact K.period1
  · rw [g']; exact K.period2
  · rw [g,g']; exact K.disjoint
  · rw [g,g',lk_shift (pair ne),allPairs ne (v := (1,0)) (v' := (0,0)) (by simp),special one_pos]

end Arche.Lessons.VectorFields.HopfFibres
