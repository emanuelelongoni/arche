import Mathlib
import Arche.Lessons.Hyperbolic.Geodesics
import Arche.Lessons.Hyperbolic.Parallels
open Arche.Lessons.Hyperbolic.HalfPlane Arche.Lessons.Hyperbolic.Geodesics
open Arche.Lessons.Hyperbolic.Parallels
open UpperHalfPlane Set
open UpperHalfPlane (I)
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.Laws
open Real

def up (x : ℝ) := axis (exp x) (exp_pos x)

lemma upIm (x : ℝ) : (up x).im = exp x := by simp [up,axis,UpperHalfPlane.im,-Complex.ofReal_exp]
lemma upRe (x : ℝ) : (up x).re = 0 := by simp [up,axis,UpperHalfPlane.re]

lemma place (C A : ℍ) : ∃ g : SL(2, ℝ), g • C = I ∧ g • A = up (distance C A) := by
  obtain ⟨g,u,v,h⟩ := ordered C A
  let y := (g • C).im
  let s := √y
  have py : 0 < y := im_pos _
  have ps : 0 < s := Real.sqrt_pos.mpr py
  have es : s^2 = y := Real.sq_sqrt py.le
  let k : SL(2, ℝ) := ⟨!![1/s,0;0,s],by simp [ps.ne']⟩
  have scale (z : ℍ) : (↑(k • z) : ℂ) = (z : ℂ)/y := by
    rw [coe_specialLinearGroup_apply]
    simp [k, ← es]
    ring
  refine ⟨k*g,?_,?_⟩
  · rw [mul_smul]
    apply UpperHalfPlane.ext
    rw [scale]
    apply Complex.ext
    · simp [Complex.div_ofReal_re,u]
    · rw [Complex.div_ofReal_im]
      change ((g • C : ℍ) : ℂ).im / y = 1
      exact div_self py.ne'
  · rw [mul_smul,← ((invariance g).1.2 C A).2,upright u v h,
      ← log_div (im_pos _).ne' py.ne']
    apply UpperHalfPlane.ext
    rw [scale]
    apply Complex.ext
    · simp [Complex.div_ofReal_re,v,up,axis]
    · rw [Complex.div_ofReal_im,coe_im,coe_im,upIm,exp_log (div_pos (im_pos _) py)]

lemma symmetry (A B : ℍ) : distance A B = distance B A := by
  apply cosh_strictMonoOn.injOn (formula A B).2.1 (formula B A).2.1
  rw [(formula A B).2.2,(formula B A).2.2]
  unfold rhs
  rw [norm_sub_rev]
  ring

/-- A direction relative to the upward ray is the unit derivative
of the rotation about i carrying that ray to the other ray. -/
def direction (g : SL(2, ℝ)) : ℂ := conj (denom g I) / denom g I

lemma components (g : SL(2, ℝ)) (h : g • I = I) :
    (g 1 1)^2+(g 1 0)^2 = 1 ∧ (direction g).re = (g 1 1)^2-(g 1 0)^2 ∧
    (direction g).im = -2*g 1 1*g 1 0 := by
  obtain ⟨a,b⟩ := (atI g).mp h
  have e := g.property
  rw [Matrix.det_fin_two,a,b] at e
  have s : (g 1 1)^2+(g 1 0)^2 = 1 := by linarith
  refine ⟨s,?_⟩
  change (conj ((g 1 0 : ℂ)*Complex.I+g 1 1)/((g 1 0 : ℂ)*Complex.I+g 1 1)).re = _ ∧
    (conj ((g 1 0 : ℂ)*Complex.I+g 1 1)/((g 1 0 : ℂ)*Complex.I+g 1 1)).im = _
  simp [Complex.div_re,Complex.div_im,Complex.normSq_apply,← pow_two,s]
  constructor <;> ring

lemma height (g : SL(2, ℝ)) (h : g • I = I) (a : ℝ) :
    1/(g • up a).im = cosh a - sinh a * (direction g).re := by
  obtain ⟨s,t,_⟩ := components g h
  have e : (g • up a).im = (up a).im / Complex.normSq (denom g (up a)) := by
    simpa using! im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) (up a)
  rw [e,one_div,inv_div,upIm,t,cosh_eq,sinh_eq,exp_neg]
  have den : Complex.normSq (denom g (up a)) = (g 1 1)^2+(g 1 0*exp a)^2 := by
    change Complex.normSq ((g 1 0 : ℂ)*(up a : ℂ)+g 1 1) = _
    simp [Complex.normSq_apply,upRe,upIm]
    ring
  rw [den]
  field_simp
  linear_combination (exp a ^ 2 + 1)*s

lemma polar (C A B : ℍ) : ∃ g k : SL(2, ℝ),
    g • C = I ∧ g • A = up (distance C A) ∧ k • I = I ∧
    g • B = k • up (distance B C) := by
  obtain ⟨g,h,i⟩ := place C A
  obtain ⟨f,j,l⟩ := place C B
  refine ⟨g,g*f⁻¹,h,i,?_,?_⟩
  · rw [mul_smul,← j,inv_smul_smul,h,j]
  · rw [symmetry B C,← l,mul_smul,inv_smul_smul]

lemma radial (A B C : ℍ) (g k : SL(2, ℝ)) (gc : g • C = I)
    (ga : g • A = up (distance C A)) (ki : k • I = I)
    (gb : g • B = k • up (distance B C)) :
    cosh (distance A B) = cosh (distance B C)*cosh (distance C A) -
      sinh (distance B C)*sinh (distance C A)*(direction k).re := by
  let a := distance B C
  let b := distance C A
  let Y := (g • B).im
  have py : 0 < Y := im_pos _
  have first : (g • B).re^2+Y^2+1 = 2*cosh a*Y := by
    have d := (formula (g • B) (g • C)).2.2
    rw [((invariance g).1.2 B C).2,gc] at d
    unfold rhs at d
    simp [Complex.sq_norm,Complex.normSq_apply] at d
    have p := (g • B).im_pos
    field_simp at d
    unfold Y a
    linarith
  have q : 1/Y = cosh a - sinh a*(direction k).re := by
    unfold Y; rw [gb]; exact height k ki a
  have d := (formula (g • A) (g • B)).2.2
  rw [((invariance g).1.2 A B).2,ga] at d
  unfold rhs at d
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    coe_re,coe_im,upRe,upIm] at d
  rw [d]
  change 1 + ((0-(g • B).re)*(0-(g • B).re)+(exp b-Y)*(exp b-Y))/(2*exp b*Y) =
    cosh a*cosh b - sinh a*sinh b*(direction k).re
  calc
    _ = exp (-b)*cosh a+sinh b*(1/Y) := by
      rw [sinh_eq,exp_neg]
      field_simp
      linarith
    _ = _ := by rw [q,cosh_eq b,sinh_eq b]; ring

def angle (A B C : ℍ) := arccos (direction (polar C A B).choose_spec.choose).re

lemma unitDir (g : SL(2, ℝ)) : ‖direction g‖ = 1 := by
  simp [direction]
  exact denom_ne_zero g I

/-- geo.hyperbolic.laws.proof (a), measuring the angle from the upward ray at C. -/
theorem cosine (A B C : ℍ) :
    cosh (distance A B) = cosh (distance B C)*cosh (distance C A) -
      sinh (distance B C)*sinh (distance C A)*cos (angle A B C) := by
  let k := (polar C A B).choose_spec.choose
  have bound := Complex.abs_re_le_norm (direction k)
  rw [unitDir,abs_le] at bound
  unfold angle
  rw [cos_arccos bound.1 bound.2]
  obtain ⟨a,b,c,d⟩ := (polar C A B).choose_spec.choose_spec
  exact radial _ _ _ _ _ a b c d

def Proper (A B C : ℍ) := ∀ g : SL(2, ℝ),
  ¬ ((g • A).re = 0 ∧ (g • B).re = 0 ∧ (g • C).re = 0)

lemma proper_of_noncollinear {A B C : ℍ}
    (h : ¬ ∃ m, Line m ∧ A ∈ m ∧ B ∈ m ∧ C ∈ m) : Proper A B C := by
  intro g e
  exact h ⟨_,changeLine g (vert 0) (.inl ⟨0,rfl⟩),e⟩

lemma cycle {A B C : ℍ} (h : Proper A B C) : Proper B C A :=
  fun g ⟨a,b,c⟩ => h g ⟨c,a,b⟩

lemma positiveSide {A B C : ℍ} (h : Proper A B C) : 0 < distance A B := by
  obtain ⟨g,i,j,_⟩ := ordered B C
  have p := formula A B
  apply p.2.1.lt_of_ne
  intro e
  have d := p.2.2
  rw [← e,cosh_zero,rhs] at d
  have a := A.im_pos
  have b := B.im_pos
  have n : ‖(A : ℂ)-B‖^2 = 0 := by field_simp at d; linarith
  have eq : A = B := UpperHalfPlane.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp n)))
  exact h g ⟨eq.symm ▸ i,i,j⟩

lemma positiveAngle {A B C : ℍ} (h : Proper A B C) : 0 < sin (angle A B C) := by
  let g := (polar C A B).choose
  let k := (polar C A B).choose_spec.choose
  obtain ⟨gc,ga,ki,gb⟩ := (polar C A B).choose_spec.choose_spec
  have n := Complex.sq_norm (direction k)
  rw [unitDir,Complex.normSq_apply] at n
  have ne : (direction k).im ≠ 0 := by
    intro he
    have e := (components k ki).2.2
    rw [he] at e
    have prod : k 1 1*k 1 0 = 0 := by linarith
    obtain ⟨r,s⟩ := (atI k).mp ki
    apply h g
    refine ⟨ga ▸ upRe _,?_,gc ▸ (show I.re = 0 from rfl)⟩
    change g • B = k • up (distance B C) at gb
    rw [gb]
    apply realZero
    rw [upRe,r,s]
    rcases mul_eq_zero.mp prod with a|a <;> rw [a] <;> ring
  change 0 < sin (arccos (direction k).re)
  rw [sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero ne])

def D (x y z : ℝ) := 1-x^2-y^2-z^2+2*x*y*z

lemma determinant (A B C : ℍ) :
    (sin (angle A B C)*sinh (distance B C)*sinh (distance C A))^2 =
    D (cosh (distance B C)) (cosh (distance C A)) (cosh (distance A B)) := by
  rw [cosine A B C]
  unfold D
  generalize distance B C = a
  generalize distance C A = b
  generalize angle A B C = t
  rw [mul_pow,mul_pow, show sin t^2 = 1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  linear_combination sinh b^2*(sinh_sq a) +
    (cosh a^2-1)*(sinh_sq b)

/-- geo.hyperbolic.laws.proof (b), cyclic equality via the symmetric determinant. -/
theorem sines {A B C : ℍ} (h : Proper A B C) :
    sinh (distance A B)/sin (angle A B C) =
      sinh (distance B C)/sin (angle B C A) := by
  have i := positiveAngle h
  have j := positiveAngle (cycle h)
  have a := sinh_pos_iff.mpr (positiveSide h)
  have b := sinh_pos_iff.mpr (positiveSide (cycle h))
  have c := sinh_pos_iff.mpr (positiveSide (cycle (cycle h)))
  have e := determinant A B C
  have f := determinant B C A
  unfold D at e f
  have t : sin (angle A B C)*sinh (distance B C)*sinh (distance C A) =
      sin (angle B C A)*sinh (distance C A)*sinh (distance A B) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [e,f]; ring
  rw [div_eq_div_iff i.ne' j.ne']
  apply mul_right_cancel₀ c.ne'
  linarith

/-- geo.hyperbolic.laws.proof (c), dividing the two determinant expressions. -/
theorem second {A B C : ℍ} (h : Proper A B C) :
    cos (angle A B C) = -cos (angle B C A)*cos (angle C A B) +
      sin (angle B C A)*sin (angle C A B)*cosh (distance A B) := by
  have i := positiveAngle h
  have j := positiveAngle (cycle h)
  have k := positiveAngle (cycle (cycle h))
  have u := (div_eq_div_iff i.ne' j.ne').mp (sines h)
  have v := (div_eq_div_iff k.ne' i.ne').mp (sines (cycle (cycle h)))
  have p := cosine A B C
  have q := cosine B C A
  have r := cosine C A B
  have det := determinant A B C
  have a := sinh_pos_iff.mpr (positiveSide (cycle h))
  have b := sinh_pos_iff.mpr (positiveSide (cycle (cycle h)))
  have c := sinh_pos_iff.mpr (positiveSide h)
  generalize distance B C = x at *
  generalize distance C A = y at *
  generalize distance A B = z at *
  generalize angle B C A = α at *
  generalize angle C A B = β at *
  generalize angle A B C = γ at *
  have product : sin α*sin β*(sinh z^2*sinh x*sinh y) = D (cosh x) (cosh y) (cosh z) := by
    rw [← det]
    linear_combination sinh z*sin β*sinh x*sinh y*u - sin γ*sinh x^2*sinh y*v
  have sum : (cos γ+cos α*cos β)*(sinh z^2*sinh x*sinh y) =
      cosh z*D (cosh x) (cosh y) (cosh z) := by
    calc
      _ = (cosh x*cosh y-cosh z)*sinh z^2 +
          (cosh y*cosh z-cosh x)*(cosh z*cosh x-cosh y) := by
        linear_combination sinh z^2*p + (sinh z*sinh x*cos β)*q + (cosh y*cosh z-cosh x)*r
      _ = _ := by rw [sinh_sq]; unfold D; ring
  apply mul_right_cancel₀ (show sinh z^2*sinh x*sinh y ≠ 0 by positivity)
  linear_combination sum - cosh z*product

lemma side {A B C X Y Z : ℍ} (h : Proper A B C) (h' : Proper X Y Z)
    (i : angle A B C = angle X Y Z) (j : angle B C A = angle Y Z X)
    (k : angle C A B = angle Z X Y) : distance A B = distance X Y := by
  have e := second h
  rw [i,j,k,second h'] at e
  apply cosh_strictMonoOn.injOn (formula A B).2.1 (formula X Y).2.1
  apply mul_left_cancel₀ (mul_ne_zero (positiveAngle (cycle h')).ne'
    (positiveAngle (cycle (cycle h'))).ne')
  linarith

lemma coordinates (z : ℍ) (x : ℝ) :
    z.re^2+z.im^2+exp x^2 = 2*exp x*z.im*cosh (distance (up x) z) := by
  rw [(formula _ _).2.2,rhs]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    coe_re,coe_im,upRe,upIm]
  have p := z.im_pos
  field_simp
  ring

lemma uniqueThird (u v : ℍ) (b : ℝ) (hb : 0 < b)
    (h : distance I u = distance I v) (j : distance (up b) u = distance (up b) v) :
    u = v ∨ J • u = v := by
  have x := coordinates u 0
  have y := coordinates v 0
  have e : up 0 = I := UpperHalfPlane.ext (by simp [up,axis])
  rw [e,exp_zero,h] at x
  rw [e,exp_zero] at y
  have s := coordinates u b
  have t := coordinates v b
  rw [j] at s
  have he : 1 < exp b := one_lt_exp_iff.mpr hb
  have im : u.im = v.im := by
    apply mul_right_cancel₀ (show exp b^2-1 ≠ 0 by nlinarith)
    linear_combination v.im*x - u.im*y - v.im*s + u.im*t
  rw [im] at x
  rcases (show u.re = v.re ∨ u.re = -v.re by apply eq_or_eq_neg_of_sq_eq_sq; linarith) with a|a
  · exact Or.inl (UpperHalfPlane.ext (Complex.ext a im))
  · right
    apply UpperHalfPlane.ext
    rw [coe_J_smul]
    apply Complex.ext <;> simp [a,im]

/-- geo.hyperbolic.laws.proof, step 4. Match the first two vertices,
then reflect in their axis if the third point is on the other side. -/
theorem congruent {A B C X Y Z : ℍ} (h : Proper A B C) (h' : Proper X Y Z)
    (i : angle A B C = angle X Y Z) (j : angle B C A = angle Y Z X)
    (k : angle C A B = angle Z X Y) :
    ∃ F : ℍ → ℍ, Preserves F ∧ F A = X ∧ F B = Y ∧ F C = Z := by
  have a := side h h' i j k
  have b := side (cycle h) (cycle h') j k i
  have c := side (cycle (cycle h)) (cycle (cycle h')) k i j
  obtain ⟨g,gc,ga⟩ := place C A
  obtain ⟨f,fz,fx⟩ := place Z X
  rw [c] at ga
  have d := (invariance g).1.2
  have e := (invariance f).1.2
  have p : distance I (g • B) = distance I (f • Y) := by
    calc
      _ = distance C B := by rw [← gc,(d C B).2]
      _ = _ := by rw [← fz,(e Z Y).2,symmetry C B,symmetry Z Y,b]
  have q : distance (up (distance Z X)) (g • B) = distance (up (distance Z X)) (f • Y) := by
    calc
      _ = distance A B := by rw [← ga,(d A B).2]
      _ = _ := by rw [a,← fx,(e X Y).2]
  rcases uniqueThird _ _ _ (positiveSide (cycle (cycle h'))) p q with r|r
  · refine ⟨fun z => (f⁻¹*g) • z,(invariance _).1,?_,?_,?_⟩ <;>
      dsimp only <;> rw [mul_smul,inv_smul_eq_iff] <;> first | exact ga.trans fx.symm | exact r | exact gc.trans fz.symm
  · have fix (x : ℝ) : J • up x = up x := by
      apply UpperHalfPlane.ext
      rw [coe_J_smul]
      apply Complex.ext <;> simp [upRe]
    have fi : J • I = I := UpperHalfPlane.ext (by simp [coe_J_smul])
    refine ⟨fun z => f⁻¹ • J • g • z,?_,?_,?_,?_⟩
    · refine ⟨(invariance f⁻¹).1.1.comp ((invariance g).2.1.comp (invariance g).1.1),?_⟩
      intro z w
      obtain ⟨l,m⟩ := (invariance f⁻¹).1.2 (J • g • z) (J • g • w)
      obtain ⟨n,o⟩ := (invariance g).2.2 (g • z) (g • w)
      exact ⟨fun t => (l t).trans ((n t).trans ((d z w).1 t)),m.trans (o.trans (d z w).2)⟩
    · rw [inv_smul_eq_iff,ga,fx,fix]
    · exact inv_smul_eq_iff.mpr r
    · rw [inv_smul_eq_iff,gc,fz,fi]

open Filter Topology

lemma scaled {x t : ℕ → ℝ} {a : ℝ} (p : ∀ n, 0 < x n)
    (ht : Tendsto t atTop (𝓝 0)) (pt : ∀ n, 0 < t n)
    (h : Tendsto (fun n => x n/t n) atTop (𝓝 a)) :
    Tendsto (fun n => sinh (x n)/t n) atTop (𝓝 a) ∧
    Tendsto (fun n => cosh (x n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (cosh (x n)-1)/t n^2) atTop (𝓝 (a^2/2)) := by
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa [fun n => div_mul_cancel₀ (x n) (pt n).ne'] using h.mul ht
  have u := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := ({0} : Set ℝ)ᶜ) x hx (Eventually.of_forall fun n => (p n).ne')
  have s : Tendsto (fun n => sinh (x n)/t n) atTop (𝓝 a) := by
    have d := ((Real.hasDerivAt_sinh 0).tendsto_slope.comp u).mul h
    rw [cosh_zero,one_mul] at d
    apply d.congr'
    filter_upwards with n
    simp [Function.comp,slope_def_field]
    have := p n
    field_simp
  have c : Tendsto (fun n => cosh (x n)) atTop (𝓝 1) := by
    simpa only [cosh_zero] using! Real.continuous_cosh.continuousAt.tendsto.comp hx
  refine ⟨s,c,?_⟩
  have d := (s.pow 2).div (c.add_const 1) (by norm_num)
  norm_num at d
  apply d.congr'
  filter_upwards with n
  simp only [Pi.div_apply,div_pow,sinh_sq]
  have := cosh_pos (x n)
  have := pt n
  field_simp
  ring

/-- geo.hyperbolic.laws.proof, small triangles. In the limit under a
common shrinking length scale the rescaled sides obey the Euclidean law. -/
theorem smallTriangles (A B C : ℕ → ℍ) (h : ∀ n, Proper (A n) (B n) (C n))
    (t : ℕ → ℝ) (pt : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (a b c γ : ℝ)
    (ha : Tendsto (fun n => distance (B n) (C n)/t n) atTop (𝓝 a))
    (hb : Tendsto (fun n => distance (C n) (A n)/t n) atTop (𝓝 b))
    (hc : Tendsto (fun n => distance (A n) (B n)/t n) atTop (𝓝 c))
    (hg : Tendsto (fun n => angle (A n) (B n) (C n)) atTop (𝓝 γ)) :
    c^2 = a^2+b^2-2*a*b*cos γ := by
  obtain ⟨s,_,u⟩ := scaled (fun n => positiveSide (cycle (h n))) ht pt ha
  obtain ⟨r,y,v⟩ := scaled (fun n => positiveSide (cycle (cycle (h n)))) ht pt hb
  obtain ⟨_,_,w⟩ := scaled (fun n => positiveSide (h n)) ht pt hc
  have d := ((u.mul y).add v).sub ((s.mul r).mul (Real.continuous_cos.continuousAt.tendsto.comp hg))
  have e : c^2/2 = a^2/2*1+b^2/2-a*b*cos γ := by
    apply tendsto_nhds_unique w
    apply d.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [cosine (A n) (B n) (C n)]
    ring
  linarith
