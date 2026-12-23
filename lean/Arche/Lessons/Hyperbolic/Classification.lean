import Mathlib
import Arche.Lessons.Hyperbolic.Geodesics
import Arche.Lessons.Hyperbolic.Parallels
open Arche.Lessons.Hyperbolic.HalfPlane Arche.Lessons.Hyperbolic.Geodesics
open Arche.Lessons.Hyperbolic.Parallels
open UpperHalfPlane Set
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.Classification

section
variable (g : GL (Fin 2) ℝ) (hg : g.val.det = 1)
local notation "a" => g 0 0
local notation "b" => g 0 1
local notation "c" => g 1 0
local notation "d" => g 1 1

include hg in
lemma equations (z : ℍ) : g • z = z ↔
    c*(z.re^2-z.im^2)+(d-a)*z.re-b = 0 ∧ 2*c*z.re+(d-a) = 0 := by
  rw [gl_smul_eq_self_iff_quadratic (by rw [hg]; norm_num), Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.neg_re, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.sub_im, Complex.neg_im, Complex.zero_im, coe_re, coe_im]
  constructor
  · rintro ⟨hr,hi⟩
    refine ⟨by linarith, ?_⟩
    apply mul_right_cancel₀ z.im_pos.ne'
    linarith
  · rintro ⟨hr,hi⟩
    exact ⟨by linarith, by linear_combination z.im*hi⟩

include hg in
lemma disc : (d-a)^2+4*b*c = (a+d)^2-4 := by
  rw [Matrix.det_fin_two] at hg
  linarith

include hg in
lemma roots (hc : c ≠ 0) (z : ℍ) : g • z = z ↔
    2*c*z.re = a-d ∧ (2*c*z.im)^2 = 4-(a+d)^2 := by
  rw [equations g hg]
  have h := disc g hg
  constructor
  · rintro ⟨r,i⟩
    refine ⟨by linarith, ?_⟩
    linear_combination -4*c*r + (2*c*z.re+d-a)*i - h
  · rintro ⟨i,r⟩
    refine ⟨?_,by linarith⟩
    apply mul_left_cancel₀ (show 4*c ≠ 0 by positivity)
    linear_combination (2*c*z.re+d-a)*i - r - h

include hg in
/-- geo.hyperbolic.classification.proof (a). Select the positive imaginary root. -/
theorem elliptic (ht : |a+d| < 2) : ∃! z : ℍ, g • z = z := by
  have pos : 0 < 4-(a+d)^2 := by nlinarith [sq_abs (a+d),abs_nonneg (a+d)]
  have hc : c ≠ 0 := by
    intro h
    have e := disc g hg
    rw [h] at e
    nlinarith [sq_nonneg (d-a)]
  let x := (a-d)/(2*c)
  let y := √(4-(a+d)^2)/|2*c|
  have hy : 0 < y := by unfold y; positivity
  have hx : 2*c*x = a-d := mul_div_cancel₀ _ (by positivity)
  have he : (2*c*y)^2 = 4-(a+d)^2 := by
    unfold y
    rw [mul_pow,div_pow,sq_abs,Real.sq_sqrt pos.le]
    field_simp
  refine ⟨⟨⟨x,y⟩,hy⟩,(roots g hg hc _).mpr ⟨hx,he⟩,?_⟩
  intro w hw
  obtain ⟨u,v⟩ := (roots g hg hc w).mp hw
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact mul_left_cancel₀ (show 2*c ≠ 0 by positivity) (u.trans hx.symm)
  · change w.im = y
    rw [mul_pow] at v he
    have eq := mul_left_cancel₀ (show (2*c)^2 ≠ 0 by positivity) (v.trans he.symm)
    nlinarith [w.im_pos]

include hg in
/-- geo.hyperbolic.classification.proof (b), exclusion of interior roots. -/
theorem parabolic (ht : |a+d| = 2) (hp : g ≠ 1) (hm : g ≠ -1) (z : ℍ) :
    g • z ≠ z := by
  intro hz
  have t : (a+d)^2 = 4 := by rw [← sq_abs,ht]; norm_num
  have hc : c = 0 := by
    by_contra h
    have r := ((roots g hg h z).mp hz).2
    rw [t,sub_self] at r
    exact (pow_ne_zero 2 (mul_ne_zero (show 2*c ≠ 0 by positivity) z.im_pos.ne')) r
  obtain ⟨r,i⟩ := (equations g hg z).mp hz
  rw [hc] at r i
  have ed : d = a := by linarith
  rw [ed] at r t
  have eb : b = 0 := by linarith
  have alt : a = 1 ∨ a = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    linarith
  rcases alt with e|e
  · apply hp
    ext j k
    fin_cases j <;> fin_cases k <;> simp [ed,e,eb,hc]
  · apply hm
    ext j k
    fin_cases j <;> fin_cases k <;> simp [ed,e,eb,hc]

end
open Real

/-- Move a real root to infinity. The triangular coefficients give the
affine map directly, without choosing a sign for its matrix. -/
lemma triangular (g : SL(2, ℝ)) (ht : 2 ≤ |g 0 0+g 1 1|) :
    ∃ (h : SL(2, ℝ)) (u v t : ℝ), u*v = 1 ∧ u+v = g 0 0+g 1 1 ∧
      ∀ z : ℍ, (↑(h • g • z) : ℂ) = (u : ℂ)^2*↑(h • z)+t := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have det : a*d-b*c = 1 := by simpa only [Matrix.det_fin_two] using g.property
  have eq (z : ℍ) : (↑(g • z) : ℂ) * ((c : ℂ)*z+d) = (a : ℂ)*z+b :=
    (eq_div_iff (denom_ne_zero g z)).mp
      (coe_smul_of_det_pos (g := (g : GL (Fin 2) ℝ)) (by simp) z)
  by_cases hc : c = 0
  · rw [hc] at det
    have e : a*d = 1 := by linarith
    refine ⟨1,a,d,a*b,e,rfl,fun z => ?_⟩
    have p := eq z
    rw [hc] at p
    have q : (a : ℂ)*d = 1 := by exact_mod_cast e
    simp only [one_smul,Complex.ofReal_mul]
    push_cast at p
    linear_combination (a : ℂ)*p - (↑(g • z) : ℂ)*q
  have pos : 0 ≤ (a+d)^2-4 := by
    change 2 ≤ |a+d| at ht
    nlinarith [sq_abs (a+d)]
  let x := (a-d+√((a+d)^2-4))/(2*c)
  have ex : x*(2*c) = a-d+√((a+d)^2-4) := div_mul_cancel₀ _ (by positivity)
  have root : c*x^2+(d-a)*x-b = 0 := by
    have e := Real.sq_sqrt pos
    rw [show √((a+d)^2-4) = x*(2*c)-(a-d) by linarith] at e
    apply mul_left_cancel₀ (show 4*c ≠ 0 by positivity)
    linarith
  let h : SL(2, ℝ) := ⟨!![0,-1;1,-x],by simp⟩
  let u := c*x+d
  let v := a-c*x
  have uv : u*v = 1 := by unfold u v; linear_combination det - c*root
  have line (z : ℍ) : (↑(h • z) : ℂ)*((z : ℂ)-x) = -1 := by
    have ne : (z : ℂ)-x ≠ 0 := sub_ne_zero.mpr (by
      intro he
      have := congrArg Complex.im he
      simp at this
      exact z.im_pos.ne' this)
    apply (eq_div_iff ne).mp
    rw [coe_specialLinearGroup_apply]; simp [h,sub_eq_add_neg]
  refine ⟨h,u,v,-u*c,uv,by change u+v = a+d; unfold u v; ring,fun z => ?_⟩
  have N : (z : ℂ)-x ≠ 0 := by
    intro he
    have e := line z
    rw [he,mul_zero] at e
    norm_num at e
  have re : (c : ℂ)*x^2+(d-a)*x-b = 0 := by exact_mod_cast root
  have ve : (v : ℂ) = a-c*x := by simp [v]
  have ue : (u : ℂ) = c*x+d := by simp [u]
  have E : ((↑(g • z) : ℂ)-x)*((c : ℂ)*z+d) = (v : ℂ)*((z : ℂ)-x) := by
    rw [ve]
    linear_combination eq z - re
  have W : (↑(h • g • z) : ℂ) * ((z : ℂ)-x) = -(u : ℂ)*((c : ℂ)*z+d) := by
    have q : (u : ℂ)*v = 1 := by exact_mod_cast uv
    linear_combination (u : ℂ)*((c : ℂ)*z+d)*line (g • z) -
      (u : ℂ)*(↑(h • g • z) : ℂ)*E - (↑(h • g • z) : ℂ)*((z : ℂ)-x)*q
  apply mul_right_cancel₀ N
  push_cast
  rw [ue] at W ⊢
  linear_combination W - ((c : ℂ)*x+d)^2*line z

lemma actionDistance (g h : SL(2, ℝ)) (w : ℍ) :
    distance (h⁻¹ • w) (g • h⁻¹ • w) = distance w (h • g • h⁻¹ • w) := by
  simpa using (((invariance h).1.2 (h⁻¹ • w) (g • h⁻¹ • w)).2.symm)

/-- geo.hyperbolic.classification.proof (b), arbitrary small displacement. -/
theorem small (g : SL(2, ℝ)) (ht : |g 0 0+g 1 1| = 2) (ε : ℝ) (he : 0 < ε) :
    ∃ z : ℍ, distance z (g • z) < ε := by
  obtain ⟨h,u,v,t,p,q,f⟩ := triangular g ht.ge
  have s : (u+v)^2 = 4 := by rw [q,← sq_abs,ht]; norm_num
  have e : u = v := by nlinarith [sq_nonneg (u-v)]
  rw [← e] at p
  let y := (|t|+1)/√(cosh ε-1)
  have hc := one_lt_cosh.mpr he.ne'
  have hy : 0 < y := by unfold y; positivity
  let w := point 0 y hy
  let z := h⁻¹ • w
  have eq := f z
  rw [show (u : ℂ)^2 = 1 by exact_mod_cast (show u^2 = 1 by linarith),
    one_mul,show h • z = w from smul_inv_smul _ _] at eq
  have d := (formula w (h • g • z)).2.2
  rw [rhs,← coe_im (h • g • z),eq] at d
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,coe_im,
    sub_add_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] at d
  have a : y^2*(cosh ε-1) = (|t|+1)^2 := by
    unfold y
    rw [div_pow,Real.sq_sqrt (by linarith),div_mul_cancel₀ _ (by linarith)]
  refine ⟨z,?_⟩
  rw [actionDistance]
  apply lt_of_abs_lt
  apply lt_of_lt_of_eq _ (abs_of_pos he)
  apply cosh_lt_cosh.mp
  rw [d]
  change 1 + t^2/(2*y*y) < cosh ε
  field_simp
  nlinarith [sq_abs t,abs_nonneg t]

lemma dilation (g : SL(2, ℝ)) (ht : 2 < |g 0 0+g 1 1|) :
    ∃ (h : SL(2, ℝ)) (k : ℝ), 0 < k ∧ k ≠ 1 ∧
      2*cosh (|log k|/2) = |g 0 0+g 1 1| ∧
      ∀ z : ℍ, (↑(h • g • z) : ℂ) = (k : ℂ)*↑(h • z) := by
  obtain ⟨h,u,v,t,p,q,f⟩ := triangular g ht.le
  have un : u ≠ 0 := left_ne_zero_of_mul_eq_one p
  have trace : 2*cosh (|log (u^2)|/2) = |g 0 0+g 1 1| := by
    rw [← q,← sq_abs u,log_pow,Nat.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_abs,cosh_log (abs_pos.mpr un)]
    have e : v = u⁻¹ := eq_inv_of_mul_eq_one_right p
    rw [e,← abs_inv]
    rcases lt_or_gt_of_ne un with a|a
    · rw [abs_of_neg a,abs_of_neg (inv_neg''.mpr a),abs_of_neg (add_neg a (inv_neg''.mpr a))]
      ring
    · rw [abs_of_pos a,abs_of_pos (inv_pos.mpr a),abs_of_pos (add_pos a (inv_pos.mpr a))]
      ring
  have ne : u^2 ≠ 1 := by
    intro e
    rw [e,log_one,abs_zero,zero_div,cosh_zero] at trace
    linarith
  let x := t/(u^2-1)
  let j : SL(2, ℝ) := ⟨!![1,x;0,1],by simp⟩
  have shift (z : ℍ) : (↑(j • z) : ℂ) = z+x := by rw [coe_specialLinearGroup_apply]; simp [j]
  refine ⟨j*h,u^2,by positivity,ne,trace,fun z => ?_⟩
  rw [mul_smul,mul_smul,shift,shift,f]
  have ex : (x : ℂ)*(u^2-1) = t := by exact_mod_cast (show x*(u^2-1) = t from
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne))
  push_cast
  linear_combination -ex

lemma onlyAxis (m : Set ℍ) (hm : Line m) (k : ℝ) (pk : 0 < k) (nk : k ≠ 1)
    (stable : ∀ z ∈ m, ∃ w ∈ m, w.re = k*z.re ∧ w.im = k*z.im) :
    m = vert 0 := by
  have fix (x : ℝ) (e : k*x = x) : x = 0 :=
    (mul_eq_zero.mp (show (k-1)*x = 0 by linarith)).resolve_left (sub_ne_zero.mpr nk)
  rcases hm with ⟨x,rfl⟩|⟨c,r,pr,rfl⟩
  · obtain ⟨w,hw,e,_⟩ := stable (point x 1 one_pos) rfl
    change w.re = x at hw
    rw [fix x (e.symm.trans hw)]
  have scale (x y : ℝ) (py : 0 < y) (e : (x-c)^2+y^2 = r^2) :
      (k*x-c)^2+(k*y)^2 = r^2 := by
    obtain ⟨w,hw,u,v⟩ := stable (point x y py) e
    change (w.re-c)^2+w.im^2 = r^2 at hw
    rw [u,v] at hw
    exact hw
  -- Subtract k² times the circle equation. The remainder is affine in x,
  -- so its vanishing at two interior points also forces it at both ends.
  have ends (x : ℝ) (hx : (x-c)^2 = r^2) : (k*x-c)^2 = r^2 := by
    have a := scale c r pr (by ring)
    have b := scale (c+3*r/5) (4*r/5) (by positivity) (by ring)
    apply mul_left_cancel₀ pr.ne'
    linear_combination r*k^2*hx + r*a + 5/3*(x-c)*(b-a)
  have both (x : ℝ) (hx : (x-c)^2 = r^2) : x = 0 := by
    have e := ends _ (ends x hx)
    have e' := ends x hx
    have f (t : ℝ) (ht : (t-c)^2 = r^2) : t = c+r ∨ t = c-r := by
      have alt : t-c = r ∨ t-c = -r := by apply eq_or_eq_neg_of_sq_eq_sq; exact ht
      rcases alt with a|a <;> [left;right] <;> linarith
    have q : k*(k*x) = x := by
      rcases f x hx with a|a <;> rcases f _ e' with b|b <;> rcases f _ e with d|d <;>
        first | linarith | exact (show False by nlinarith [congrArg (k * ·) b,congrArg (k * ·) a]).elim
    apply fix
    apply mul_left_cancel₀ (show k+1 ≠ 0 by positivity)
    linarith
  have l := both (c-r) (by ring)
  have u := both (c+r) (by ring)
  exfalso; linarith

/-- geo.hyperbolic.classification.proof (c), the unique invariant line
and the exact minimum and strict off-axis displacement. -/
theorem hyperbolic (g : SL(2, ℝ)) (ht : 2 < |g 0 0+g 1 1|) :
    ∃ (m : Set ℍ) (L : ℝ), Line m ∧ (fun z : ℍ => g • z) '' m = m ∧
      (∀ n, Line n → (fun z : ℍ => g • z) '' n = n → n = m) ∧
      2*cosh (L/2) = |g 0 0+g 1 1| ∧
      ∀ z : ℍ, (z ∈ m → distance z (g • z) = L) ∧ (z ∉ m → L < distance z (g • z)) := by
  obtain ⟨h,k,pk,nk,tr,f⟩ := dilation g ht
  let m := (fun z : ℍ => h • z) ⁻¹' vert 0
  have re (z : ℍ) : (h • g • z).re = k*(h • z).re := by
    simpa using congrArg Complex.re (f z)
  have im (z : ℍ) : (h • g • z).im = k*(h • z).im := by
    simpa using congrArg Complex.im (f z)
  have mem (z : ℍ) : g • z ∈ m ↔ z ∈ m := by
    change (h • g • z).re = 0 ↔ (h • z).re = 0
    rw [re,mul_eq_zero,or_iff_right pk.ne']
  refine ⟨m,|log k|,changeLine h _ (.inl ⟨0,rfl⟩),?_,?_,tr,?_⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact (mem x).mpr hx
    · intro hz
      exact ⟨g⁻¹ • z,(mem _).mp (by simpa),smul_inv_smul _ _⟩
  · intro n hn en
    have eq := onlyAxis _ (changeLine h⁻¹ n hn) k pk nk (by
      intro z hz
      refine ⟨h • g • h⁻¹ • z,?_,?_,?_⟩
      · change h⁻¹ • (h • g • h⁻¹ • z) ∈ n
        rw [inv_smul_smul]
        exact en ▸ (show g • h⁻¹ • z ∈ (fun v : ℍ => g • v) '' n from ⟨_,hz,rfl⟩)
      · rw [re,smul_inv_smul]
      · rw [im,smul_inv_smul])
    unfold m
    rw [← eq]
    ext z; simp
  intro z
  have p := (h • z).im_pos
  have d := (formula (h • z) (h • g • z)).2.2
  rw [((invariance h).1.2 z (g • z)).2,rhs,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,coe_re,coe_re,coe_im,coe_im,re,im] at d
  change ((h • z).re = 0 → _) ∧ ((h • z).re ≠ 0 → _)
  constructor
  · intro a
    apply cosh_strictMonoOn.injOn (formula _ _).2.1 (abs_nonneg (log k))
    rw [d,a,cosh_abs,cosh_log pk]
    field_simp
    ring
  · intro a
    have e : cosh (log k) < cosh (distance z (g • z)) := by
      rw [d,cosh_log pk]
      field_simp
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr nk) a)]
    simpa [abs_of_nonneg (formula z (g • z)).2.1] using cosh_lt_cosh.mp e
