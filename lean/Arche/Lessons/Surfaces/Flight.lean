import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic
import Arche.Lessons.Surfaces.Clairaut

/-!
# The northernmost point of a flight

The sphere has the radius `R > 0` and the centre `0`. The flight starts at the latitude `p`,
`|p| < π/2`, and at any longitude `l`, in the direction `cos α • east + sin α • north`.
The great circle is the intersection of the sphere with the plane that is spanned by the starting
point and the direction.
-/

noncomputable section
open Real Set InnerProductGeometry
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.Flight

abbrev W := EuclideanSpace ℝ (Fin 3)

lemma ip (x y : W) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three]; ring

lemma nsq (x : W) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq,ip]; ring

/-- The unit vector at the latitude `p` and the longitude `l`. -/
def place (p l : ℝ) : W := !₂[cos p*cos l,cos p*sin l,sin p]
/-- The unit vectors to the east and to the north at this point. -/
def east (l : ℝ) : W := !₂[-sin l,cos l,0]
def north (p l : ℝ) : W := !₂[-sin p*cos l,-sin p*sin l,cos p]
/-- The direction that has the angle `α` with the direction to the east. -/
def direction (p l α : ℝ) : W := cos α • east l + sin α • north p l

/-- The great circle through `x` with the direction `b`. -/
def circle (R : ℝ) (x b : W) : Set W :=
  Metric.sphere 0 R ∩ (Submodule.span ℝ {x,b} : Submodule ℝ W)

/-- The latitude of a point of the sphere with the radius `R`. -/
def latitude (R : ℝ) (x : W) : ℝ := arcsin (x 2/R)

/-- The great circle, run through with constant speed. -/
def γ (R p l α t : ℝ) : W := R • (cos t • place p l + sin t • direction p l α)
def γ' (R p l α t : ℝ) : W := R • (-sin t • place p l + cos t • direction p l α)

/-- The direction to the east at a point `x`, with the distance from the axis as its length. -/
def around (x : W) : W := !₂[-x 1,x 0,0]

variable {R p l α : ℝ}

lemma unitPlace : ‖place p l‖ = 1 := by
  have h : ‖place p l‖^2 = 1 := by
    rw [nsq]; simp [place]
    linear_combination cos p^2*sin_sq_add_cos_sq l + sin_sq_add_cos_sq p
  nlinarith [norm_nonneg (place p l)]

/-- The data at the start: `direction` is a unit tangent vector of the sphere, it has the inner
products `cos α`, `sin α` with the unit vectors `east` and `north`, and the latitude is `p`. -/
theorem start (hR : 0 < R) (hp : |p| < π/2) :
    ‖direction p l α‖ = 1 ∧ ⟪place p l,direction p l α⟫ = 0 ∧
    ‖east l‖ = 1 ∧ ‖north p l‖ = 1 ∧ ⟪direction p l α,east l⟫ = cos α ∧
    ⟪direction p l α,north p l⟫ = sin α ∧ latitude R (R • place p l) = p := by
  have one {x : W} (h : ‖x‖^2 = 1) : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have a := sin_sq_add_cos_sq l
  have b := sin_sq_add_cos_sq p
  have c := sin_sq_add_cos_sq α
  refine ⟨one ?_,?_,one ?_,one ?_,?_,?_,?_⟩
  · rw [nsq]; simp [direction,east,north]
    linear_combination (cos α^2+sin α^2*sin p^2)*a + sin α^2*b + c
  · rw [ip]; simp [place,direction,east,north]
    linear_combination -(sin α*sin p*cos p)*a
  · rw [nsq]; simp [east]
  · rw [nsq]; simp [north]
    linear_combination sin p^2*a + b
  · rw [ip]; simp [direction,east,north]
    linear_combination cos α*a
  · rw [ip]; simp [direction,east,north]
    linear_combination sin α*sin p^2*a + sin α*b
  · have e : (R • place p l) 2/R = sin p := by simp [place]; field_simp
    rw [latitude,e,arcsin_sin (by linarith [(abs_lt.mp hp).1]) (abs_lt.mp hp).2.le]

lemma pyth (hp : |p| < π/2) (x y : ℝ) :
    ‖x • place p l + y • direction p l α‖^2 = x^2+y^2 := by
  obtain ⟨n,o,-⟩ := start (l := l) (α := α) one_pos hp
  rw [norm_add_sq_real,norm_smul,norm_smul,unitPlace,n,real_inner_smul_left,
    real_inner_smul_right,o]
  simp

lemma sphere (hR : 0 < R) (hp : |p| < π/2) (t : ℝ) : ‖γ R p l α t‖ = R := by
  have h := pyth (l := l) (α := α) hp (cos t) (sin t)
  have k : ‖cos t • place p l + sin t • direction p l α‖ = 1 := by
    nlinarith [norm_nonneg (cos t • place p l + sin t • direction p l α),sin_sq_add_cos_sq t]
  rw [γ,norm_smul,k,norm_of_nonneg hR.le,mul_one]

lemma speed (hR : 0 < R) (hp : |p| < π/2) (t : ℝ) : ‖γ' R p l α t‖ = R := by
  have h := pyth (l := l) (α := α) hp (-sin t) (cos t)
  have k : ‖-sin t • place p l + cos t • direction p l α‖ = 1 := by
    nlinarith [norm_nonneg (-sin t • place p l + cos t • direction p l α),sin_sq_add_cos_sq t]
  rw [γ',norm_smul,k,norm_of_nonneg hR.le,mul_one]

/-- The curve `γ` runs through the whole great circle. -/
theorem parametrisation (hR : 0 < R) (hp : |p| < π/2) :
    circle R (R • place p l) (direction p l α) = range (γ R p l α) := by
  ext x
  constructor
  · rintro ⟨n,m⟩
    obtain ⟨r,s,rfl⟩ := Submodule.mem_span_pair.mp m
    rw [mem_sphere_zero_iff_norm,smul_smul] at n
    have h := pyth (l := l) (α := α) hp (r*R) s
    rw [n] at h
    let z : ℂ := ⟨r*R,s⟩
    have nz : ‖z‖ = R := by
      rw [Complex.norm_def,Complex.normSq_mk,show r*R*(r*R)+s*s = R^2 by linarith,sqrt_sq hR.le]
    refine ⟨z.arg,?_⟩
    have c := Complex.norm_mul_cos_arg z
    have d := Complex.norm_mul_sin_arg z
    rw [nz] at c d
    rw [γ,smul_add,smul_smul,smul_smul,c,d,smul_smul]
  · rintro ⟨t,rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.mpr (sphere hR hp t),Submodule.mem_span_pair.mpr
      ⟨cos t,R*sin t,?_⟩⟩
    rw [γ,smul_add,smul_smul,smul_smul,smul_smul,mul_comm R (cos t)]

lemma velocity (t : ℝ) : HasDerivAt (γ R p l α) (γ' R p l α t) t :=
  (((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)).const_smul R

/-- Great circles are geodesics: the acceleration points to the centre. -/
theorem acceleration (t : ℝ) : HasDerivAt (γ' R p l α) (-γ R p l α t) t := by
  have h := (((hasDerivAt_sin t).neg.smul_const (place p l)).add
    ((hasDerivAt_cos t).smul_const (direction p l α))).const_smul R
  have e : -γ R p l α t = R • (-cos t • place p l + -sin t • direction p l α) := by
    rw [γ]; module
  exact e ▸ h

lemma coordinate {f : ℝ → W} {v : W} {t : ℝ} (h : HasDerivAt f v t) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

lemma axis (hR : 0 < R) {x : W} (hx : ‖x‖ = R) : ‖around x‖ = R*cos (latitude R x) := by
  have h := nsq x
  rw [hx] at h
  have e : 1-(x 2/R)^2 = ‖around x‖^2/R^2 := by
    rw [nsq]; simp [around]; field_simp; linarith
  rw [latitude,cos_arcsin,e,sqrt_div (sq_nonneg _),sqrt_sq (norm_nonneg _),sqrt_sq hR.le]
  field_simp

/-- Clairaut: the product of the cosine of the latitude and of the cosine of the angle with the
direction to the east is constant on the great circle. At a pole the first factor is `0`. -/
theorem product (hR : 0 < R) (hp : |p| < π/2) (t : ℝ) :
    cos (latitude R (γ R p l α t))*cos (angle (γ' R p l α t) (around (γ R p l α t))) =
      cos p*cos α := by
  let x (s : ℝ) := γ R p l α s 0
  let y (s : ℝ) := γ R p l α s 1
  have dx (s) : HasDerivAt x (γ' R p l α s 0) s := coordinate (velocity s) 0
  have dy (s) : HasDerivAt y (γ' R p l α s 1) s := coordinate (velocity s) 1
  have ex : deriv x = fun s => γ' R p l α s 0 := funext fun s => (dx s).deriv
  have ey : deriv y = fun s => γ' R p l α s 1 := funext fun s => (dy s).deriv
  have ddx (s) : HasDerivAt (deriv x) (-x s) s := by
    rw [ex]; exact coordinate (acceleration s) 0
  have ddy (s) : HasDerivAt (deriv y) (-y s) s := by
    rw [ey]; exact coordinate (acceleration s) 1
  have c : Clairaut.momentum x y t = Clairaut.momentum x y 0 :=
    Clairaut.conservation ordConnected_univ x y
      (fun s _ => (dx s).differentiableAt) (fun s _ => (dy s).differentiableAt)
      (fun s _ => (ddx s).differentiableAt) (fun s _ => (ddy s).differentiableAt)
      (fun s _ => by rw [(ddx s).deriv,(ddy s).deriv]; ring) (mem_univ t) (mem_univ 0)
  have m : Clairaut.momentum x y t = ⟪γ' R p l α t,around (γ R p l α t)⟫ := by
    rw [Clairaut.momentum,ex,ey,ip]; simp [around,x,y]; ring
  have i : Clairaut.momentum x y 0 = R^2*(cos p*cos α) := by
    rw [Clairaut.momentum,ex,ey]
    simp [x,y,γ,γ',place,direction,east,north]
    linear_combination R^2*cos p*cos α*sin_sq_add_cos_sq l
  rw [m,i,← cos_angle_mul_norm_mul_norm,speed hR hp,axis hR (sphere hR hp t)] at c
  have : R^2 ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination c

/-- A highest point exists, since the height is continuous and periodic. -/
lemma peak : ∃ t, ∀ s, γ R p l α s 2 ≤ γ R p l α t 2 := by
  have hp : 0 < 2*π := by positivity
  have co : Continuous fun s => γ R p l α s 2 :=
    continuous_iff_continuousAt.mpr fun s => (coordinate (velocity s) 2).continuousAt
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le) co.continuousOn
  refine ⟨t,fun s => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp s 0
  have e : γ R p l α (s - n • (2*π)) 2 ≤ γ R p l α t 2 :=
    ht (show s - n • (2*π) ∈ Icc 0 (2*π) from ⟨hn.1,by simpa using hn.2.le⟩)
  rwa [γ,cos_periodic.sub_zsmul_eq n,sin_periodic.sub_zsmul_eq n,← γ] at e

/-- If `cos α = 0`, the plane flies along a meridian and reaches the north pole. -/
lemma meridian (h : cos α = 0) : ∃ t, γ R p l α t 2 = R := by
  have s : sin α = 1 ∨ sin α = -1 := by
    apply sq_eq_one_iff.mp
    nlinarith [sin_sq_add_cos_sq α]
  rcases s with s|s
  · refine ⟨π/2-p,?_⟩
    simp [γ,place,direction,east,north,s,cos_pi_div_two_sub,sin_pi_div_two_sub]
    linear_combination R*sin_sq_add_cos_sq p
  · refine ⟨p-π/2,?_⟩
    simp [γ,place,direction,east,north,s,cos_sub_pi_div_two,sin_sub_pi_div_two]
    linear_combination R*sin_sq_add_cos_sq p

/-- At a highest point that is not a pole the direction is that of the circle of latitude. -/
lemma level (hR : 0 < R) (hp : |p| < π/2) {t : ℝ} (ht : ∀ s, γ R p l α s 2 ≤ γ R p l α t 2)
    (pole : cos (latitude R (γ R p l α t)) ≠ 0) :
    |cos (angle (γ' R p l α t) (around (γ R p l α t)))| = 1 := by
  set x := γ R p l α t with hx
  set v := γ' R p l α t with hv
  have z : v 2 = 0 :=
    (show IsLocalMax (fun s => γ R p l α s 2) t from .of_forall ht).hasDerivAt_eq_zero
      (coordinate (velocity t) 2)
  have tangent : ⟪x,v⟫ = 0 := by
    have d := (velocity (R := R) (p := p) (l := l) (α := α) t).norm_sq
    simp_rw [sphere hR hp] at d
    have := d.unique (hasDerivAt_const t (R^2))
    linarith
  rw [ip,z] at tangent
  have c := cos_angle_mul_norm_mul_norm v (around x)
  have key : ⟪v,around x⟫^2 = (‖v‖*‖around x‖)^2 := by
    rw [mul_pow,nsq,nsq,ip,z]; simp [around]
    linear_combination -(x 0*v 0+x 1*v 1)*tangent
  have ne : ‖v‖*‖around x‖ ≠ 0 := by
    rw [hv,speed hR hp,axis hR (sphere hR hp t)]
    exact mul_ne_zero hR.ne' (mul_ne_zero hR.ne' pole)
  rw [← c,mul_pow] at key
  have one := mul_right_cancel₀ (pow_ne_zero 2 ne) (key.trans (one_mul _).symm)
  rw [← sq_abs] at one
  nlinarith [abs_nonneg (cos (angle v (around x)))]

/-- x.geo.surfaces.flight.solution. The latitudes on the great circle have a greatest element
`φ`; it is not negative, and `cos φ = cos p * |cos α|`. -/
theorem highest (hR : 0 < R) (hp : |p| < π/2) :
    ∃ φ, IsGreatest (latitude R '' circle R (R • place p l) (direction p l α)) φ ∧
      0 ≤ φ ∧ cos φ = cos p*|cos α| := by
  obtain ⟨t,ht⟩ := peak (R := R) (p := p) (l := l) (α := α)
  refine ⟨latitude R (γ R p l α t),⟨⟨_,?_,rfl⟩,?_⟩,?_,?_⟩
  · rw [parametrisation hR hp]; exact ⟨t,rfl⟩
  · rw [parametrisation hR hp]
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact monotone_arcsin (div_le_div_of_nonneg_right (ht s) hR.le)
  · have h := ht (t+π)
    have e : γ R p l α (t+π) 2 = -γ R p l α t 2 := by simp [γ]; ring
    exact arcsin_nonneg.mpr (div_nonneg (by linarith) hR.le)
  · have cp : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)
    have cl : 0 ≤ cos (latitude R (γ R p l α t)) := cos_arcsin_nonneg _
    have c := product (l := l) (α := α) hR hp t
    by_cases h : cos α = 0
    · obtain ⟨s,hs⟩ := meridian (R := R) (p := p) (l := l) h
      have le : γ R p l α t 2 ≤ R := by
        have := nsq (γ R p l α t)
        rw [sphere hR hp] at this
        nlinarith [sq_nonneg (γ R p l α t 0),sq_nonneg (γ R p l α t 1)]
      have top : γ R p l α t 2 = R := le_antisymm le (hs.symm.le.trans (ht s))
      rw [latitude,top,div_self hR.ne',arcsin_one,h]
      simp
    · have pole : cos (latitude R (γ R p l α t)) ≠ 0 := by
        intro e
        rw [e,zero_mul] at c
        exact mul_ne_zero cp.ne' h c.symm
      have a := congrArg abs c
      rwa [abs_mul,abs_mul,level hR hp ht pole,mul_one,abs_of_nonneg cl,abs_of_pos cp] at a

/-- x.geo.surfaces.flight.solution. For `45°` and `45°` the highest latitude is `60°`. -/
theorem example45 (hR : 0 < R) :
    IsGreatest (latitude R '' circle R (R • place (π/4) l) (direction (π/4) l (π/4))) (π/3) := by
  obtain ⟨φ,g,h0,h⟩ := highest (R := R) (p := π/4) (l := l) (α := π/4) hR
    (by rw [abs_of_pos (by positivity)]; linarith [pi_pos])
  have top : φ ≤ π/2 := by
    obtain ⟨x,-,rfl⟩ := g.1
    exact arcsin_le_pi_div_two _
  have e : φ = π/3 := by
    apply strictAntiOn_cos.injOn ⟨h0,by linarith [pi_pos]⟩ ⟨by positivity,by linarith [pi_pos]⟩
    rw [h,cos_pi_div_three,cos_pi_div_four,abs_of_nonneg (by positivity)]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact e ▸ g

end Arche.Lessons.Surfaces.Flight
