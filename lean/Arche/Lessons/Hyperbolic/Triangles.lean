import Mathlib
import Arche.Lessons.Hyperbolic.Laws

open Arche.Lessons.Hyperbolic.HalfPlane Arche.Lessons.Hyperbolic.Geodesics
open Arche.Lessons.Hyperbolic.Parallels
open UpperHalfPlane Set
open UpperHalfPlane (I)
open scoped MatrixGroups ComplexConjugate Pointwise
noncomputable section
namespace Arche.Lessons.Hyperbolic.Triangles

/-! Hyperbolic triangles given by their corners alone, in `ℍ` or ideal. -/

/-- A corner is a point of `ℍ` or an ideal point: on the real axis or at infinity. -/
inductive Corner
  | pt (z : ℍ)
  | real (x : ℝ)
  | infinity

open Corner

/-- The corner lies on the vertical line over `c`, or is one of its two ideal ends. -/
def OnVert (c : ℝ) : Corner → Prop
  | pt z => z ∈ vert c
  | real x => x = c
  | infinity => True

/-- The corner lies on the half circle about `c`, or is one of its two ideal ends. -/
def OnCirc (c r : ℝ) : Corner → Prop
  | pt z => z ∈ circ c r
  | real x => (x-c)^2 = r^2
  | infinity => False

/-- One hyperbolic line has the three corners as points or ideal ends. -/
def Collinear (P Q R : Corner) : Prop :=
  (∃ c, OnVert c P ∧ OnVert c Q ∧ OnVert c R) ∨
  ∃ c r, 0 < r ∧ OnCirc c r P ∧ OnCirc c r Q ∧ OnCirc c r R

lemma collinear_inner (A B C : ℍ) : Collinear (pt A) (pt B) (pt C) ↔
    ∃ m, Line m ∧ A ∈ m ∧ B ∈ m ∧ C ∈ m := by
  constructor
  · rintro (⟨c,h⟩|⟨c,r,hr,h⟩)
    · exact ⟨vert c,.inl ⟨c,rfl⟩,h⟩
    · exact ⟨circ c r,.inr ⟨c,r,hr,rfl⟩,h⟩
  · rintro ⟨_,⟨c,rfl⟩|⟨c,r,hr,rfl⟩,h⟩
    · exact .inl ⟨c,h⟩
    · exact .inr ⟨c,r,hr,h⟩

/-! Homogeneous coordinates `(|z|², Re z, 1)`, and `(1, 0, 0)` at infinity. -/

def q0 : Corner → ℝ
  | pt z => z.re^2+z.im^2
  | real x => x^2
  | infinity => 1
def q1 : Corner → ℝ
  | pt z => z.re
  | real x => x
  | infinity => 0
def q2 : Corner → ℝ
  | pt _ => 1
  | real _ => 1
  | infinity => 0

/-- For fixed `P ≠ Q` the equation `det P Q R = 0` is that of the line through `P` and `Q`
(see `side_line`), and the sign of `det P Q R` tells the side of this line. -/
def det (P Q R : Corner) : ℝ :=
  q0 P*(q1 Q*q2 R-q2 Q*q1 R) - q1 P*(q0 Q*q2 R-q2 Q*q0 R) + q2 P*(q0 Q*q1 R-q1 Q*q0 R)

lemma det_rot (P Q R : Corner) : det Q R P = det P Q R := by unfold det; ring
lemma det_swap (P Q R : Corner) : det Q P R = -det P Q R := by unfold det; ring

lemma onVert_iff (c : ℝ) (P : Corner) : OnVert c P ↔ q1 P = c*q2 P := by
  cases P <;> simp [OnVert,q1,q2,vert]

lemma onCirc_iff (c r : ℝ) (P : Corner) :
    OnCirc c r P ↔ q0 P-2*c*q1 P+(c^2-r^2)*q2 P = 0 := by
  cases P with
  | pt z =>
    change (z.re-c)^2+z.im^2 = r^2 ↔ z.re^2+z.im^2-2*c*z.re+(c^2-r^2)*1 = 0
    constructor <;> intro h <;> linarith
  | real x =>
    change (x-c)^2 = r^2 ↔ x^2-2*c*x+(c^2-r^2)*1 = 0
    constructor <;> intro h <;> linarith
  | infinity => simp [OnCirc,q0,q1,q2]

lemma cone (P : Corner) : (q2 P = 1 ∧ q1 P^2 ≤ q0 P) ∨ P = infinity := by
  cases P with
  | pt z => exact .inl ⟨rfl,by change z.re^2 ≤ z.re^2+z.im^2; nlinarith [sq_nonneg z.im]⟩
  | real x => exact .inl ⟨rfl,le_rfl⟩
  | infinity => exact .inr rfl

lemma corner_ext {P Q : Corner} (hP : q2 P = 1) (hQ : q2 Q = 1) (h : q1 P = q1 Q)
    (h' : q0 P = q0 Q) : P = Q := by
  cases P with
  | infinity => simp [q2] at hP
  | pt z =>
    cases Q with
    | infinity => simp [q2] at hQ
    | pt w =>
      change z.re = w.re at h
      change z.re^2+z.im^2 = w.re^2+w.im^2 at h'
      have : z.im = w.im := by
        apply (sq_eq_sq₀ z.im_pos.le w.im_pos.le).mp
        rw [h] at h'; linarith
      exact congrArg pt (UpperHalfPlane.ext (Complex.ext h this))
    | real x =>
      change z.re = x at h
      change z.re^2+z.im^2 = x^2 at h'
      rw [h] at h'
      have := z.im_pos
      nlinarith
  | real x =>
    cases Q with
    | infinity => simp [q2] at hQ
    | pt w =>
      change x = w.re at h
      change x^2 = w.re^2+w.im^2 at h'
      rw [h] at h'
      have := w.im_pos
      nlinarith
    | real y => exact congrArg real h

/-- Through two corners with different real parts there is one half circle. -/
lemma circle_through {P Q : Corner} (hP : q2 P = 1) (hQ : q2 Q = 1) (cP : q1 P^2 ≤ q0 P)
    (cQ : q1 Q^2 ≤ q0 Q) (h : q1 P ≠ q1 Q) :
    ∃ w : ℍ, OnCirc w.re w.im P ∧ OnCirc w.re w.im Q ∧
      ∀ R, det P Q R = (q1 P-q1 Q)*(q0 R-2*w.re*q1 R+(w.re^2-w.im^2)*q2 R) := by
  let c := (q0 P-q0 Q)/(2*(q1 P-q1 Q))
  have hc : c*(2*(q1 P-q1 Q)) = q0 P-q0 Q :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))
  let s := c^2-2*c*q1 P+q0 P
  have hs : 0 < s := by
    have p1 : (q1 P-c)^2 ≤ s := by unfold s; nlinarith
    have p2 : (q1 Q-c)^2 ≤ s := by unfold s; nlinarith
    rcases eq_or_ne (q1 P) c with e|e
    · have : q1 Q - c ≠ 0 := fun f => h (e.trans (by linarith))
      exact (by positivity : 0 < (q1 Q-c)^2).trans_le p2
    · exact (sq_pos_of_ne_zero (sub_ne_zero.mpr e)).trans_le p1
  have es : √s^2 = s := Real.sq_sqrt hs.le
  let w : ℍ := ⟨⟨c,√s⟩,Real.sqrt_pos.mpr hs⟩
  have re : w.re = c := rfl
  have im : w.im = √s := rfl
  refine ⟨w,?_,?_,fun R => ?_⟩
  · rw [onCirc_iff,re,im,es,hP]; unfold s; ring
  · rw [onCirc_iff,re,im,es,hQ]; unfold s; linarith
  · rw [re,im,es]; unfold s det; rw [hP,hQ]
    linear_combination (q1 R - q1 P*q2 R)*hc

/-- The line through two different corners, and its equation. -/
lemma side_line {P Q : Corner} (h : P ≠ Q) :
    (∃ c, OnVert c P ∧ OnVert c Q ∧ ∀ R, det P Q R = 0 ↔ OnVert c R) ∨
    ∃ c r, 0 < r ∧ OnCirc c r P ∧ OnCirc c r Q ∧ ∀ R, det P Q R = 0 ↔ OnCirc c r R := by
  simp only [onVert_iff]
  rcases cone P with ⟨hP,cP⟩|rfl
  · rcases cone Q with ⟨hQ,cQ⟩|rfl
    · by_cases e : q1 P = q1 Q
      · refine .inl ⟨q1 P,by rw [hP,mul_one],by rw [hQ,mul_one,e],fun R => ?_⟩
        have n : q0 P-q0 Q ≠ 0 := fun f => h (corner_ext hP hQ e (sub_eq_zero.mp f))
        have d : det P Q R = (q0 P-q0 Q)*(q1 P*q2 R-q1 R) := by
          unfold det; rw [hP,hQ,← e]; ring
        rw [d,mul_eq_zero,or_iff_right n,sub_eq_zero,eq_comm]
      · obtain ⟨w,a,b,d⟩ := circle_through hP hQ cP cQ e
        refine .inr ⟨w.re,w.im,w.im_pos,a,b,fun R => ?_⟩
        rw [d,mul_eq_zero,or_iff_right (sub_ne_zero.mpr e),onCirc_iff]
    · refine .inl ⟨q1 P,by rw [hP,mul_one],by simp [q1,q2],fun R => ?_⟩
      have d : det P infinity R = q1 R-q1 P*q2 R := by
        unfold det; rw [hP]; simp [q0,q1,q2]; ring
      rw [d,sub_eq_zero]
  · rcases cone Q with ⟨hQ,cQ⟩|rfl
    · refine .inl ⟨q1 Q,by simp [q1,q2],by rw [hQ,mul_one],fun R => ?_⟩
      have d : det infinity Q R = q1 Q*q2 R-q1 R := by
        unfold det; rw [hQ]; simp [q0,q1,q2]
      rw [d,sub_eq_zero,eq_comm]
    · exact absurd rfl h

lemma collinear_of_ne {P Q R : Corner} (h : P ≠ Q) (d : det P Q R = 0) : Collinear P Q R := by
  rcases side_line h with ⟨c,a,b,e⟩|⟨c,r,hr,a,b,e⟩
  · exact .inl ⟨c,a,b,(e R).mp d⟩
  · exact .inr ⟨c,r,hr,a,b,(e R).mp d⟩

lemma det_ne {P Q R : Corner} (h : ¬ Collinear P Q R) : det P Q R ≠ 0 := by
  intro d
  by_cases e : P = Q
  · subst e
    have (S : Corner) (hS : P ≠ S) (hR : R = P ∨ R = S) : False := by
      apply h
      rcases side_line hS with ⟨c,a,b,_⟩|⟨c,r,hr,a,b,_⟩
      · exact .inl ⟨c,a,a,by rcases hR with rfl|rfl <;> assumption⟩
      · exact .inr ⟨c,r,hr,a,a,by rcases hR with rfl|rfl <;> assumption⟩
    by_cases f : P = R
    · by_cases g : P = infinity
      · exact this (real 0) (by simp [g]) (.inl f.symm)
      · exact this infinity g (.inl f.symm)
    · exact this R f (.inr rfl)
  · exact h (collinear_of_ne e d)

/-- The closed half plane of the side `P Q` that contains the corner `R`. -/
def half (P Q R : Corner) : Set ℍ := {z | 0 ≤ det P Q R*det P Q (pt z)}

/-- The triangle is the intersection of the three closed half planes that belong to the
sides and contain the opposite corner. -/
def tri (P Q R : Corner) : Set ℍ := half Q R P ∩ half R P Q ∩ half P Q R

lemma half_swap (P Q R : Corner) : half Q P R = half P Q R := by
  unfold half; simp only [det_swap P Q,neg_mul_neg]
lemma tri_rot (P Q R : Corner) : tri Q R P = tri P Q R := by
  unfold tri; rw [inter_comm,← inter_assoc]
lemma tri_swap (P Q R : Corner) : tri Q P R = tri P Q R := by
  unfold tri; rw [half_swap R P,half_swap Q R,half_swap P Q,inter_comm (half R P Q)]

lemma measurable_tri (P Q R : Corner) : MeasurableSet (tri P Q R) := by
  have (P Q R : Corner) : MeasurableSet (half P Q R) := by
    apply IsClosed.measurableSet
    apply isClosed_le continuous_const
    have a : Continuous UpperHalfPlane.re := UpperHalfPlane.continuous_re
    have b : Continuous UpperHalfPlane.im := UpperHalfPlane.continuous_im
    change Continuous fun z : ℍ => det P Q R*(q0 P*(q1 Q*1-q2 Q*z.re) -
      q1 P*(q0 Q*1-q2 Q*(z.re^2+z.im^2)) + q2 P*(q0 Q*z.re-q1 Q*(z.re^2+z.im^2)))
    fun_prop
  exact ((this _ _ _).inter (this _ _ _)).inter (this _ _ _)

/-! Directions and angles. -/

/-- A tangent vector at `z` of the side from `z` to the corner `Q`, in the direction of `Q`.
It is `i(w-z)(w̄-z)` for `Q = w` in `ℍ`, `i(x-z)²` for `Q = x` real, and `i` for infinity.
See `toward_infinity`, `toward_arc`, `toward_move`. -/
def toward (z : ℍ) (Q : Corner) : ℂ :=
  Complex.I*((q0 Q : ℂ)-2*q1 Q*z+q2 Q*(z : ℂ)^2)

/-- The angle at the corner `P` between the directions to `Q` and to `R`; `0` if `P` is ideal. -/
def angle (P Q R : Corner) : ℝ :=
  match P with
  | pt z => InnerProductGeometry.angle (toward z Q) (toward z R)
  | _ => 0

lemma angle_comm (P Q R : Corner) : angle P R Q = angle P Q R := by
  cases P <;> simp [angle,InnerProductGeometry.angle_comm]

lemma toward_inner (z w : ℍ) :
    toward z (pt w) = Complex.I*(((w : ℂ)-z)*(conj (w : ℂ)-z)) := by
  have e : ((w.re^2+w.im^2 : ℝ) : ℂ) = w*conj (w : ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_apply]; norm_cast; rw [pow_two,pow_two]; rfl
  have f : (2*w.re : ℂ) = w+conj (w : ℂ) := by
    rw [Complex.add_conj]; norm_cast
  change Complex.I*(((w.re^2+w.im^2 : ℝ) : ℂ)-2*(w.re : ℂ)*z+(1 : ℝ)*(z : ℂ)^2) = _
  rw [e,f]; push_cast; ring

lemma toward_real (z : ℍ) (x : ℝ) : toward z (real x) = Complex.I*((x : ℂ)-z)^2 := by
  change Complex.I*(((x^2 : ℝ) : ℂ)-2*(x : ℂ)*z+(1 : ℝ)*(z : ℂ)^2) = _
  push_cast; ring

lemma toward_infinity (z : ℍ) : toward z infinity = Complex.I := by
  simp [toward,q0,q1,q2]

/-- On a vertical side the direction is up or down. -/
lemma toward_vert {z w : ℍ} (h : w.re = z.re) :
    toward z (pt w) = ((w.im^2-z.im^2 : ℝ) : ℂ)*Complex.I := by
  rw [toward_inner]
  apply Complex.ext
  · simp [h,pow_two]
  · simp [h,pow_two]; ring

/-- On a half circle about `c` the direction is perpendicular to the radius `z-c`:
clockwise if `Q` is to the right of `z`, and counterclockwise if it is to the left. -/
lemma toward_arc {z : ℍ} {Q : Corner} {c r : ℝ} (hz : z ∈ circ c r) (hQ : OnCirc c r Q) :
    toward z Q = ((2*(q1 Q-q2 Q*z.re) : ℝ) : ℂ)*(-Complex.I*((z : ℂ)-c)) := by
  rw [onCirc_iff] at hQ
  change (z.re-c)^2+z.im^2 = r^2 at hz
  have e : q0 Q = 2*c*q1 Q-(c^2-r^2)*q2 Q := by linarith
  unfold toward
  rw [e]
  have z' : (z : ℂ) = z.re+z.im*Complex.I := (Complex.re_add_im _).symm
  have hz' : ((z.re : ℂ)-c)^2+(z.im : ℂ)^2 = r^2 := by exact_mod_cast hz
  rw [z']
  push_cast
  linear_combination Complex.I*(-(q2 Q : ℂ)*hz' + (q2 Q : ℂ)*(z.im : ℂ)^2*Complex.I_sq)

/-! Transport by the maps. -/

/-- The corner `P'` is the image of `P` under the map of `g`, up to a positive factor in the
homogeneous coordinates. -/
def Moves (g : SL(2, ℝ)) (P P' : Corner) : Prop := ∃ l : ℝ, 0 < l ∧
  q0 P' = l*((g 0 0)^2*q0 P+2*g 0 0*g 0 1*q1 P+(g 0 1)^2*q2 P) ∧
  q1 P' = l*(g 0 0*g 1 0*q0 P+(g 0 0*g 1 1+g 0 1*g 1 0)*q1 P+g 0 1*g 1 1*q2 P) ∧
  q2 P' = l*((g 1 0)^2*q0 P+2*g 1 0*g 1 1*q1 P+(g 1 1)^2*q2 P)

lemma sl_det (g : SL(2, ℝ)) : g 0 0*g 1 1-g 0 1*g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

lemma moves_inner (g : SL(2, ℝ)) (z : ℍ) : Moves g (pt z) (pt (g • z)) := by
  have dn := normSq_denom_pos (g : GL (Fin 2) ℝ) z.im_pos.ne'
  have dv : Complex.normSq (denom g z) = (g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2 := by
    change Complex.normSq ((g 1 0 : ℂ)*(z : ℂ)+g 1 1) = _
    simp [Complex.normSq_apply]; ring
  change 0 < Complex.normSq (denom g z) at dn
  rw [dv] at dn
  have d := sl_det g
  have hre : (g • z).re = ((g 0 0*z.re+g 0 1)*(g 1 0*z.re+g 1 1)+g 0 0*g 1 0*z.im^2)/
      ((g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2) := by
    change (↑(g • z) : ℂ).re = _
    rw [coe_specialLinearGroup_apply,Complex.div_re,← add_div]
    simp [Complex.normSq_apply]
    ring_nf
  have him : (g • z).im = z.im/((g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2) := by
    rw [← dv]
    simpa using! im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
  obtain ⟨N,hN⟩ : ∃ N, N = (g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2 := ⟨_,rfl⟩
  rw [← hN] at dn hre him
  have n := dn.ne'
  refine ⟨1/N,by positivity,?_,?_,?_⟩
  · change (g • z).re^2+(g • z).im^2 = _*((g 0 0)^2*(z.re^2+z.im^2)+2*g 0 0*g 0 1*z.re+(g 0 1)^2*1)
    rw [hre,him]
    field_simp
    rw [hN]
    linear_combination -(z.im^2)*(g 0 0*g 1 1-g 0 1*g 1 0+1)*d
  · change (g • z).re = _*(g 0 0*g 1 0*(z.re^2+z.im^2)+(g 0 0*g 1 1+g 0 1*g 1 0)*z.re+g 0 1*g 1 1*1)
    rw [hre]; ring
  · change 1 = _*((g 1 0)^2*(z.re^2+z.im^2)+2*g 1 0*g 1 1*z.re+(g 1 1)^2*1)
    field_simp
    rw [hN]
    ring

/-- A point of `ℍ` moves as usual and an ideal corner to an ideal one. -/
def Kind (g : SL(2, ℝ)) (P P' : Corner) : Prop :=
  match P with
  | pt z => P' = pt (g • z)
  | _ => ∀ z, P' ≠ pt z

/-- Every corner has an image. -/
lemma moves (g : SL(2, ℝ)) (P : Corner) : ∃ P', Moves g P P' ∧ Kind g P P' := by
  have d := sl_det g
  cases P with
  | pt z => exact ⟨_,moves_inner g z,rfl⟩
  | real x =>
    by_cases h : g 1 0*x+g 1 1 = 0
    · have n : g 0 0*x+g 0 1 ≠ 0 := by
        intro e
        have : (1 : ℝ) = 0 := by linear_combination -d + g 0 0*h - g 1 0*e
        exact one_ne_zero this
      refine ⟨infinity,⟨1/(g 0 0*x+g 0 1)^2,by positivity,?_,?_,?_⟩,by simp [Kind]⟩ <;> simp only [q0,q1,q2]
      · field_simp; ring
      · linear_combination -(1/(g 0 0*x+g 0 1)^2)*(g 0 0*x+g 0 1)*h
      · linear_combination -(1/(g 0 0*x+g 0 1)^2)*(g 1 0*x+g 1 1)*h
    · refine ⟨real ((g 0 0*x+g 0 1)/(g 1 0*x+g 1 1)),
        ⟨1/(g 1 0*x+g 1 1)^2,by positivity,?_,?_,?_⟩,by simp [Kind]⟩ <;> simp only [q0,q1,q2]
      · field_simp; ring
      · rw [show g 0 0*g 1 0*x^2+(g 0 0*g 1 1+g 0 1*g 1 0)*x+g 0 1*g 1 1*1 =
          (g 0 0*x+g 0 1)*(g 1 0*x+g 1 1) by ring]
        field_simp
      · field_simp; ring
  | infinity =>
    by_cases h : g 1 0 = 0
    · have n : g 0 0 ≠ 0 := by rintro e; simp [e,h] at d
      refine ⟨infinity,⟨1/(g 0 0)^2,by positivity,?_,?_,?_⟩,by simp [Kind]⟩ <;>
        simp only [q0,q1,q2,h] <;> field_simp <;> ring
    · refine ⟨real (g 0 0/g 1 0),⟨1/(g 1 0)^2,by positivity,?_,?_,?_⟩,by simp [Kind]⟩ <;>
        simp only [q0,q1,q2] <;> field_simp <;> ring

lemma det_moves {g : SL(2, ℝ)} {P Q P' Q' : Corner} (p : Moves g P P') (q : Moves g Q Q') :
    ∃ l : ℝ, 0 < l ∧ ∀ R R', Moves g R R' → ∃ m : ℝ, 0 < m ∧ det P' Q' R' = l*m*det P Q R := by
  obtain ⟨l,hl,a,b,c⟩ := p
  obtain ⟨m,hm,d,e,f⟩ := q
  refine ⟨l*m,by positivity,?_⟩
  rintro R R' ⟨n,hn,i,j,k⟩
  refine ⟨n,hn,?_⟩
  have h : det P' Q' R' = l*m*n*(g 0 0*g 1 1-g 0 1*g 1 0)^3*det P Q R := by
    unfold det; rw [a,b,c,d,e,f,i,j,k]; ring
  rw [h,sl_det]; ring

lemma half_moves {g : SL(2, ℝ)} {P Q R P' Q' R' : Corner} (p : Moves g P P')
    (q : Moves g Q Q') (r : Moves g R R') (z : ℍ) :
    g • z ∈ half P' Q' R' ↔ z ∈ half P Q R := by
  obtain ⟨l,hl,h⟩ := det_moves p q
  obtain ⟨m,hm,e⟩ := h R R' r
  obtain ⟨n,hn,f⟩ := h _ _ (moves_inner g z)
  change 0 ≤ det P' Q' R'*det P' Q' (pt (g • z)) ↔ 0 ≤ det P Q R*det P Q (pt z)
  rw [e,f,show l*m*det P Q R*(l*n*det P Q (pt z)) =
    (l*m*(l*n))*(det P Q R*det P Q (pt z)) by ring]
  exact mul_nonneg_iff_of_pos_left (by positivity)

/-- The map carries the triangle to the triangle of the images. -/
lemma tri_moves {g : SL(2, ℝ)} {P Q R P' Q' R' : Corner} (p : Moves g P P')
    (q : Moves g Q Q') (r : Moves g R R') : tri P' Q' R' = (fun z => g • z) '' tri P Q R := by
  ext z
  constructor
  · intro h
    refine ⟨g⁻¹ • z,?_,smul_inv_smul g z⟩
    rw [← smul_inv_smul g z] at h
    exact ⟨⟨(half_moves q r p _).mp h.1.1,(half_moves r p q _).mp h.1.2⟩,
      (half_moves p q r _).mp h.2⟩
  · rintro ⟨w,h,rfl⟩
    exact ⟨⟨(half_moves q r p _).mpr h.1.1,(half_moves r p q _).mpr h.1.2⟩,
      (half_moves p q r _).mpr h.2⟩

/-- Directions move by the derivative `1/(cz+d)²` of the map, up to a positive factor. -/
lemma toward_move {g : SL(2, ℝ)} {Q Q' : Corner} (h : Moves g Q Q') (z : ℍ) :
    ∃ l : ℝ, 0 < l ∧ toward (g • z) Q' = l • (1/denom g z^2*toward z Q) := by
  obtain ⟨l,hl,a,b,c⟩ := h
  refine ⟨l,hl,?_⟩
  have n : denom g z ≠ 0 := denom_ne_zero _ _
  have e : (↑(g • z) : ℂ) = ((g 0 0 : ℂ)*z+g 0 1)/denom g z :=
    coe_smul_of_det_pos (g := (g : GL (Fin 2) ℝ)) (by simp) _
  have d : (g 0 0 : ℂ)*g 1 1-g 0 1*g 1 0 = 1 := by exact_mod_cast sl_det g
  unfold toward
  rw [a,b,c,e,Complex.real_smul]
  have f : denom g z = (g 1 0 : ℂ)*z+g 1 1 := rfl
  field_simp
  rw [f]
  push_cast
  linear_combination (l : ℂ)*((q0 Q : ℂ)-2*q1 Q*z+q2 Q*(z : ℂ)^2)*
    ((g 0 0 : ℂ)*g 1 1-g 0 1*g 1 0+1)*d

/-- The maps preserve the angles. -/
lemma angle_moves {g : SL(2, ℝ)} {P Q R P' Q' R' : Corner} (hp : Kind g P P')
    (q : Moves g Q Q') (r : Moves g R R') : angle P' Q' R' = angle P Q R := by
  cases P with
  | pt z =>
    have hp' : P' = pt (g • z) := hp
    clear hp
    subst hp'
    obtain ⟨l,hl,e⟩ := toward_move q z
    obtain ⟨m,hm,f⟩ := toward_move r z
    change InnerProductGeometry.angle _ _ = InnerProductGeometry.angle _ _
    rw [e,f,InnerProductGeometry.angle_smul_left_of_pos _ _ hl,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hm,
      Complex.angle_mul_left (one_div_ne_zero (pow_ne_zero 2 (denom_ne_zero _ _)))]
  | real x => cases P' <;> first | rfl | exact absurd rfl (hp _)
  | infinity => cases P' <;> first | rfl | exact absurd rfl (hp _)

/-- For corners in `ℍ` this is the angle of `Laws`, measured by the rotation about the vertex. -/
theorem angle_eq {A B C : ℍ} (ha : C ≠ A) (hb : C ≠ B) :
    angle (pt C) (pt A) (pt B) = Laws.angle A B C := by
  let k := (Laws.polar C A B).choose_spec.choose
  obtain ⟨gc,ga,ki,gb⟩ := (Laws.polar C A B).choose_spec.choose_spec
  change (Laws.polar C A B).choose • B = k • Laws.up (distance B C) at gb
  change k • I = I at ki
  have pos {X : ℍ} (h : C ≠ X) : 0 < distance C X := by
    apply (formula C X).2.1.lt_of_ne
    intro e
    have d := (formula C X).2.2
    rw [← e,Real.cosh_zero,rhs] at d
    have a := C.im_pos
    have b := X.im_pos
    have n : ‖(C : ℂ)-X‖^2 = 0 := by field_simp at d; linarith
    exact h (UpperHalfPlane.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp n))))
  have dir (x : ℝ) (hx : 0 < x) : ∃ l : ℝ, 0 < l ∧
      toward I (pt (Laws.up x)) = l • Complex.I := by
    refine ⟨Real.exp x^2-1,by nlinarith [Real.one_lt_exp_iff.mpr hx],?_⟩
    rw [toward_vert (Laws.upRe x),Laws.upIm,Complex.real_smul]
    change (((Real.exp x)^2-1^2 : ℝ) : ℂ)*_ = _
    rw [one_pow]
  have h := angle_moves (P := pt C) (P' := pt ((Laws.polar C A B).choose • C)) rfl
    (moves_inner _ A) (moves_inner _ B)
  rw [← h,gc,ga,gb]
  obtain ⟨l,hl,e⟩ := dir _ (pos ha)
  obtain ⟨m,hm,f⟩ := dir (distance B C) (Laws.symmetry B C ▸ pos hb)
  obtain ⟨n,hn,i⟩ := toward_move (moves_inner k (Laws.up (distance B C))) I
  rw [ki] at i
  change InnerProductGeometry.angle _ _ = Real.arccos (Laws.direction k).re
  have D := unitFactor (denom k I) (denom_ne_zero k I)
  rw [e,i,f,InnerProductGeometry.angle_smul_left_of_pos _ _ hl,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hn,mul_smul_comm,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hm,InnerProductGeometry.angle]
  congr 1
  unfold Laws.direction
  rw [← D,Complex.div_ofReal_re,norm_mul,Complex.norm_I,mul_one,one_mul]
  congr 1
  rw [Complex.inner]
  simp

end Arche.Lessons.Hyperbolic.Triangles
