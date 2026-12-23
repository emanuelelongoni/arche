import Mathlib
import Arche.Lessons.Hyperbolic.Area
import Arche.Lessons.Hyperbolic.Triangles

open Arche.Lessons.Hyperbolic.HalfPlane Arche.Lessons.Hyperbolic.Geodesics
open Arche.Lessons.Hyperbolic.Parallels Arche.Lessons.Hyperbolic.Triangles
open Real UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.AreaTriangle
open Corner Area

/-- The area of the triangle is the defect of its angles. -/
def Defect (P Q R : Corner) : Prop :=
  volume (tri P Q R) = ENNReal.ofReal (π-angle P Q R-angle Q R P-angle R P Q) ∧
  angle P Q R+angle Q R P+angle R P Q ≤ π

lemma Defect.rot {P Q R : Corner} (h : Defect P Q R) : Defect Q R P := by
  obtain ⟨a,b⟩ := h
  refine ⟨?_,by linarith⟩
  rw [tri_rot,a]; congr 1; ring

lemma Defect.swap {P Q R : Corner} (h : Defect P Q R) : Defect Q P R := by
  obtain ⟨a,b⟩ := h
  unfold Defect
  rw [tri_swap,a,angle_comm Q R P,angle_comm P Q R,angle_comm R P Q]
  exact ⟨by congr 1; ring,by linarith⟩

/-- Step 1. The maps do not change the area. -/
lemma image_area (g : SL(2, ℝ)) {E : Set ℍ} (h : MeasurableSet E) :
    volume ((fun z => g • z) '' E) = volume E := Area.invariant (g : GL (Fin 2) ℝ) E h

/-- A triangle may be replaced by its image. -/
lemma Defect.of_image (g : SL(2, ℝ)) (P Q R : Corner) (d : det P Q R ≠ 0)
    (h : ∀ P' Q' R', Moves g P P' → Moves g Q Q' → Moves g R R' → det P' Q' R' ≠ 0 →
      Defect P' Q' R') : Defect P Q R := by
  obtain ⟨P',p,p'⟩ := moves g P
  obtain ⟨Q',q,q'⟩ := moves g Q
  obtain ⟨R',r,r'⟩ := moves g R
  have n : det P' Q' R' ≠ 0 := by
    obtain ⟨l,hl,e⟩ := det_moves p q
    obtain ⟨m,hm,f⟩ := e R R' r
    rw [f]; positivity
  have := h P' Q' R' p q r n
  unfold Defect at this ⊢
  rwa [tri_moves p q r,image_area g (measurable_tri P Q R),angle_moves p' q r,
    angle_moves q' r p,angle_moves r' p q] at this

/-! Step 2: one ideal corner, sent to infinity. -/

lemma radius_angle {z w : ℍ} (h : z ∈ circ w.re w.im) :
    InnerProductGeometry.angle (1 : ℂ) ((z : ℂ)-w.re) = θ w z.re := by
  change (z.re-w.re)^2+z.im^2 = w.im^2 at h
  have n : ‖(z : ℂ)-w.re‖ = w.im := by
    apply (sq_eq_sq₀ (norm_nonneg _) w.im_pos.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply,← h]
    simp; ring
  unfold InnerProductGeometry.angle θ
  rw [n,Complex.inner]
  simp

/-- The angle between the vertical line and a side that goes to the right. -/
lemma angle_right {z w : ℍ} {Q : Corner} (h : z ∈ circ w.re w.im) (hQ : OnCirc w.re w.im Q)
    (lt : q2 Q*z.re < q1 Q) :
    InnerProductGeometry.angle Complex.I (toward z Q) = π - θ w z.re := by
  rw [toward_arc h hQ,← Complex.real_smul,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith),neg_mul,
    InnerProductGeometry.angle_neg_right]
  nth_rw 1 [← mul_one Complex.I]
  rw [Complex.angle_mul_left Complex.I_ne_zero,radius_angle h]

/-- The angle between the vertical line and a side that goes to the left. -/
lemma angle_left {z w : ℍ} {Q : Corner} (h : z ∈ circ w.re w.im) (hQ : OnCirc w.re w.im Q)
    (lt : q1 Q < q2 Q*z.re) :
    InnerProductGeometry.angle Complex.I (toward z Q) = θ w z.re := by
  have e : toward z Q = (2*(q2 Q*z.re-q1 Q)) • (Complex.I*((z : ℂ)-w.re)) := by
    rw [toward_arc h hQ,Complex.real_smul]; push_cast; ring
  rw [e,InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith)]
  nth_rw 1 [← mul_one Complex.I]
  rw [Complex.angle_mul_left Complex.I_ne_zero,radius_angle h]

lemma inside {w : ℍ} {P : Corner} (h : OnCirc w.re w.im P) (hP : q2 P = 1)
    (c : q1 P^2 ≤ q0 P) : (q1 P-w.re)^2 ≤ w.im^2 := by
  rw [onCirc_iff,hP] at h; nlinarith

/-- Step 2 for the ideal corner at infinity and the others in order. -/
lemma at_infinity {P Q : Corner} (hP : q2 P = 1) (hQ : q2 Q = 1) (cP : q1 P^2 ≤ q0 P)
    (cQ : q1 Q^2 ≤ q0 Q) (h : q1 P < q1 Q) : Defect P Q infinity := by
  obtain ⟨w,oP,oQ,line⟩ := circle_through hP hQ cP cQ h.ne
  have iP := inside oP hP cP
  have iQ := inside oQ hQ cQ
  have pw := w.im_pos
  have neg : q1 P-q1 Q < 0 := by linarith
  have set : tri P Q infinity = cap (q1 P) (q1 Q) w := by
    ext z
    have a : det Q infinity P*det Q infinity (pt z) = (q1 P-q1 Q)*(z.re-q1 Q) := by
      unfold det; rw [hP,hQ]; simp only [q0,q1,q2]; ring
    have b : det infinity P Q*det infinity P (pt z) = (q1 P-q1 Q)*(q1 P-z.re) := by
      unfold det; rw [hP,hQ]; simp only [q0,q1,q2]; ring
    have c : det P Q infinity*det P Q (pt z) =
        (q1 P-q1 Q)^2*((z.re-w.re)^2+z.im^2-w.im^2) := by
      rw [line,line]; simp only [q0,q1,q2]; ring
    simp only [tri,half,cap,mem_inter_iff,mem_ofPred_eq,mem_Icc]
    rw [a,b,c,mul_nonneg_iff_of_pos_left (sq_pos_of_neg neg)]
    constructor
    · rintro ⟨⟨u,v⟩,t⟩
      exact ⟨⟨by nlinarith,by nlinarith⟩,by linarith⟩
    · rintro ⟨⟨u,v⟩,t⟩
      exact ⟨⟨by nlinarith,by nlinarith⟩,by linarith⟩
  have angP : angle P Q infinity = π-θ w (q1 P) := by
    cases P with
    | pt z =>
      change InnerProductGeometry.angle _ _ = _
      rw [InnerProductGeometry.angle_comm,toward_infinity]
      exact angle_right oP oQ (by rw [hQ,one_mul]; exact h)
    | real x =>
      change (x-w.re)^2 = w.im^2 at oP
      change x < q1 Q at h
      have e : x-w.re = -w.im := by
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ oP with e|e
        · nlinarith
        · exact e
      change 0 = π-arccos ((x-w.re)/w.im)
      rw [e,neg_div,div_self pw.ne',arccos_neg_one,sub_self]
    | infinity => simp [q2] at hP
  have angQ : angle Q infinity P = θ w (q1 Q) := by
    cases Q with
    | pt z =>
      change InnerProductGeometry.angle _ _ = _
      rw [toward_infinity]
      exact angle_left oQ oP (by rw [hP,one_mul]; exact h)
    | real x =>
      change (x-w.re)^2 = w.im^2 at oQ
      change q1 P < x at h
      have e : x-w.re = w.im := by
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ oQ with e|e
        · exact e
        · nlinarith
      change 0 = arccos ((x-w.re)/w.im)
      rw [e,div_self pw.ne',arccos_one]
    | infinity => simp [q2] at hQ
  have mono : θ w (q1 Q) ≤ θ w (q1 P) :=
    antitone_arccos (div_le_div_of_nonneg_right (by linarith) pw.le)
  unfold Defect
  rw [set,cap_volume w h.le iP iQ,angP,angQ,show angle infinity P Q = 0 from rfl]
  exact ⟨by congr 1; ring,by linarith⟩

lemma infinity_corner {P Q : Corner} (d : det P Q infinity ≠ 0) : Defect P Q infinity := by
  rcases cone P with ⟨hP,cP⟩|rfl
  · rcases cone Q with ⟨hQ,cQ⟩|rfl
    · have ne : q1 P ≠ q1 Q := by
        intro e; apply d; unfold det; rw [hP,hQ,e]; simp only [q0,q1,q2]; ring
      rcases ne.lt_or_gt with h|h
      · exact at_infinity hP hQ cP cQ h
      · exact (at_infinity hQ hP cQ cP h).swap
    · exact absurd (by unfold det; ring) d
  · exact absurd (by unfold det; ring) d

/-- Step 2. A triangle with an ideal corner, wherever it is. -/
lemma ideal_corner {P Q R : Corner} (d : det P Q R ≠ 0) (hR : ∀ z, R ≠ pt z) :
    Defect P Q R := by
  cases R with
  | pt z => exact absurd rfl (hR z)
  | infinity => exact infinity_corner d
  | real x =>
    let g : SL(2, ℝ) := ⟨!![0,-1;1,-x],by simp⟩
    apply Defect.of_image g _ _ _ d
    intro P' Q' R' _ _ r n
    have e : R' = infinity := by
      obtain ⟨l,_,_,_,c⟩ := r
      have : q2 R' = 0 := by rw [c]; simp [g,q0,q1,q2]; right; ring
      rcases cone R' with ⟨h,_⟩|h
      · rw [h] at this; exact absurd this one_ne_zero
      · exact h
    subst e
    exact infinity_corner n

/-! Step 3: three corners in `ℍ`. -/

/-- The angle between two arcs that meet at `z`. The vertical direction at `z` is on one side
of both, so it is a difference of two angles of step 2. -/
lemma angle_arcs {z w v : ℍ} (hw : z ∈ circ w.re w.im) (hv : z ∈ circ v.re v.im)
    (lt : v.re < w.re) :
    InnerProductGeometry.angle ((z : ℂ)-w.re) ((z : ℂ)-v.re) = θ w z.re-θ v z.re := by
  have cs {u : ℍ} (h : z ∈ circ u.re u.im) : cos (θ u z.re) = (z.re-u.re)/u.im ∧
      sin (θ u z.re) = z.im/u.im ∧ ‖(z : ℂ)-u.re‖ = u.im := by
    change (z.re-u.re)^2+z.im^2 = u.im^2 at h
    have pu := u.im_pos
    have pz := z.im_pos
    have b : ((z.re-u.re)/u.im)^2 ≤ 1 := by
      rw [div_pow,div_le_one (by positivity)]; nlinarith
    refine ⟨cos_arccos (by nlinarith) (by nlinarith),?_,?_⟩
    · unfold θ
      rw [sin_arccos,show 1-((z.re-u.re)/u.im)^2 = (z.im/u.im)^2 by field_simp; linarith]
      exact sqrt_sq (by positivity)
    · apply (sq_eq_sq₀ (norm_nonneg _) pu.le).mp
      rw [Complex.sq_norm,Complex.normSq_apply,← h]
      simp; ring
  obtain ⟨a,b,c⟩ := cs hw
  obtain ⟨d,e,f⟩ := cs hv
  have pw := w.im_pos
  have pv := v.im_pos
  have pz := z.im_pos
  have nonneg : 0 ≤ θ w z.re-θ v z.re := by
    by_contra! neg
    have s := sin_nonpos_of_nonpos_of_neg_pi_le neg.le
      (by linarith [show 0 ≤ θ w z.re from arccos_nonneg _,show θ v z.re ≤ π from arccos_le_pi _])
    rw [sin_sub,a,b,d,e] at s
    have : z.im/w.im*((z.re-v.re)/v.im)-(z.re-w.re)/w.im*(z.im/v.im) =
        z.im*(w.re-v.re)/(w.im*v.im) := by field_simp; ring
    rw [this] at s
    have : 0 < z.im*(w.re-v.re)/(w.im*v.im) :=
      div_pos (mul_pos pz (by linarith)) (by positivity)
    linarith
  unfold InnerProductGeometry.angle
  rw [c,f,← arccos_cos nonneg
    (by linarith [show 0 ≤ θ v z.re from arccos_nonneg _,show θ w z.re ≤ π from arccos_le_pi _]),
    cos_sub,a,b,d,e]
  congr 1
  rw [Complex.inner]
  simp
  field_simp

/-- Step 3 in normal position. The side `AB` is vertical and is extended beyond `B` to
infinity; `cap 0 C.re w` is the triangle `A C ∞`, and `cap 0 C.re v` is the triangle `B C ∞`. -/
lemma upright_side {A B C : ℍ} (hA : A.re = 0) (hB : B.re = 0) (hAB : A.im < B.im)
    (hC : 0 < C.re) : Defect (pt A) (pt B) (pt C) := by
  have pA := A.im_pos
  have pB := B.im_pos
  have pC := C.im_pos
  have cone' (z : ℍ) : q1 (pt z)^2 ≤ q0 (pt z) := by
    change z.re^2 ≤ z.re^2+z.im^2; nlinarith [sq_nonneg z.im]
  obtain ⟨w,wA,wC,lw⟩ := circle_through (P := pt A) (Q := pt C) rfl rfl (cone' A) (cone' C)
    (by change A.re ≠ C.re; linarith)
  obtain ⟨v,vB,vC,lv⟩ := circle_through (P := pt B) (Q := pt C) rfl rfl (cone' B) (cone' C)
    (by change B.re ≠ C.re; linarith)
  have eA : (A.re-w.re)^2+A.im^2 = w.im^2 := wA
  have eC : (C.re-w.re)^2+C.im^2 = w.im^2 := wC
  have fB : (B.re-v.re)^2+B.im^2 = v.im^2 := vB
  have fC : (C.re-v.re)^2+C.im^2 = v.im^2 := vC
  have sq : A.im^2 < B.im^2 := by nlinarith
  rw [hA] at eA
  rw [hB] at fB
  have arcs : Arcs 0 C.re w v := ⟨hC,by nlinarith,by linarith,by linarith,by nlinarith⟩
  have order := arcs.order
  have set : tri (pt A) (pt B) (pt C) = finiteRegion 0 C.re w v := by
    ext z
    have a : det (pt B) (pt C) (pt A)*det (pt B) (pt C) (pt z) =
        (C.re^2*(B.im^2-A.im^2))*(v.im^2-((z.re-v.re)^2+z.im^2)) := by
      rw [lv,lv]; simp only [q0,q1,q2,hA,hB]
      linear_combination -C.re^2*(v.im^2-((z.re-v.re)^2+z.im^2))*fB
    have b : det (pt A) (pt C) (pt B)*det (pt A) (pt C) (pt z) =
        (C.re^2*(B.im^2-A.im^2))*((z.re-w.re)^2+z.im^2-w.im^2) := by
      rw [lw,lw]; simp only [q0,q1,q2,hA,hB]
      linear_combination C.re^2*((z.re-w.re)^2+z.im^2-w.im^2)*eA
    have c : det (pt A) (pt B) (pt C)*det (pt A) (pt B) (pt z) =
        ((B.im^2-A.im^2)^2*C.re)*z.re := by
      unfold det; simp only [q0,q1,q2,hA,hB]; ring
    have p1 : 0 < C.re^2*(B.im^2-A.im^2) := mul_pos (by positivity) (by linarith)
    have p2 : 0 < (B.im^2-A.im^2)^2*C.re :=
      mul_pos (pow_pos (by linarith) 2) hC
    unfold tri
    rw [half_swap (pt A) (pt C) (pt B)]
    simp only [half,finiteRegion,cap,mem_inter_iff,mem_ofPred_eq,mem_Icc]
    rw [a,b,c,mul_nonneg_iff_of_pos_left p1,mul_nonneg_iff_of_pos_left p1,
      mul_nonneg_iff_of_pos_left p2]
    constructor
    · rintro ⟨⟨u,t⟩,s⟩
      refine ⟨⟨⟨s,?_⟩,by linarith⟩,by linarith⟩
      by_contra! e
      nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr order)]
    · rintro ⟨⟨⟨s,_⟩,t⟩,u⟩
      exact ⟨⟨by linarith,by linarith⟩,s⟩
  have up : toward A (pt B) = (B.im^2-A.im^2) • Complex.I := by
    rw [toward_vert (hB.trans hA.symm),Complex.real_smul]
  have down : toward B (pt A) = (B.im^2-A.im^2) • (-Complex.I) := by
    rw [toward_vert (hA.trans hB.symm),Complex.real_smul]; push_cast; ring
  have angA : angle (pt A) (pt B) (pt C) = π-θ w 0 := by
    change InnerProductGeometry.angle _ _ = _
    rw [up,InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith),
      angle_right wA wC (by change 1*A.re < C.re; linarith),hA]
  have angB : angle (pt B) (pt C) (pt A) = θ v 0 := by
    change InnerProductGeometry.angle _ _ = _
    rw [InnerProductGeometry.angle_comm,down,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith),
      InnerProductGeometry.angle_neg_left,
      angle_right vB vC (by change 1*B.re < C.re; linarith),hB,sub_sub_cancel]
  have angC : angle (pt C) (pt A) (pt B) = θ w C.re-θ v C.re := by
    have e : toward C (pt A) = (2*C.re) • (Complex.I*((C : ℂ)-w.re)) := by
      rw [toward_arc wC wA,Complex.real_smul]; simp only [q1,q2,hA]; push_cast; ring
    have f : toward C (pt B) = (2*C.re) • (Complex.I*((C : ℂ)-v.re)) := by
      rw [toward_arc vC vB,Complex.real_smul]; simp only [q1,q2,hB]; push_cast; ring
    change InnerProductGeometry.angle _ _ = _
    rw [e,f,InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith),
      Complex.angle_mul_left Complex.I_ne_zero,angle_arcs wC vC order]
  unfold Defect
  rw [set,finite_area arcs,angA,angB,angC]
  refine ⟨rfl,?_⟩
  have m := measure_mono (μ := volume) arcs.subset
  rw [cap_volume w hC.le arcs.low.le arcs.third.le,
    cap_volume v hC.le (by linarith [arcs.low,arcs.high]) (by linarith [arcs.third,arcs.meet])] at m
  have mono : θ w C.re ≤ θ w 0 :=
    antitone_arccos (div_le_div_of_nonneg_right (by linarith) w.im_pos.le)
  have := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr mono)).mp m
  linarith

lemma det_upright {A B C : ℍ} (hA : A.re = 0) (hB : B.re = 0) :
    det (pt A) (pt B) (pt C) = (B.im^2-A.im^2)*C.re := by
  unfold det; simp only [q0,q1,q2,hA,hB]; ring

lemma upright_right {A B C : ℍ} (hA : A.re = 0) (hB : B.re = 0) (hC : 0 < C.re)
    (d : det (pt A) (pt B) (pt C) ≠ 0) : Defect (pt A) (pt B) (pt C) := by
  have ne : A.im ≠ B.im := by
    intro e; apply d; rw [det_upright hA hB,e]; ring
  rcases ne.lt_or_gt with h|h
  · exact upright_side hA hB h hC
  · exact (upright_side hB hA h hC).swap

/-- The image of a corner in `ℍ` is determined by its coordinates. -/
lemma moves_eq {g : SL(2, ℝ)} {z : ℍ} {P : Corner} (h : Moves g (pt z) P) :
    P = pt (g • z) := by
  obtain ⟨l,hl,a,b,c⟩ := h
  obtain ⟨m,hm,d,e,f⟩ := moves_inner g z
  have k : ∀ s : ℝ, m*s = 1 → l*s = q2 P → q2 P = 1 := by
    intro s h1 h2
    rcases cone P with ⟨h,_⟩|rfl
    · exact h
    · change l*s = 0 at h2
      rcases mul_eq_zero.mp h2 with h|h
      · exact absurd h hl.ne'
      · rw [h,mul_zero] at h1; exact absurd h1 zero_ne_one
  have one := k _ f.symm c.symm
  have eq : l = m := by
    rw [one] at c
    change 1 = _ at f
    have := left_ne_zero_of_mul (c ▸ one_ne_zero : l*_ ≠ 0)
    have n := right_ne_zero_of_mul (c ▸ one_ne_zero : l*_ ≠ 0)
    exact mul_right_cancel₀ n (c.symm.trans f)
  subst eq
  exact corner_ext one rfl (b.trans e.symm) (a.trans d.symm)

/-- Step 3. Three corners in `ℍ`, brought to normal position. -/
lemma finite_corners {A B C : ℍ} (d : det (pt A) (pt B) (pt C) ≠ 0) :
    Defect (pt A) (pt B) (pt C) := by
  obtain ⟨g,a,b⟩ := straighten A B
  apply Defect.of_image g _ _ _ d
  intro P Q R p q r n
  rw [moves_eq p,moves_eq q,moves_eq r] at n ⊢
  have c : (g • C).re ≠ 0 := by
    intro e; apply n; rw [det_upright a b,e,mul_zero]
  rcases c.lt_or_gt with h|h
  · let S : SL(2, ℝ) := ⟨!![0,-1;1,0],by simp⟩
    apply Defect.of_image S _ _ _ n
    intro P' Q' R' p' q' r' n'
    rw [moves_eq p',moves_eq q',moves_eq r'] at n' ⊢
    refine upright_right (flipAxis _ a).1 (flipAxis _ b).1 ?_ n'
    obtain ⟨l,hl,_,e,_⟩ := moves_inner S (g • C)
    change (S • g • C).re = _ at e
    rw [e]
    simp [S,q1]
    nlinarith
  · exact upright_right a b h n

/-- geo.hyperbolic.area.proof. The area `∫ dx dy / y²` is not changed by the maps and by
`z ↦ -z̄`. A triangle whose corners `P`, `Q`, `R`, in `ℍ` or ideal, do not lie on one line has
the area `π - α - β - γ`; this number is not negative. An ideal corner has the angle `0`, and at
a corner in `ℍ` the angle to corners in `ℍ` is the one of `Laws`. -/
theorem area :
    (∀ E : Set ℍ, MeasurableSet E →
      volume E = ∫⁻ z in ((↑) : ℍ → ℂ) '' E, ENNReal.ofReal (1/z.im^2)) ∧
    (∀ (g : SL(2, ℝ)) (E : Set ℍ), MeasurableSet E →
      volume ((fun z => g • z) '' E) = volume E) ∧
    (∀ (F : ℍ → ℍ) (E : Set ℍ), (∀ z, (F z : ℂ) = -conj (z : ℂ)) → MeasurableSet E →
      volume (F '' E) = volume E) ∧
    (∀ P Q R : Corner, ¬ Collinear P Q R →
      volume (tri P Q R) = ENNReal.ofReal (π-angle P Q R-angle Q R P-angle R P Q) ∧
      angle P Q R+angle Q R P+angle R P Q ≤ π) ∧
    (∀ P Q R : Corner, (∀ z, P ≠ pt z) → angle P Q R = 0) ∧
    ∀ A B C : ℍ, C ≠ A → C ≠ B → angle (pt C) (pt A) (pt B) = Laws.angle A B C := by
  refine ⟨?_,fun g E => image_area g,?_,?_,?_,fun A B C => angle_eq⟩
  · intro E h
    rw [volume_eq_lintegral]
    apply setLIntegral_congr_fun (measurableEmbedding_coe.measurableSet_image.mpr h)
    rintro _ ⟨z,_,rfl⟩
    dsimp only
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp [abs_of_pos z.im_pos]
  · intro F E hF h
    have e : F = fun z => J • z := funext fun z =>
      UpperHalfPlane.ext ((hF z).trans (coe_J_smul z).symm)
    rw [e]
    exact Area.invariant J E h
  · intro P Q R h
    have d := det_ne h
    by_cases hR : ∀ z, R ≠ pt z
    · exact ideal_corner d hR
    by_cases hP : ∀ z, P ≠ pt z
    · exact (ideal_corner (by rwa [det_rot]) hP : Defect Q R P).rot.rot
    by_cases hQ : ∀ z, Q ≠ pt z
    · exact (ideal_corner (by rwa [← det_rot R P Q]) hQ : Defect R P Q).rot
    push Not at hP hQ hR
    obtain ⟨A,rfl⟩ := hP
    obtain ⟨B,rfl⟩ := hQ
    obtain ⟨C,rfl⟩ := hR
    exact finite_corners d
  · intro P Q R h
    cases P with
    | pt z => exact absurd rfl (h z)
    | real x => rfl
    | infinity => rfl

end Arche.Lessons.Hyperbolic.AreaTriangle
