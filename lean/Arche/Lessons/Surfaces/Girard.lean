import Arche.Lessons.Surfaces.Sphere

namespace Arche.Lessons.Surfaces.Girard
open Real Set Filter Topology MeasureTheory Shared Sphere
noncomputable section

/-! ### Angles and double pieces -/

/-- The part of `b` perpendicular to `a`. It spans, with the line of `a`, the half plane of `b`. -/
def perp (a b : Vec) : Vec := b - (dot a b / dot a a) • a
/-- The angle between the half planes that are bounded by the line through `0` and `a` and
contain `b` and `c`. -/
def ang (a b c : Vec) : ℝ := arccos (dot (perp a b) (perp a c) /
  (√(dot (perp a b) (perp a b)) * √(dot (perp a c) (perp a c))))

/-- The determinant of three vectors. -/
def det (a b c : Vec) : ℝ := dot a (cross b c)
lemma det_cycle (a b c : Vec) : det b c a = det a b c := by simp [det,dot,cross]; ring
/-- Coordinates in the basis `a,b,c`, before division by the determinant. -/
lemma cramer (a b c x : Vec) :
    det a b c • x = det x b c • a + det x c a • b + det x a b • c := by
  ext <;> simp [det,dot,cross] <;> ring

/-- The double piece at the corner `a`: the coordinates at `b` and `c` have the same sign. -/
def pair (a b c : Vec) : Set Vec := {x | 0 < det x c a * det x a b}

lemma det_cont (b c : Vec) : Continuous fun x => det x b c := by unfold det dot cross; fun_prop
lemma det_smul (r : ℝ) (x b c : Vec) : det (r•x) b c = r*det x b c := smul_dot _ _ _

lemma pair_meas (a b c : Vec) : MeasurableSet (pair a b c) :=
  (isOpen_lt continuous_const ((det_cont c a).mul (det_cont a b))).measurableSet
lemma pair_cone (a b c : Vec) : Cone (pair a b c) := by
  intro r hr x
  change 0 < det (r•x) c a*det (r•x) a b ↔ 0 < det x c a*det x a b
  rw [det_smul,det_smul,show r*det x c a*(r*det x a b) = r^2*(det x c a*det x a b) by ring]
  exact mul_pos_iff_of_pos_left (by positivity)

/-! ### Step 1: lunes -/

/-- The piece between two half planes through the axis has an area proportional to the
angle. Here `s` is a set of longitudes. -/
lemma sector (R : ℝ) (A : Set Vec) (s : Set ℝ) (hs : MeasurableSet s)
    (h : Q ∩ S R ⁻¹' A = s ×ˢ Ioo 0 π) : area R A = 2*R^2*volume.real s := by
  unfold area
  have e : ∫ p in Q ∩ S R ⁻¹' A, dens (S R) p = ∫ p in s ×ˢ Ioo 0 π, (1:ℝ) * (R^2*sin p.2) := by
    rw [← h]
    refine setIntegral_congr_fun (h ▸ hs.prod measurableSet_Ioo) fun p hp => ?_
    rw [S_dens R hp.1,one_mul]
  rw [e,Measure.volume_eq_prod,setIntegral_prod_mul (fun _ => (1:ℝ)) (fun t => R^2*sin t),
    integral_const_mul,← integral_Ioc_eq_integral_Ioo (f := sin),
    ← intervalIntegral.integral_of_le pi_pos.le,integral_sin]
  simp
  ring

/-- The whole sphere belongs to the angle `2π`. -/
lemma whole (R : ℝ) : area R univ = 4*π*R^2 := by
  rw [sector R univ (Ioo (-π) π) measurableSet_Ioo (by simp [Q]),Measure.real,volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [pi_pos])]
  ring

/-- The two opposite pieces between the half planes of longitude `0` and `α`. -/
def wedge (α : ℝ) : Set Vec := {y | 0 < y.2.1*(sin α*y.1-cos α*y.2.1)}

lemma wedge_meas (α : ℝ) : MeasurableSet (wedge α) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet
lemma wedge_cone (α : ℝ) : Cone (wedge α) := by
  intro r hr x
  change 0 < (r*x.2.1)*(sin α*(r*x.1)-cos α*(r*x.2.1)) ↔
    0 < x.2.1*(sin α*x.1-cos α*x.2.1)
  rw [show (r*x.2.1)*(sin α*(r*x.1)-cos α*(r*x.2.1)) =
    r^2*(x.2.1*(sin α*x.1-cos α*x.2.1)) by ring]
  exact mul_pos_iff_of_pos_left (by positivity)

lemma wedge_area {R α : ℝ} (hR : 0 < R) (hα : α ∈ Ioo 0 π) : area R (wedge α) = 4*α*R^2 := by
  have h : Q ∩ S R ⁻¹' wedge α = (Ioo (-π) (α-π) ∪ Ioo 0 α) ×ˢ Ioo 0 π := by
    ext ⟨φ,t⟩
    have e : ∀ t ∈ Ioo 0 π, S R (φ,t) ∈ wedge α ↔ 0 < sin φ * sin (α-φ) := by
      intro t ht
      have s := mul_pos hR (sin_pos_of_mem_Ioo ht)
      change 0 < (R*sin t*sin φ)*(sin α*(R*sin t*cos φ)-cos α*(R*sin t*sin φ)) ↔ _
      rw [show (R*sin t*sin φ)*(sin α*(R*sin t*cos φ)-cos α*(R*sin t*sin φ)) =
        (R*sin t)^2*(sin φ*sin (α-φ)) by rw [sin_sub]; ring]
      exact mul_pos_iff_of_pos_left (by positivity)
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      refine ⟨?_,h2⟩
      have h3 := (e t h2).mp h3
      change φ ∈ _
      have h1 : -π < φ ∧ φ < π := h1
      rcases lt_trichotomy φ 0 with h | h | h
      · left
        refine ⟨h1.1,?_⟩
        by_contra! k
        have a := sin_neg_of_neg_of_neg_pi_lt h h1.1
        have b : 0 ≤ sin (α-φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith)
        nlinarith
      · rw [h,sin_zero,zero_mul] at h3; exact (lt_irrefl _ h3).elim
      · right
        refine ⟨h,?_⟩
        by_contra! k
        have a := sin_pos_of_pos_of_lt_pi h h1.2
        have b : sin (α-φ) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hα.1])
        nlinarith
    · rintro ⟨h1,h2⟩
      have h1 : (-π < φ ∧ φ < α-π) ∨ (0 < φ ∧ φ < α) := h1
      have h2 : t ∈ Ioo 0 π := h2
      rcases h1 with h | h
      · refine ⟨⟨⟨h.1,by linarith [hα.2]⟩,h2⟩,(e t h2).mpr (mul_pos_of_neg_of_neg
          (sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2]) h.1) ?_)⟩
        have := sin_pos_of_pos_of_lt_pi (x := α-φ-π) (by linarith) (by linarith [hα.2])
        rw [sin_sub_pi] at this; linarith
      · exact ⟨⟨⟨by linarith [pi_pos],by linarith [hα.2]⟩,h2⟩,(e t h2).mpr (mul_pos
          (sin_pos_of_pos_of_lt_pi h.1 (by linarith [hα.2]))
          (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])))⟩
  have dis : Disjoint (Ioo (-π) (α-π)) (Ioo 0 α) := by
    rw [Set.disjoint_left]; rintro x ⟨-,h1⟩ ⟨h2,-⟩; linarith [hα.2]
  rw [sector R _ _ (measurableSet_Ioo.union measurableSet_Ioo) h,
    measureReal_union dis measurableSet_Ioo,Measure.real,Measure.real,volume_Ioo,volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [hα.1]),ENNReal.toReal_ofReal (by linarith [hα.1])]
  ring

/-- Rotate the corner `a` to the axis and `b` to the longitude `0`. The vectors `p,q` and
`p × q` are the new axes, up to the sign of the last one. -/
lemma lune_frame {R : ℝ} (hR : 0 < R) {p q : Vec} (hp : dot p p = 1) (hq : dot q q = 1)
    (hpq : dot p q = 0) {A U r s m k : ℝ} (hA : 0 < A) (hU : 0 < U) (hk : k ≠ 0) :
    let a := A•p
    let b := r•p+U•q
    let c := s•p+(m•q+k•cross p q)
    ang a b c ∈ Ioo 0 π ∧ area R (pair a b c) = 4*ang a b c*R^2 := by
  intro a b c
  let w := cross p q
  have wp : dot w p = 0 := cross_left _ _
  have wq : dot w q = 0 := cross_right _ _
  have ww : dot w w = 1 := by change dot (cross p q) (cross p q) = 1; rw [lagrange,hp,hq,hpq]; ring
  have pw : dot p w = 0 := (dot_comm _ _).trans wp
  have qw : dot q w = 0 := (dot_comm _ _).trans wq
  have qp : dot q p = 0 := (dot_comm _ _).trans hpq
  have ab : perp a b = U•q := by
    have : dot a b / dot a a = r/A := by
      simp only [a,b,dot_add,dot_smul,smul_dot,hp,hpq]; field_simp; ring
    rw [perp,this]
    have h : r/A*A = r := div_mul_cancel₀ _ hA.ne'
    simp only [a,b,smul_smul,h]; abel
  have ac : perp a c = m•q+k•w := by
    have : dot a c / dot a a = s/A := by
      change dot (A•p) (s•p+(m•q+k•w)) / _ = _
      simp only [a,dot_add,dot_smul,smul_dot,hp,hpq,pw]; field_simp; ring
    rw [perp,this]
    have h : s/A*A = s := div_mul_cancel₀ _ hA.ne'
    simp only [a,c,w,smul_smul,h]; abel
  let l := √(m^2+k^2)
  have lsq : l^2 = m^2+k^2 := sq_sqrt (by positivity)
  have lp : 0 < l := sqrt_pos.mpr (by positivity)
  have hang : ang a b c = arccos (m/l) := by
    have e1 : dot (U•q) (U•q) = U^2 := by simp only [dot_smul,smul_dot,hq]; ring
    have e2 : dot (m•q+k•w) (m•q+k•w) = m^2+k^2 := by
      simp only [dot_add,add_dot,dot_smul,smul_dot,hq,qw,wq,ww]; ring
    have e3 : dot (U•q) (m•q+k•w) = U*m := by
      simp only [dot_add,dot_smul,smul_dot,hq,qw]; ring
    rw [ang,ab,ac,e1,e2,e3,sqrt_sq hU.le]
    congr 1
    change U*m/(U*l) = m/l
    field_simp
  have kpos := sq_pos_of_ne_zero hk
  have small : (m/l)^2 < 1 := by rw [div_pow,div_lt_one (by positivity),lsq]; linarith
  have bd := abs_lt_of_sq_lt_sq' (small.trans_eq (one_pow 2).symm) zero_le_one
  have hα : ang a b c ∈ Ioo 0 π := by
    rw [hang]
    refine ⟨arccos_pos.mpr bd.2,lt_of_le_of_ne (arccos_le_pi _) fun h => ?_⟩
    rw [arccos_eq_pi] at h; linarith [bd.1]
  refine ⟨hα,?_⟩
  have hc : cos (ang a b c) = m/l := by rw [hang,cos_arccos bd.1.le bd.2.le]
  have hs : sin (ang a b c) = |k|/l := by
    rw [hang,sin_arccos,← sqrt_sq (div_nonneg (abs_nonneg k) lp.le)]
    congr 1
    rw [div_pow,div_pow,sq_abs]
    field_simp
    linarith
  obtain ⟨σ,hσ,hσk⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ |k| = σ*k := by
    rcases abs_choice k with h | h
    · exact ⟨1,by norm_num,by rw [h]; ring⟩
    · exact ⟨-1,by norm_num,by rw [h]; ring⟩
  let g : Vec →ₗ[ℝ] Vec :=
    { toFun := fun x => (dot x q,σ*dot x w,dot x p)
      map_add' := fun x y => by simp only [add_dot]; ext <;> simp; ring
      map_smul' := fun r x => by simp only [smul_dot]; ext <;> simp; ring }
  have iso : ∀ x, dot (g x) (g x) = dot x x := by
    intro x
    have e := congrArg (fun y => dot x y) (expand p q x)
    change dot x (dot w w • x) = dot x (dot x w • w + _ + _) at e
    rw [ww,hp,hq,hpq] at e
    simp only [dot_add,dot_smul] at e
    change dot x q*dot x q + (σ*dot x w)*(σ*dot x w) + dot x p*dot x p = _
    linear_combination -e + dot x w^2*hσ
  rw [← wedge_area hR hα,← area_invariant hR (wedge_meas _) (wedge_cone _) g iso]
  congr 1
  ext x
  have back : cross w p = q := by
    have : cross w p = dot p p • q - dot p q • p := by
      ext <;> simp [w,dot,cross] <;> ring
    rw [this,hp,hpq]; simp
  have d1 : det x c a = A*(k*dot x q - m*dot x w) := by
    have : det x c a = A*(k*dot x (cross w p) - m*dot x w) := by
      simp [det,dot,cross,a,c,w]; ring
    rw [this,back]
  have d2 : det x a b = A*U*dot x w := by simp [det,dot,cross,a,b,w]; ring
  change 0 < det x c a*det x a b ↔
    0 < σ*dot x w*(sin (ang a b c)*dot x q-cos (ang a b c)*(σ*dot x w))
  rw [d1,d2,hs,hc,hσk]
  have e : A*(k*dot x q - m*dot x w)*(A*U*dot x w) = (A^2*U*l) *
      (σ*dot x w*(σ*k/l*dot x q-m/l*(σ*dot x w))) := by
    field_simp
    linear_combination -(dot x w*(k*dot x q-m*dot x w))*hσ
  rw [e]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- geo.surfaces.girard.proof, step 1. The two opposite pieces have together the area
`4αR²`. -/
theorem lune {R : ℝ} (hR : 0 < R) {a b c : Vec} (hd : det a b c ≠ 0) :
    ang a b c ∈ Ioo 0 π ∧ area R (pair a b c) = 4*ang a b c*R^2 := by
  have posOf {x : Vec} (h : x ≠ 0) : 0 < √(dot x x) :=
    sqrt_pos.mpr (lt_of_le_of_ne (dot_nonneg _) fun e => h (dot_eq_zero e.symm))
  have ha : a ≠ 0 := by rintro rfl; simp [det,dot] at hd
  have unit {x : Vec} (h : x ≠ 0) : dot ((√(dot x x))⁻¹•x) ((√(dot x x))⁻¹•x) = 1 := by
    have := posOf h
    rw [dot_smul,smul_dot]
    nth_rw 3 [← sq_sqrt (dot_nonneg x)]
    field_simp
  let A := √(dot a a)
  have hA : 0 < A := posOf ha
  let p := A⁻¹•a
  have hp : dot p p = 1 := unit ha
  have ea : A•p = a := by simp only [p,smul_smul,mul_inv_cancel₀ hA.ne',one_smul]
  let u := b - dot b p • p
  have hu : u ≠ 0 := by
    intro h
    have e : b = (dot b p*A⁻¹)•a := by rw [mul_smul]; exact sub_eq_zero.mp h
    apply hd
    rw [e]; simp [det,dot,cross]; ring
  let U := √(dot u u)
  have hU : 0 < U := posOf hu
  let q := U⁻¹•u
  have hq : dot q q = 1 := unit hu
  have eq : U•q = u := by simp only [q,smul_smul,mul_inv_cancel₀ hU.ne',one_smul]
  have pu : dot p u = 0 := by
    have : dot p u = dot b p - dot b p * dot p p := by simp [u,dot]; ring
    rw [this,hp]; ring
  have hpq : dot p q = 0 := by simp only [q,dot_smul,pu,mul_zero]
  have eb : b = dot b p•p+U•q := by rw [eq]; simp [u]
  have ec : c = dot c p•p+(dot c q•q+dot c (cross p q)•cross p q) := by
    have e := expand p q c
    rw [lagrange,hp,hq,hpq,dot_comm q p,hpq] at e
    have : c = dot c (cross p q)•cross p q + dot c p•p + dot c q•q := by simpa using e
    rw [add_comm (dot c q•q),← add_assoc,add_comm (dot c p•p)]
    exact this
  have hk : dot c (cross p q) ≠ 0 := by
    intro h
    apply hd
    rw [h] at ec
    rw [eb,ec,← ea]
    simp [det,dot,cross]; ring
  have main := lune_frame hR hp hq hpq (r := dot b p) (s := dot c p) (m := dot c q) hA hU hk
  dsimp only at main
  rwa [ea,← eb,← ec] at main

/-! ### Step 2: counting -/

/-- The triangle on the sphere of radius `R`. -/
def triangle (R : ℝ) (a b c : Vec) : Set Vec :=
  {x | dot x x = R^2 ∧ ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ x = r•a+s•b+t•c}

/-- The planes in which a coordinate is zero have no volume. -/
lemma plane_null {b c : Vec} {a : Vec} (h : det a b c ≠ 0) :
    volume {x | det x b c = 0} = 0 := by
  let f : Vec →ₗ[ℝ] ℝ :=
    { toFun := fun x => det x b c
      map_add' := fun x y => add_dot _ _ _
      map_smul' := fun r x => smul_dot _ _ _ }
  refine Measure.addHaar_submodule volume (LinearMap.ker f) fun e => h ?_
  have : a ∈ LinearMap.ker f := e ▸ Submodule.mem_top
  exact this

/-- A point outside the planes lies in all three double pieces if its coordinates have equal
signs, and otherwise in exactly one. -/
lemma multiplicity {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ((if 0 < v*w then (1:ℝ) else 0) + (if 0 < w*u then 1 else 0) + (if 0 < u*v then 1 else 0)) =
      1 + 2*((if 0 < u ∧ 0 < v ∧ 0 < w then 1 else 0) +
        (if u < 0 ∧ v < 0 ∧ w < 0 then 1 else 0)) := by
  rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2 <;>
    rcases lt_or_gt_of_ne hw with h3 | h3 <;>
    simp [mul_pos_iff,h1,h2,h3,h1.not_gt,h2.not_gt,h3.not_gt] <;> norm_num

/-- Independent vectors have a determinant that is not zero. -/
lemma det_ne {a b c : Vec} (li : LinearIndependent ℝ ![a,b,c]) : det a b c ≠ 0 := by
  intro h
  have rel : ∀ x, det x b c = 0 := by
    intro x
    have e := cramer a b c x
    rw [h,zero_smul] at e
    have := Fintype.linearIndependent_iff.mp li ![det x b c,det x c a,det x a b]
      (by simpa [Fin.sum_univ_three] using e.symm) 0
    simpa using this
  have z : cross b c = 0 := dot_eq_zero (rel (cross b c))
  have two : LinearIndependent ℝ ![b,c] := by
    have := li.comp ![1,2] (by decide)
    convert this using 1
    ext i <;> fin_cases i <;> rfl
  have := (independent_iff b c).mp two
  rw [z] at this
  simp [dot] at this

/-- geo.surfaces.girard.proof. The angles lie in `(0,π)`, the triangle is a Borel set, and its
area is `R²(α+β+γ-π)`. The first two parts say what the area is: that of the patch of longitude
and colatitude, which is injective and misses only half a great circle. Only the rays of `a,b,c`
matter, so they need not lie on the sphere. -/
theorem girard {R : ℝ} (hR : 0 < R) {a b c : Vec} (li : LinearIndependent ℝ ![a,b,c]) :
    Patch (S R) Q ∧ BijOn (S R) Q {x | dot x x = R^2 ∧ ¬(x.2.1 = 0 ∧ x.1 ≤ 0)} ∧
    ang a b c ∈ Ioo 0 π ∧ ang b c a ∈ Ioo 0 π ∧ ang c a b ∈ Ioo 0 π ∧
    MeasurableSet (triangle R a b c) ∧
    area R (triangle R a b c) = R^2*(ang a b c + ang b c a + ang c a b - π) := by
  have hd := det_ne li
  have hd2 : det b c a ≠ 0 := by rwa [det_cycle]
  have hd3 : det c a b ≠ 0 := by rwa [det_cycle]
  obtain ⟨ha,la⟩ := lune hR hd
  obtain ⟨hb,lb⟩ := lune hR hd2
  obtain ⟨hc,lc⟩ := lune hR hd3
  let Δ := det a b c
  let u (x : Vec) := Δ*det x b c
  let v (x : Vec) := Δ*det x c a
  let w (x : Vec) := Δ*det x a b
  have cu : Continuous u := continuous_const.mul (det_cont b c)
  have cv : Continuous v := continuous_const.mul (det_cont c a)
  have cw : Continuous w := continuous_const.mul (det_cont a b)
  have su (r x) : u (r•x) = r*u x := by simp only [u,det_smul]; ring
  have sv (r x) : v (r•x) = r*v x := by simp only [v,det_smul]; ring
  have sw (r x) : w (r•x) = r*w x := by simp only [w,det_smul]; ring
  have z0 : Continuous fun _ : Vec => (0:ℝ) := continuous_const
  let P : Set Vec := {x | 0 < u x ∧ 0 < v x ∧ 0 < w x}
  let P' : Set Vec := {x | u x < 0 ∧ v x < 0 ∧ w x < 0}
  let C : Set Vec := {x | 0 ≤ u x ∧ 0 ≤ v x ∧ 0 ≤ w x}
  have mP : MeasurableSet P := ((isOpen_lt z0 cu).inter
    ((isOpen_lt z0 cv).inter (isOpen_lt z0 cw))).measurableSet
  have mP' : MeasurableSet P' := ((isOpen_lt cu z0).inter
    ((isOpen_lt cv z0).inter (isOpen_lt cw z0))).measurableSet
  have mC : MeasurableSet C := ((isClosed_le z0 cu).inter
    ((isClosed_le z0 cv).inter (isClosed_le z0 cw))).measurableSet
  have kP : Cone P := by
    intro r hr x
    change (0 < _ ∧ 0 < _ ∧ 0 < _) ↔ (0 < _ ∧ 0 < _ ∧ 0 < _)
    rw [su,sv,sw,mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr]
  have kP' : Cone P' := by
    intro r hr x
    change (_ < _ ∧ _ < _ ∧ _ < _) ↔ (_ < _ ∧ _ < _ ∧ _ < _)
    have k (y : ℝ) : r*y < 0 ↔ y < 0 := by
      rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left hr,neg_pos]
    rw [su,sv,sw,k,k,k]
  have kC : Cone C := by
    intro r hr x
    change (0 ≤ _ ∧ 0 ≤ _ ∧ 0 ≤ _) ↔ (0 ≤ _ ∧ 0 ≤ _ ∧ 0 ≤ _)
    rw [su,sv,sw,mul_nonneg_iff_of_pos_left hr,mul_nonneg_iff_of_pos_left hr,
      mul_nonneg_iff_of_pos_left hr]
  -- The triangle is the part of the sphere in the closed cone.
  have hT : triangle R a b c = {x | dot x x = R^2} ∩ C := by
    ext x
    have dsq : 0 < Δ^2 := sq_pos_of_ne_zero hd
    constructor
    · rintro ⟨h,r,s,t,hr,hs,ht,rfl⟩
      refine ⟨h,?_⟩
      have e1 : u (r•a+s•b+t•c) = Δ^2*r := by simp [u,Δ,det,dot,cross]; ring
      have e2 : v (r•a+s•b+t•c) = Δ^2*s := by simp [v,Δ,det,dot,cross]; ring
      have e3 : w (r•a+s•b+t•c) = Δ^2*t := by simp [w,Δ,det,dot,cross]; ring
      exact ⟨by rw [e1]; positivity,by rw [e2]; positivity,by rw [e3]; positivity⟩
    · rintro ⟨h,h1,h2,h3⟩
      refine ⟨h,u x/Δ^2,v x/Δ^2,w x/Δ^2,by positivity,by positivity,by positivity,?_⟩
      have e := congrArg (fun y => Δ⁻¹•y) (cramer a b c x)
      change Δ⁻¹•Δ•x = _ at e
      have k (y : ℝ) : Δ*y/Δ^2 = Δ⁻¹*y := by field_simp
      rw [smul_smul,inv_mul_cancel₀ hd,one_smul,smul_add,smul_add,smul_smul,smul_smul,
        smul_smul] at e
      simp only [u,v,w,k]
      exact e
  have mT : MeasurableSet (triangle R a b c) := by
    rw [hT]; exact (isClosed_eq dot_cont continuous_const).measurableSet.inter mC
  have aT : area R (triangle R a b c) = area R C := by
    have : S R ⁻¹' triangle R a b c = S R ⁻¹' C := by
      rw [hT]; ext p; simp [S_sq]
    unfold area; rw [this]
  -- Outside the planes no coordinate is zero.
  have off : ∀ᵐ x ∂(volume.restrict B), u x ≠ 0 ∧ v x ≠ 0 ∧ w x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have n1 := measure_eq_zero_iff_ae_notMem.mp (plane_null hd)
    have n2 := measure_eq_zero_iff_ae_notMem.mp (plane_null hd2)
    have n3 := measure_eq_zero_iff_ae_notMem.mp (plane_null hd3)
    filter_upwards [n1,n2,n3] with x h1 h2 h3
    exact ⟨mul_ne_zero hd h1,mul_ne_zero hd h2,mul_ne_zero hd h3⟩
  -- The triangle and its opposite have the same area.
  have opp : area R P' = area R P := by
    rw [← area_invariant hR mP kP (-LinearMap.id) fun x => by simp [dot]]
    congr 1
    ext x
    have e (f : Vec → ℝ) (hf : ∀ r x, f (r•x) = r*f x) : f (-x) = -f x := by
      rw [← neg_one_smul ℝ x,hf]; ring
    change (_ ∧ _ ∧ _) ↔ (0 < u (-x) ∧ 0 < v (-x) ∧ 0 < w (-x))
    rw [e u su,e v sv,e w sw,neg_pos,neg_pos,neg_pos]
  have fin : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact B_fin.lt_top⟩
  have toInt {A : Set Vec} (hA : MeasurableSet A) (k : Cone A) :
      area R A = 3*R^2*∫ x in B, A.indicator (fun _ => (1:ℝ)) x := by
    rw [area_cone hR hA k,integral_indicator_const _ hA,measureReal_restrict_apply hA]
    simp
  have ii {A : Set Vec} (hA : MeasurableSet A) :
      Integrable (A.indicator fun _ => (1:ℝ)) (volume.restrict B) :=
    (integrable_const 1).indicator hA
  have closed : area R C = area R P := by
    rw [toInt mC kC,toInt mP kP]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [off] with x hx
    have : x ∈ C ↔ x ∈ P := by
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
      rw [lt_iff_le_and_ne,lt_iff_le_and_ne,lt_iff_le_and_ne]
      simp [hx.1.symm,hx.2.1.symm,hx.2.2.symm]
    simp [indicator,this]
  have count : area R (pair a b c) + area R (pair b c a) + area R (pair c a b) =
      area R univ + 2*(area R P + area R P') := by
    rw [toInt (pair_meas a b c) (pair_cone a b c),toInt (pair_meas b c a) (pair_cone b c a),
      toInt (pair_meas c a b) (pair_cone c a b),toInt mP kP,toInt mP' kP',
      toInt MeasurableSet.univ (fun r _ x => by simp)]
    rw [← mul_add,← mul_add,← mul_add,mul_left_comm,← mul_add]
    congr 1
    let I (A : Set Vec) (x : Vec) : ℝ := A.indicator (fun _ => 1) x
    have i1 : Integrable (I (pair a b c)) (volume.restrict B) := ii (pair_meas a b c)
    have i2 : Integrable (I (pair b c a)) (volume.restrict B) := ii (pair_meas b c a)
    have i3 : Integrable (I (pair c a b)) (volume.restrict B) := ii (pair_meas c a b)
    have i4 : Integrable (I univ) (volume.restrict B) := ii MeasurableSet.univ
    have i5 : Integrable (I P) (volume.restrict B) := ii mP
    have i6 : Integrable (I P') (volume.restrict B) := ii mP'
    have left : ∫ x in B, (I (pair a b c) x + I (pair b c a) x + I (pair c a b) x) =
        (∫ x in B, I (pair a b c) x) + (∫ x in B, I (pair b c a) x) +
          ∫ x in B, I (pair c a b) x := by
      rw [integral_add (i1.fun_add i2) i3,integral_add i1 i2]
    have right : ∫ x in B, (I univ x + 2*(I P x + I P' x)) =
        (∫ x in B, I univ x) + 2*((∫ x in B, I P x) + ∫ x in B, I P' x) := by
      rw [integral_add i4 ((i5.fun_add i6).const_mul 2),integral_const_mul,integral_add i5 i6]
    refine left.symm.trans (Eq.trans ?_ right)
    refine integral_congr_ae ?_
    filter_upwards [off] with x hx
    have dsq : 0 < Δ^2 := sq_pos_of_ne_zero hd
    have m := multiplicity hx.1 hx.2.1 hx.2.2
    have e1 : x ∈ pair a b c ↔ 0 < v x*w x := by
      change 0 < det x c a*det x a b ↔ _
      rw [show v x*w x = Δ^2*(det x c a*det x a b) by simp only [v,w]; ring]
      exact (mul_pos_iff_of_pos_left dsq).symm
    have e2 : x ∈ pair b c a ↔ 0 < w x*u x := by
      change 0 < det x a b*det x b c ↔ _
      rw [show w x*u x = Δ^2*(det x a b*det x b c) by simp only [w,u]; ring]
      exact (mul_pos_iff_of_pos_left dsq).symm
    have e3 : x ∈ pair c a b ↔ 0 < u x*v x := by
      change 0 < det x b c*det x c a ↔ _
      rw [show u x*v x = Δ^2*(det x b c*det x c a) by simp only [u,v]; ring]
      exact (mul_pos_iff_of_pos_left dsq).symm
    have e4 : x ∈ P ↔ 0 < u x ∧ 0 < v x ∧ 0 < w x := Iff.rfl
    have e5 : x ∈ P' ↔ u x < 0 ∧ v x < 0 ∧ w x < 0 := Iff.rfl
    simp only [I,indicator,e1,e2,e3,e4,e5,mem_univ,ite_true]
    convert m
  refine ⟨S_patch hR,S_bij hR,ha,hb,hc,mT,?_⟩
  rw [la,lb,lc,whole,opp] at count
  rw [aT,closed]
  linarith

end
end Arche.Lessons.Surfaces.Girard
