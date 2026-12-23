import Arche.Lessons.Surfaces.Girard

/-! Euler's formula for cones that fill the space, by Legendre's argument. Finitely many cones
over triangles cover the space and overlap only in sets of volume zero. The areas on the unit
sphere add up to `4π`. The angles around each ray through a corner add up to `2π`. -/

namespace Arche.Lessons.Surfaces.Legendre
open Real Set Filter Topology MeasureTheory Shared Sphere Girard
open scoped Pointwise
noncomputable section

/-- The closed cone over the triangle with the corners `a,b,c`. -/
def cone (a b c : Vec) : Set Vec :=
  {x | ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ x = r•a+s•b+t•c}
/-- The part of the space between the half planes of `b` and `c` at the axis `a`. -/
def between (a b c : Vec) : Set Vec := {x | 0 ≤ det a b c*det x c a ∧ 0 ≤ det a b c*det x a b}
/-- The half space of `a` at the plane of `b` and `c`. -/
def side (a b c : Vec) : Set Vec := {x | 0 ≤ det a b c*det x b c}

lemma cone_cycle (a b c : Vec) : cone b c a = cone a b c := by
  ext x; constructor
  · rintro ⟨r,s,t,hr,hs,ht,rfl⟩; exact ⟨t,r,s,ht,hr,hs,by abel⟩
  · rintro ⟨r,s,t,hr,hs,ht,rfl⟩; exact ⟨s,t,r,hs,ht,hr,by abel⟩

lemma cone_iff {a b c : Vec} (hd : det a b c ≠ 0) (x : Vec) : x ∈ cone a b c ↔
    0 ≤ det a b c*det x b c ∧ 0 ≤ det a b c*det x c a ∧ 0 ≤ det a b c*det x a b := by
  have dsq : 0 < det a b c^2 := sq_pos_of_ne_zero hd
  constructor
  · rintro ⟨r,s,t,hr,hs,ht,rfl⟩
    have e1 : det a b c*det (r•a+s•b+t•c) b c = det a b c^2*r := by simp [det,dot,cross]; ring
    have e2 : det a b c*det (r•a+s•b+t•c) c a = det a b c^2*s := by simp [det,dot,cross]; ring
    have e3 : det a b c*det (r•a+s•b+t•c) a b = det a b c^2*t := by simp [det,dot,cross]; ring
    rw [e1,e2,e3]
    exact ⟨by positivity,by positivity,by positivity⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨det a b c*det x b c/det a b c^2,det a b c*det x c a/det a b c^2,
      det a b c*det x a b/det a b c^2,by positivity,by positivity,by positivity,?_⟩
    have e := congrArg (fun y => (det a b c)⁻¹•y) (cramer a b c x)
    change (det a b c)⁻¹•det a b c•x = _ at e
    have k (y : ℝ) : det a b c*y/det a b c^2 = (det a b c)⁻¹*y := by field_simp
    rw [smul_smul,inv_mul_cancel₀ hd,one_smul,smul_add,smul_add,smul_smul,smul_smul,
      smul_smul] at e
    simp only [k]
    exact e

lemma side_closed (a b c : Vec) : IsClosed (side a b c) :=
  isClosed_le continuous_const (continuous_const.mul (det_cont b c))
lemma between_closed (a b c : Vec) : IsClosed (between a b c) :=
  (isClosed_le continuous_const (continuous_const.mul (det_cont c a))).inter
    (isClosed_le continuous_const (continuous_const.mul (det_cont a b)))
lemma cone_eq {a b c : Vec} (hd : det a b c ≠ 0) :
    cone a b c = side a b c ∩ between a b c := by ext x; exact cone_iff hd x
lemma cone_closed {a b c : Vec} (hd : det a b c ≠ 0) : IsClosed (cone a b c) := by
  rw [cone_eq hd]; exact (side_closed a b c).inter (between_closed a b c)

lemma cone_isCone (a b c : Vec) : Cone (cone a b c) := by
  intro r hr x
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,e⟩
    refine ⟨r⁻¹*u,r⁻¹*v,r⁻¹*w,by positivity,by positivity,by positivity,?_⟩
    have := congrArg (fun y => r⁻¹•y) e
    simpa [smul_smul,hr.ne',smul_add] using this
  · rintro ⟨u,v,w,hu,hv,hw,rfl⟩
    exact ⟨r*u,r*v,r*w,by positivity,by positivity,by positivity,by
      simp only [smul_add,smul_smul]⟩

/-! ### Volumes in the unit ball -/

lemma ball_volume : volume.real B = 4*π/3 := by
  have h := area_cone (R := 1) one_pos MeasurableSet.univ (fun r _ x => by simp)
  rw [whole,univ_inter] at h
  linarith

/-- Girard's theorem for the cone. -/
lemma cone_volume {a b c : Vec} (hd : det a b c ≠ 0) (li : LinearIndependent ℝ ![a,b,c]) :
    3*volume.real (cone a b c ∩ B) = ang a b c+ang b c a+ang c a b-π := by
  have g := (girard (R := 1) one_pos li).2.2.2.2.2.2
  have e : area 1 (triangle 1 a b c) = area 1 (cone a b c) := by
    have : S 1 ⁻¹' triangle 1 a b c = S 1 ⁻¹' cone a b c := by
      ext p
      change (dot _ _ = _ ∧ _) ↔ _
      rw [S_sq]; exact and_iff_right rfl
    unfold area; rw [this]
  rw [e,area_cone one_pos (cone_closed hd).measurableSet (cone_isCone a b c)] at g
  linarith

lemma neg_volume {A : Set Vec} : volume.real ((fun x => -x) ⁻¹' A ∩ B) = volume.real (A ∩ B) := by
  have e : (fun x : Vec => -x) ⁻¹' A ∩ B = (fun x : Vec => -x) ⁻¹' (A ∩ B) := by
    ext x
    change _ ∧ dot x x < 1 ↔ _ ∧ dot (-x) (-x) < 1
    rw [dot_neg,neg_dot,neg_neg]; rfl
  rw [e,Measure.real,Measure.real]
  congr 1
  exact Measure.measure_preimage_neg volume _

lemma finB (A : Set Vec) : volume (A ∩ B) ≠ ⊤ :=
  ne_top_of_le_ne_top B_fin (measure_mono inter_subset_right)

/-- The part between two half planes has the share `α/2π` of the ball. -/
lemma between_volume {a b c : Vec} (hd : det a b c ≠ 0) :
    volume.real (between a b c ∩ B) = 2/3*ang a b c := by
  have h := (lune (R := 1) one_pos hd).2
  rw [area_cone one_pos (pair_meas a b c) (pair_cone a b c)] at h
  let Δ := det a b c
  let N : Set Vec := {x | det x c a = 0} ∪ {x | det x a b = 0}
  have nul : volume N = 0 := measure_union_null
    (plane_null (a := b) (by rwa [det_cycle])) (plane_null (a := c) (by rwa [det_cycle,det_cycle]))
  let I : Set Vec := {x | 0 < Δ*det x c a ∧ 0 < Δ*det x a b}
  let J : Set Vec := (fun x => -x) ⁻¹' I
  have mI : MeasurableSet I := ((isOpen_lt (continuous_const (y := (0:ℝ)))
    (continuous_const.mul (det_cont c a))).inter (isOpen_lt (continuous_const (y := (0:ℝ)))
    (continuous_const.mul (det_cont a b)))).measurableSet
  have mJ : MeasurableSet J := measurable_neg mI
  have dn (x b c : Vec) : det (-x) b c = -det x b c := neg_dot _ _
  have dsq : 0 < Δ^2 := sq_pos_of_ne_zero hd
  have split : pair a b c = I ∪ J := by
    ext x
    change 0 < det x c a*det x a b ↔ (_ ∧ _) ∨ (0 < Δ*det (-x) c a ∧ 0 < Δ*det (-x) a b)
    rw [dn,dn,← mul_pos_iff_of_pos_left dsq,show Δ^2*(det x c a*det x a b) =
      (Δ*det x c a)*(Δ*det x a b) by ring,mul_pos_iff,mul_neg,mul_neg,neg_pos,neg_pos]
  have dis : Disjoint (I ∩ B) (J ∩ B) := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨h1,-⟩,-⟩ ⟨⟨h2,-⟩,-⟩
    change 0 < Δ*det (-x) c a at h2
    rw [dn] at h2; linarith
  have eJ : volume.real (J ∩ B) = volume.real (I ∩ B) := neg_volume
  have eI : volume.real (between a b c ∩ B) = volume.real (I ∩ B) := by
    apply measureReal_congr
    have off := measure_eq_zero_iff_ae_notMem.mp nul
    filter_upwards [off] with x hx
    have hx1 : det x c a ≠ 0 := fun h => hx (Or.inl h)
    have hx2 : det x a b ≠ 0 := fun h => hx (Or.inr h)
    have : x ∈ between a b c ↔ x ∈ I := by
      have a1 : (0 ≤ Δ*det x c a ↔ 0 < Δ*det x c a) :=
        ⟨fun h => lt_of_le_of_ne h (mul_ne_zero hd hx1).symm,le_of_lt⟩
      have a2 : (0 ≤ Δ*det x a b ↔ 0 < Δ*det x a b) :=
        ⟨fun h => lt_of_le_of_ne h (mul_ne_zero hd hx2).symm,le_of_lt⟩
      exact and_congr a1 a2
    exact and_congr_left fun _ => this
  rw [split,union_inter_distrib_right,measureReal_union dis (mJ.inter B_open.measurableSet)
    (finB _) (finB _),eJ] at h
  rw [eI]
  linarith

/-- A half space contains half of the ball. -/
lemma side_volume {a b c : Vec} (hd : det a b c ≠ 0) :
    volume.real (side a b c ∩ B) = volume.real B/2 := by
  let J : Set Vec := (fun x => -x) ⁻¹' side a b c
  have mJ : MeasurableSet J := measurable_neg (side_closed a b c).measurableSet
  have dn (x b c : Vec) : det (-x) b c = -det x b c := neg_dot _ _
  have eJ : volume.real (J ∩ B) = volume.real (side a b c ∩ B) := neg_volume
  have cov : B = (side a b c ∩ B) ∪ (J ∩ B) := by
    rw [← union_inter_distrib_right]
    symm
    rw [inter_eq_right]
    intro x _
    rcases le_total 0 (det a b c*det x b c) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change 0 ≤ det a b c*det (-x) b c
      rw [dn]; linarith
  have nul : volume ((side a b c ∩ B) ∩ (J ∩ B)) = 0 := by
    refine measure_mono_null ?_ (plane_null hd)
    rintro x ⟨⟨h1,-⟩,⟨h2,-⟩⟩
    change 0 ≤ det a b c*det x b c at h1
    change 0 ≤ det a b c*det (-x) b c at h2
    rw [dn] at h2
    exact (mul_eq_zero.mp (by linarith : det a b c*det x b c = 0)).resolve_left hd
  have u := measureReal_union₀ (mJ.inter B_open.measurableSet).nullMeasurableSet nul
    (finB (side a b c)) (finB J)
  rw [← cov,eJ] at u
  linarith

/-! ### Small balls around a point -/

/-- The ball around `p` with the radius `ε`. -/
def near (p : Vec) (ε : ℝ) : Set Vec := {x | dot (x-p) (x-p) < ε^2}

lemma near_volume {A : Set Vec} {p : Vec} {ε : ℝ} (hε : 0 < ε)
    (inv : ∀ y, p+ε•y ∈ A ↔ y ∈ A) : volume.real (A ∩ near p ε) = ε^3*volume.real (A ∩ B) := by
  have e : ε • (A ∩ B) = (fun y => p+y) ⁻¹' (A ∩ near p ε) := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hε.ne']
    have h := inv (ε⁻¹•y)
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul] at h
    have h2 : ε⁻¹•y ∈ B ↔ p+y ∈ near p ε := by
      change dot (ε⁻¹•y) (ε⁻¹•y) < 1 ↔ dot (p+y-p) (p+y-p) < ε^2
      rw [add_sub_cancel_left,dot_smul,smul_dot,← mul_assoc,← mul_inv,inv_mul_lt_iff₀ (by positivity),
        mul_one,pow_two]
    exact and_congr h.symm h2
  have m := measure_preimage_add volume p (A ∩ near p ε)
  rw [← e,Measure.addHaar_smul] at m
  have fr : Module.finrank ℝ Vec = 3 := by simp [Vec,Module.finrank_prod]
  rw [Measure.real,← m,ENNReal.toReal_mul,fr,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity)]
  rfl

/-- Every neighbourhood of `p` contains such a ball. -/
lemma near_small {p : Vec} {A : Set Vec} (hA : A ∈ 𝓝 p) : ∀ᶠ ε in 𝓝[>] (0:ℝ), near p ε ⊆ A := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hA
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε x hx
  apply sub
  change dot (x-p) (x-p) < ε^2 at hx
  unfold dot at hx
  rw [mem_ball_iff_norm]
  refine lt_of_le_of_lt ?_ hε.2
  rw [Prod.norm_def,Prod.norm_def]
  have hp := hε.1.le
  refine max_le ?_ (max_le ?_ ?_) <;> rw [Real.norm_eq_abs] <;> refine abs_le_of_sq_le_sq ?_ hp <;>
    nlinarith [sq_nonneg (x-p).1,sq_nonneg (x-p).2.1,sq_nonneg (x-p).2.2]

/-- Near a corner the cone is the part between the two half planes. -/
lemma corner_volume {a b c : Vec} (hd : det a b c ≠ 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    volume.real (cone a b c ∩ near a ε) = ε^3*(2/3*ang a b c) := by
  have pos : {x | 0 < det a b c*det x b c} ∈ 𝓝 a :=
    (isOpen_lt continuous_const (continuous_const.mul (det_cont b c))).mem_nhds
      (mul_self_pos.mpr hd)
  filter_upwards [near_small pos,self_mem_nhdsWithin] with ε h hε
  have e : cone a b c ∩ near a ε = between a b c ∩ near a ε := by
    rw [cone_eq hd]
    ext x
    have m : x ∈ near a ε → x ∈ side a b c := fun k =>
      le_of_lt (show 0 < det a b c*det x b c from h k)
    exact ⟨fun k => ⟨k.1.2,k.2⟩,fun k => ⟨⟨m k.2,k.1⟩,k.2⟩⟩
  rw [e,near_volume hε,between_volume hd]
  intro y
  have e1 : det (a+ε•y) c a = ε*det y c a := by simp [det,dot,cross]; ring
  have e2 : det (a+ε•y) a b = ε*det y a b := by simp [det,dot,cross]; ring
  have hε' : 0 < ε := hε
  change (0 ≤ det a b c*det (a+ε•y) c a ∧ 0 ≤ det a b c*det (a+ε•y) a b) ↔
    (0 ≤ det a b c*det y c a ∧ 0 ≤ det a b c*det y a b)
  rw [e1,e2,mul_left_comm,mul_left_comm (det a b c) ε,mul_nonneg_iff_of_pos_left hε',
    mul_nonneg_iff_of_pos_left hε']

/-- Near a point inside a side the cone is a half space. -/
lemma edge_volume {a b c : Vec} (hd : det a b c ≠ 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    volume.real (cone a b c ∩ near (b+c) ε) = ε^3*(volume.real B/2) := by
  have dsq : 0 < det a b c^2 := sq_pos_of_ne_zero hd
  have pos1 : {x | 0 < det a b c*det x c a} ∈ 𝓝 (b+c) :=
    (isOpen_lt continuous_const (continuous_const.mul (det_cont c a))).mem_nhds (by
      change 0 < det a b c*det (b+c) c a
      have : det a b c*det (b+c) c a = det a b c^2 := by simp [det,dot,cross]; ring
      rwa [this])
  have pos2 : {x | 0 < det a b c*det x a b} ∈ 𝓝 (b+c) :=
    (isOpen_lt continuous_const (continuous_const.mul (det_cont a b))).mem_nhds (by
      change 0 < det a b c*det (b+c) a b
      have : det a b c*det (b+c) a b = det a b c^2 := by simp [det,dot,cross]; ring
      rwa [this])
  filter_upwards [near_small pos1,near_small pos2,self_mem_nhdsWithin] with ε h1 h2 hε
  have e : cone a b c ∩ near (b+c) ε = side a b c ∩ near (b+c) ε := by
    rw [cone_eq hd]
    ext x
    have m : x ∈ near (b+c) ε → x ∈ between a b c := fun k =>
      ⟨le_of_lt (show 0 < det a b c*det x c a from h1 k),
        le_of_lt (show 0 < det a b c*det x a b from h2 k)⟩
    exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,m k.2⟩,k.2⟩⟩
  rw [e,near_volume hε,side_volume hd]
  intro y
  have e1 : det (b+c+ε•y) b c = ε*det y b c := by simp [det,dot,cross]; ring
  have hε' : 0 < ε := hε
  change 0 ≤ det a b c*det (b+c+ε•y) b c ↔ 0 ≤ det a b c*det y b c
  rw [e1,mul_left_comm,mul_nonneg_iff_of_pos_left hε']

/-- Near a point outside, the cone is empty. -/
lemma outside_volume {a b c p : Vec} (hd : det a b c ≠ 0) (hp : p ∉ cone a b c) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), volume.real (cone a b c ∩ near p ε) = 0 := by
  filter_upwards [near_small ((cone_closed hd).isOpen_compl.mem_nhds hp)] with ε h
  have : cone a b c ∩ near p ε = ∅ := by
    ext x; exact ⟨fun k => h k.2 k.1,fun k => k.elim⟩
  rw [this]; simp

/-! ### Cones that fill the space -/

/-- Finitely many cones over triangles with labelled corners. They cover the space, overlap in
sets of volume zero, and a corner that lies in a cone is a corner of its triangle. -/
structure Fan (V F : Type) where
  pos : V → Vec
  tri : F → Fin 3 → V
  regular : ∀ f, det (pos (tri f 0)) (pos (tri f 1)) (pos (tri f 2)) ≠ 0
  cover : ∀ x : Vec, x ≠ 0 → ∃ f, x ∈ cone (pos (tri f 0)) (pos (tri f 1)) (pos (tri f 2))
  thin : ∀ f g, f ≠ g → volume (cone (pos (tri f 0)) (pos (tri f 1)) (pos (tri f 2)) ∩
    cone (pos (tri g 0)) (pos (tri g 1)) (pos (tri g 2))) = 0
  corner : ∀ v f, pos v ∈ cone (pos (tri f 0)) (pos (tri f 1)) (pos (tri f 2)) → ∃ i, tri f i = v

namespace Fan
variable {V F : Type} [Fintype V] [Fintype F] (φ : Fan V F)

def c (f : F) : Set Vec := cone (φ.pos (φ.tri f 0)) (φ.pos (φ.tri f 1)) (φ.pos (φ.tri f 2))
/-- The angle of the spherical triangle at the corner `i`. -/
def α (f : F) (i : Fin 3) : ℝ :=
  ang (φ.pos (φ.tri f i)) (φ.pos (φ.tri f (i+1))) (φ.pos (φ.tri f (i+2)))

omit [Fintype V] [Fintype F] in
lemma det_i (f : F) (i : Fin 3) :
    det (φ.pos (φ.tri f i)) (φ.pos (φ.tri f (i+1))) (φ.pos (φ.tri f (i+2))) ≠ 0 := by
  have h := φ.regular f
  fin_cases i
  · exact h
  · change det (φ.pos (φ.tri f 1)) (φ.pos (φ.tri f 2)) (φ.pos (φ.tri f 0)) ≠ 0
    rwa [det_cycle]
  · change det (φ.pos (φ.tri f 2)) (φ.pos (φ.tri f 0)) (φ.pos (φ.tri f 1)) ≠ 0
    rwa [det_cycle,det_cycle]
omit [Fintype V] [Fintype F] in
lemma cone_i (f : F) (i : Fin 3) :
    cone (φ.pos (φ.tri f i)) (φ.pos (φ.tri f (i+1))) (φ.pos (φ.tri f (i+2))) = φ.c f := by
  fin_cases i
  · rfl
  · exact cone_cycle _ _ _
  · exact (cone_cycle _ _ _).trans (cone_cycle _ _ _)

omit [Fintype V] [Fintype F] in
lemma tri_inj (f : F) : Function.Injective (φ.tri f) := by
  have h := φ.regular f
  have z1 (a b : Vec) : det a a b = 0 := by simp [det,dot,cross]; ring
  have z2 (a b : Vec) : det a b a = 0 := by simp [det,dot,cross]; ring
  have z3 (a b : Vec) : det a b b = 0 := by simp [det,dot,cross]; ring
  have h01 : φ.tri f 0 ≠ φ.tri f 1 := fun e => h (by rw [e]; exact z1 _ _)
  have h02 : φ.tri f 0 ≠ φ.tri f 2 := fun e => h (by rw [e]; exact z2 _ _)
  have h12 : φ.tri f 1 ≠ φ.tri f 2 := fun e => h (by rw [e]; exact z3 _ _)
  intro i j e
  fin_cases i <;> fin_cases j
  exacts [rfl,(h01 e).elim,(h02 e).elim,(h01 e.symm).elim,rfl,(h12 e).elim,(h02 e.symm).elim,
    (h12 e.symm).elim,rfl]

omit [Fintype V] in
/-- The volumes of the pieces add up. -/
lemma tiles {A : Set Vec} (hA : MeasurableSet A) (fin : volume A ≠ ⊤) :
    ∑ f, volume.real (φ.c f ∩ A) = volume.real A := by
  have cov : volume.real A = volume.real (⋃ f, φ.c f ∩ A) := by
    apply measureReal_congr
    have n0 : volume ({0} : Set Vec) = 0 := by
      change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) _ = 0
      exact measure_singleton 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp n0] with x hx
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨f,hf⟩ := φ.cover x hx
      exact mem_iUnion.mpr ⟨f,hf,h⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp h
      exact hf.2
  have un := measure_iUnion₀ (μ := volume) (f := fun f => φ.c f ∩ A)
    (fun f g h => measure_mono_null
      (inter_subset_inter inter_subset_left inter_subset_left) (φ.thin f g h))
    fun f => ((cone_closed (φ.regular f)).measurableSet.inter hA).nullMeasurableSet
  rw [cov,Measure.real,un,tsum_fintype,ENNReal.toReal_sum]
  · rfl
  · exact fun f _ => ne_top_of_le_ne_top fin (measure_mono inter_subset_right)

lemma near_fin (p : Vec) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (near p ε) ∧ volume (near p ε) ≠ ⊤ ∧
      volume.real (near p ε) = ε^3*volume.real B := by
  have m : IsOpen (near p ε) := isOpen_lt (by unfold dot; fun_prop) continuous_const
  have v := near_volume (A := univ) (p := p) hε (fun y => by simp)
  rw [univ_inter,univ_inter] at v
  refine ⟨m.measurableSet,fun h => ?_,v⟩
  rw [Measure.real,h,ENNReal.toReal_top,ball_volume] at v
  have : 0 < ε^3*(4*π/3) := by positivity
  linarith

/-- Shares of small balls: if near `p` each piece has the share `w f` of the ball, these shares
add up to one. -/
lemma shares {F : Type} [Fintype F] {V : Type} (φ : Fan V F) (p : Vec) (w : F → ℝ)
    (h : ∀ f, ∀ᶠ ε in 𝓝[>] (0:ℝ), volume.real (φ.c f ∩ near p ε) = ε^3*w f) :
    ∑ f, w f = volume.real B := by
  obtain ⟨ε,hε,pos⟩ := ((eventually_all.mpr h).and self_mem_nhdsWithin).exists
  have pos : 0 < ε := pos
  obtain ⟨m,fin,v⟩ := near_fin p pos
  have t := φ.tiles m fin
  simp only [hε] at t
  rw [← Finset.mul_sum,v] at t
  exact mul_left_cancel₀ (by positivity) t

omit [Fintype V] in
/-- Around each corner the angles add up to `2π`. -/
theorem around [DecidableEq V] (v : V) : ∑ x : F × Fin 3, (if φ.tri x.1 x.2 = v then φ.α x.1 x.2 else 0) = 2*π := by
  have s := φ.shares (φ.pos v) (fun f => 2/3*∑ i, if φ.tri f i = v then φ.α f i else 0) (by
    intro f
    by_cases h : ∃ i, φ.tri f i = v
    · obtain ⟨i,rfl⟩ := h
      have k := corner_volume (φ.det_i f i)
      rw [φ.cone_i] at k
      filter_upwards [k] with ε hε
      rw [hε]
      congr 2
      rw [Finset.sum_eq_single i]
      · simp; rfl
      · intro j _ hj
        rw [ite_eq_right fun e => hj (φ.tri_inj f e)]
      · simp
    · have out : φ.pos v ∉ φ.c f := fun k => h (φ.corner v f k)
      filter_upwards [outside_volume (φ.regular f) out] with ε hε
      refine hε.trans ?_
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h ⟨i,e⟩]
      ring)
  rw [← Finset.mul_sum,ball_volume] at s
  rw [Fintype.sum_prod_type]
  linarith

omit [Fintype V] in
/-- Around an inner point of a side there are exactly two triangles. -/
theorem two (p : Vec) (s : F → Prop) [DecidablePred s]
    (yes : ∀ f, s f → ∃ i, p = φ.pos (φ.tri f (i+1))+φ.pos (φ.tri f (i+2)))
    (no : ∀ f, ¬s f → p ∉ φ.c f) : (Finset.univ.filter s).card = 2 := by
  have h := φ.shares p (fun f => if s f then volume.real B/2 else 0) (by
    intro f
    by_cases h : s f
    · obtain ⟨i,rfl⟩ := yes f h
      have k := edge_volume (φ.det_i f i)
      rw [φ.cone_i] at k
      filter_upwards [k] with ε hε
      rw [hε]; simp [h]
    · filter_upwards [outside_volume (φ.regular f) (no f h)] with ε hε
      refine hε.trans ?_
      simp [h])
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,ball_volume] at h
  have : (((Finset.univ.filter s).card : ℕ) : ℝ) = 2 := by
    have := pi_pos
    field_simp at h
    linarith
  exact_mod_cast this

include φ in
/-- Legendre's count: `2π` for each corner, and `4π` plus `π` for each triangle. -/
theorem legendre : 2*(Fintype.card V : ℝ) = Fintype.card F+4 := by
  classical
  have t := φ.tiles B_open.measurableSet B_fin
  have each (f : F) : 3*volume.real (φ.c f ∩ B) = (∑ i, φ.α f i)-π := by
    have hd := φ.regular f
    have li : LinearIndependent ℝ ![φ.pos (φ.tri f 0),φ.pos (φ.tri f 1),φ.pos (φ.tri f 2)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have hg : g 0•φ.pos (φ.tri f 0)+g 1•φ.pos (φ.tri f 1)+g 2•φ.pos (φ.tri f 2) = 0 := hg
      generalize φ.pos (φ.tri f 0) = a at *
      generalize φ.pos (φ.tri f 1) = b at *
      generalize φ.pos (φ.tri f 2) = d at *
      have e1 : det (g 0•a+g 1•b+g 2•d) b d = g 0*det a b d := by simp [det,dot,cross]; ring
      have e2 : det (g 0•a+g 1•b+g 2•d) d a = g 1*det a b d := by simp [det,dot,cross]; ring
      have e3 : det (g 0•a+g 1•b+g 2•d) a b = g 2*det a b d := by simp [det,dot,cross]; ring
      have z (b c : Vec) : det 0 b c = 0 := by simp [det,dot]
      rw [hg,z] at e1 e2 e3
      intro i
      fin_cases i
      · exact (mul_eq_zero.mp e1.symm).resolve_right hd
      · exact (mul_eq_zero.mp e2.symm).resolve_right hd
      · exact (mul_eq_zero.mp e3.symm).resolve_right hd
    refine (cone_volume hd li).trans ?_
    rw [Fin.sum_univ_three]
    rfl
  have s1 : ∑ v, ∑ x : F × Fin 3, (if φ.tri x.1 x.2 = v then φ.α x.1 x.2 else 0) =
      ∑ x : F × Fin 3, φ.α x.1 x.2 := by
    rw [Finset.sum_comm]
    simp
  simp only [φ.around] at s1
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.sum_prod_type] at s1
  have s2 : ∑ f, ((∑ i, φ.α f i)-π) = 3*volume.real B := by
    rw [← t,Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => (each f).symm
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← s1,ball_volume] at s2
  have := pi_pos
  apply mul_left_cancel₀ this.ne'
  linarith

end Fan
end
end Arche.Lessons.Surfaces.Legendre
