import Arche.Lessons.VectorFields.SphereArea
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Filter Topology MeasureTheory
open scoped Matrix
namespace Arche.Lessons.VectorFields.SphereCount
open Squares Charts SphereArea

def north : V := ![0,0,1]

lemma top_iff {x : V} (hx : x ∈ Sphere) : x = north ↔ x 2 = 1 := by
  constructor
  · rintro rfl; rfl
  · intro h
    simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three,h] at hx
    have a : x 0 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    have b : x 1 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp [north,a,b,h]

/-- The projection `(x,y)` of a map to space. -/
def flat (f : P → V) (p : P) : P := (f p 0,f p 1)

lemma flatD {f : P → V} {p : P} (hd : DifferentiableAt ℝ f p) :
    HasFDerivAt (flat f) (((ContinuousLinearMap.proj 0).comp (fderiv ℝ f p)).prod
      ((ContinuousLinearMap.proj 1).comp (fderiv ℝ f p))) p :=
  (hasFDerivAt_pi'.mp hd.hasFDerivAt 0).prodMk (hasFDerivAt_pi'.mp hd.hasFDerivAt 1)

lemma limitRate {k : ℝ} (hk : 0 < k) :
    Tendsto (fun ε : ℝ => (2*ε+ε^2)*(1/ε-1/(k+ε))) (𝓝[>] 0) (𝓝 2) := by
  have a : Tendsto (fun ε : ℝ => 2+ε-(2*ε+ε^2)/(k+ε)) (𝓝[>] 0) (𝓝 (2+0-(2*0+0^2)/(k+0))) := by
    refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
    have : k+0 ≠ 0 := by simpa using hk.ne'
    fun_prop (disch := assumption)
  simp only [add_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
    sub_zero] at a
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he : 0 < ε := he
  field_simp

section one
variable {f : P → V} {U : Set P} (oU : IsOpen U) (hQ : Q ⊆ U) (hf : ContDiffOn ℝ 2 f U)
  (hs : ∀ p ∈ Q, f p ∈ Sphere)
include oU hQ hf

lemma flat1 {p : P} (hp : p ∈ Q) : ContDiffAt ℝ 1 (flat f) p := by
  have a := contDiffAt_pi.mp ((at2 oU hQ hf hp).of_le (m := 1) (by norm_num))
  exact (a 0).prodMk (a 1)

include hs

lemma flat_det {p : P} (hp : p ∈ Q) :
    det2 (ds (flat f) p) (dt (flat f) p) = f p 2*J f p := by
  have d := flatD ((at2 oU hQ hf hp).differentiableAt (by simp))
  obtain ⟨t1,t2⟩ := tangent oU hQ hf hs hp
  rw [J,← (cross (hs p hp) t1 t2).2.2,det2,ds,dt,d.fderiv]
  rfl

lemma height {q : P} (hq : q ∈ Q) (h : 0 < f q 2) :
    √(1-((flat f q).1^2+(flat f q).2^2)) = f q 2 := by
  have := hs q hq
  simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three] at this
  rw [show 1-((flat f q).1^2+(flat f q).2^2) = f q 2^2 by
    change 1-(f q 0^2+f q 1^2) = _; linarith]
  exact Real.sqrt_sq h.le

/-- Step 2 on one square, for the north pole. -/
theorem square (reg : ∀ p ∈ Q, f p = north → p ∈ interior Q ∧ J f p ≠ 0) :
    ∃ fin : {p | p ∈ Q ∧ f p = north}.Finite,
      Tendsto (fun ε : ℝ => (2*ε+ε^2)*∫ p in Q, J f p/(1-f p 2+ε)^2) (𝓝[>] 0)
        (𝓝 (4*Real.pi*∑ p ∈ fin.toFinset, (SignType.sign (J f p) : ℝ))) := by
  set S : Set P := {p | p ∈ Q ∧ f p = north}
  have cz : ContinuousOn (fun p => f p 2) Q := continuousOn_pi.mp (cf oU hQ hf) 2
  have cj := cJ oU hQ hf
  have hz : ∀ p ∈ S, f p 2 = 1 := fun p hp => by rw [hp.2]; rfl
  have d0 : ∀ p ∈ S, det2 (ds (flat f) p) (dt (flat f) p) ≠ 0 := fun p hp => by
    rw [flat_det oU hQ hf hs hp.1,hz p hp,one_mul]
    exact (reg p hp.1 hp.2).2
  have c1 : ∀ p ∈ S, ContDiffAt ℝ 1 (flat f) p := fun p hp => flat1 oU hQ hf hp.1
  have f0 : ∀ p ∈ S, flat f p = (0,0) := fun p hp => by
    rw [flat,hp.2]; rfl
  have cS : IsCompact S := by
    have := (cf oU hQ hf).preimage_isClosed_of_isClosed Q_compact.isClosed (isClosed_singleton (x := north))
    exact Q_compact.of_isClosed_subset this fun p hp => hp.1
  have fin : S.Finite := finite_of_isolated cS fun p hp => by
    obtain ⟨r,hr,k⟩ := chart (c1 p hp) (d0 p hp) univ_mem
    obtain ⟨W,_,c⟩ := k r hr le_rfl
    exact ⟨W,c.isOpen.mem_nhds c.mem,fun q hq hS => c.inj hq c.mem ((f0 q hS).trans (f0 p hp).symm)⟩
  refine ⟨fin,?_⟩
  have hN : ∀ p ∈ S, interior Q ∩ {q | 0 < f q 2} ∈ 𝓝 p := fun p hp => by
    have i := isOpen_interior.mem_nhds (reg p hp.1 hp.2).1
    have c := cz.continuousAt (mem_of_superset i interior_subset)
    exact inter_mem i (continuousAt_const.eventually_lt c (by rw [hz p hp]; norm_num))
  obtain ⟨r,hr,k⟩ := charts fin c1 d0 hN
  let η := min r (1/2)
  have e0 : 0 < η := lt_min hr (by norm_num)
  have e1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨W,dis,ch⟩ := k η e0 (min_le_left _ _)
  have sub : ∀ p ∈ S, W p ⊆ Q := fun p hp q hq => interior_subset ((ch p hp).1 hq).1
  have cg (ε : ℝ) (he : 0 < ε) : ContinuousOn (fun p => J f p/(1-f p 2+ε)^2) Q := by
    have nz : ∀ p ∈ Q, (1-f p 2+ε)^2 ≠ 0 := fun p hp =>
      pow_ne_zero _ (by linarith [below (hs p hp)])
    fun_prop (disch := assumption)
  let z0 := √(1-η^2)
  have hz0 : z0 < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  have loc (p : P) (hp : p ∈ S) (ε : ℝ) (he : 0 < ε) :
      ∫ q in W p, J f q/(1-f q 2+ε)^2 =
        (SignType.sign (J f p) : ℝ)*(2*Real.pi*(1/ε-1/(1-z0+ε))) := by
    have H := (ch p hp).2.integral fun q : P =>
      1/(√(1-(q.1^2+q.2^2))*(1-√(1-(q.1^2+q.2^2))+ε)^2)
    rw [flat_det oU hQ hf hs hp.1,hz p hp,one_mul,f0 p hp,cap e0 e1 he] at H
    rw [← H]
    refine setIntegral_congr_fun (ch p hp).2.isOpen.measurableSet fun q hq => ?_
    have pos : 0 < f q 2 := ((ch p hp).1 hq).2
    have := below (hs q (sub p hp hq))
    have : 1-f q 2+ε ≠ 0 := by linarith
    simp only [height oU hQ hf hs (sub p hp hq) pos,flat_det oU hQ hf hs (sub p hp hq)]
    field_simp
  let K := Q \ ⋃ p ∈ S, W p
  have cK : IsCompact K := Q_compact.diff (isOpen_biUnion fun p hp => (ch p hp).2.isOpen)
  obtain ⟨m,hm,hle⟩ : ∃ m > 0, ∀ p ∈ K, m ≤ 1-f p 2 := by
    refine cK.exists_forall_le' ((continuousOn_const.sub cz).mono sdiff_subset) fun p hp => ?_
    have h1 := below (hs p hp.1)
    rcases h1.lt_or_eq with h | h
    · exact sub_pos.mpr h
    · have hS : p ∈ S := ⟨hp.1,(top_iff (hs p hp.1)).mpr h⟩
      exact absurd (mem_biUnion hS (ch p hS).2.mem) hp.2
  obtain ⟨C,hC⟩ := Q_compact.exists_bound_of_continuousOn cj
  have rest : Tendsto (fun ε : ℝ => (2*ε+ε^2)*∫ p in K, J f p/(1-f p 2+ε)^2) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun ε : ℝ => 2*ε+ε^2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => 2*ε+ε^2) (𝓝 0) (𝓝 (2*0+0^2)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine z.zero_mul_isBoundedUnder_le ⟨C/m^2*volume.real K,?_⟩
    rw [eventually_map]
    filter_upwards [self_mem_nhdsWithin] with ε he
    have he : 0 < ε := he
    refine norm_setIntegral_le_of_norm_le_const cK.measure_lt_top fun p hp => ?_
    have a := hC p hp.1
    have b := hle p hp
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg (1-f p 2+ε))]
    exact div_le_div₀ ((norm_nonneg _).trans a) a (by positivity)
      (pow_le_pow_left₀ hm.le (by linarith) 2)
  have main := ((tendsto_finsetSum fin.toFinset fun p _ =>
    (limitRate (show 0 < 1-z0 by linarith)).const_mul
      (2*Real.pi*(SignType.sign (J f p) : ℝ))).add rest)
  have target : ∑ p ∈ fin.toFinset, 2*Real.pi*(SignType.sign (J f p) : ℝ)*2+0 =
      4*Real.pi*∑ p ∈ fin.toFinset, (SignType.sign (J f p) : ℝ) := by
    rw [add_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [target] at main
  refine main.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [split fin dis (fun p hp => ⟨(ch p hp).2.isOpen,sub p hp⟩)
    ((cg ε he).integrableOn_compact Q_compact),mul_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [loc p (by simpa using hp) ε he]
  ring
end one

/-- A rotation of space that moves `e` to the north pole. -/
lemma rotation {e : V} (he : e ∈ Sphere) : ∃ R : V ≃L[ℝ] V, R e = north ∧
    (∀ a b, R a ⬝ᵥ R b = a ⬝ᵥ b) ∧ ∀ a b c, det3 (R a) (R b) (R c) = det3 a b c := by
  simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three] at he
  obtain ⟨a,ha,hae⟩ : ∃ a : V, a 0*a 0+a 1*a 1+a 2*a 2 = 1 ∧ a 0*e 0+a 1*e 1+a 2*e 2 = 0 := by
    by_cases h : e 0*e 0+e 1*e 1 = 0
    · have h0 : e 0 = 0 := by nlinarith [sq_nonneg (e 0),sq_nonneg (e 1)]
      exact ⟨![1,0,0],by simp,by simp [h0]⟩
    · have h' : 0 < e 0*e 0+e 1*e 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (e 0),sq_nonneg (e 1)]) (Ne.symm h)
      obtain ⟨r,hr,r0⟩ : ∃ r : ℝ, r*r = e 0*e 0+e 1*e 1 ∧ r ≠ 0 :=
        ⟨_,Real.mul_self_sqrt h'.le,(Real.sqrt_pos.mpr h').ne'⟩
      refine ⟨![-e 1/r,e 0/r,0],?_,?_⟩
      · simp only [Matrix.cons_val]
        field_simp
        linear_combination -hr
      · simp only [Matrix.cons_val]
        ring
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a 0,a 1,a 2;
    e 1*a 2-e 2*a 1,e 2*a 0-e 0*a 2,e 0*a 1-e 1*a 0; e 0,e 1,e 2]
  have m1 : M*Mᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,Matrix.mul_apply,Fin.sum_univ_three]
    · exact ha
    · ring
    · exact hae
    · ring
    · linear_combination (e 0*e 0+e 1*e 1+e 2*e 2)*ha+he-(a 0*e 0+a 1*e 1+a 2*e 2)*hae
    · ring
    · linear_combination hae
    · ring
    · exact he
  have m2 : Mᵀ*M = 1 := mul_eq_one_comm.mp m1
  have md : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [M]
    linear_combination (e 0*e 0+e 1*e 1+e 2*e 2)*ha+he-(a 0*e 0+a 1*e 1+a 2*e 2)*hae
  let R := (LinearEquiv.ofLinearMap M.mulVecLin Mᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul,m1,Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,m2,Matrix.mulVecLin_one])).toContinuousLinearEquiv
  have hR (x : V) : R x = M *ᵥ x := rfl
  refine ⟨R,?_,?_,?_⟩
  · rw [hR]
    ext i
    fin_cases i <;> simp [M,north,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    · exact hae
    · ring
    · exact he
  · intro x y
    rw [hR,hR,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,m2,Matrix.vecMul_one]
  · intro x y z
    have : Matrix.of ![M *ᵥ x,M *ᵥ y,M *ᵥ z] = Matrix.of ![x,y,z]*Mᵀ := by
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]
    rw [hR,hR,hR,det3,this,Matrix.det_mul,Matrix.det_transpose,md,mul_one,det3]

section family
variable {I : Type} [Fintype I] {σ : Pairing I} {f : I → P → V}

lemma J_rot (R : V ≃L[ℝ] V) (h : ∀ a b c, det3 (R a) (R b) (R c) = det3 a b c) (g : P → V) :
    J (fun p => R (g p)) = J g := by
  ext p
  have d : fderiv ℝ (fun p => R (g p)) p = (R : V →L[ℝ] V).comp (fderiv ℝ g p) := R.comp_fderiv
  rw [J,ds,dt,d]
  exact h _ _ _

lemma family_rot (F : Family σ f) (R : V ≃L[ℝ] V) (h : ∀ a b, R a ⬝ᵥ R b = a ⬝ᵥ b) :
    Family σ fun i p => R (f i p) where
  compatible i k u hu := congrArg R (F.compatible i k u hu)
  smooth i := by
    obtain ⟨U,a,b,c⟩ := F.smooth i
    exact ⟨U,a,b,R.contDiff.comp_contDiffOn c⟩
  sphere i p hp := (h _ _).trans (F.sphere i p hp)

/-- top.intersections.sphere-count.proof, step 2 at the north pole. -/
lemma atNorth (F : Family σ f) (reg : Regular f north) : (Sol f north).Finite ∧
    A f = count (Sol f north) fun x => J (f x.1) x.2 := by
  have ex (i : I) : ∃ fin : {p | p ∈ Q ∧ f i p = north}.Finite,
      Tendsto (fun ε : ℝ => (2*ε+ε^2)*∫ p in Q, J (f i) p/(1-f i p 2+ε)^2) (𝓝[>] 0)
        (𝓝 (4*Real.pi*∑ p ∈ fin.toFinset, (SignType.sign (J (f i) p) : ℝ))) := by
    obtain ⟨U,oU,hQ,hf⟩ := F.smooth i
    exact square oU hQ hf (F.sphere i) fun p hp e => reg.2 (i,p) ⟨hp,e⟩
  choose fin lim using ex
  have all : (Sol f north).Finite := by
    refine (finite_univ.biUnion fun i _ => (fin i).image (Prod.mk i)).subset ?_
    rintro ⟨i,p⟩ hp
    exact mem_biUnion (mem_univ i) ⟨p,hp,rfl⟩
  refine ⟨all,?_⟩
  have total : ∑ i, ∫ p in Q, J (f i) p =
      ∑ i, 4*Real.pi*∑ p ∈ (fin i).toFinset, (SignType.sign (J (f i) p) : ℝ) := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (tendsto_finsetSum Finset.univ fun i _ => lim i)
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [step1 F he,Finset.mul_sum]
  have int (i : I) : ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, J (f i) (s,t) = ∫ p in Q, J (f i) p := by
    obtain ⟨U,oU,hQ,hf⟩ := F.smooth i
    exact integral_Q (cJ oU hQ hf)
  rw [A,Finset.sum_congr rfl fun i _ => int i,total,← Finset.mul_sum,count,
    finsum_mem_eq_finite_toFinset_sum _ all,
    Finset.sum_finset_product all.toFinset Finset.univ (fun i => (fin i).toFinset)
      (by rintro ⟨i,p⟩; simp [Sol])]
  have := Real.pi_pos.ne'
  push_cast
  field_simp

/-- top.intersections.sphere-count.proof, step 2. -/
theorem step2 (F : Family σ f) {e : V} (reg : Regular f e) : (Sol f e).Finite ∧
    A f = count (Sol f e) fun x => J (f x.1) x.2 := by
  obtain ⟨R,re,rd,rt⟩ := rotation reg.1
  have s : Sol (fun i p => R (f i p)) north = Sol f e := by
    ext x
    simp [Sol,← re]
  have H := atNorth (family_rot F R rd) ⟨by simp [Sphere,north,dotProduct,Fin.sum_univ_three],
    fun x hx => by
      rw [J_rot R rt]
      exact reg.2 x (s ▸ hx)⟩
  rw [s] at H
  simpa only [A,J_rot R rt] using H

/-- The map `(u,u') ↦ h(c_k(u))` has the determinant `0`, so its image is a null set. -/
lemma sideNull {h : P → P} (hd : ∀ p ∈ Q, DifferentiableAt ℝ h p) (k : Fin 4) :
    volume ((fun x : P => h (side k x.1)) '' (Icc 0 1 ×ˢ univ)) = 0 := by
  have ds : Differentiable ℝ (side k) := by
    intro u
    have e : side k = ![fun u => (u,0),fun u => (1,u),fun u => (1-u,1),fun u => (0,1-u)] k := by
      ext u <;> fin_cases k <;> rfl
    rw [e]
    fin_cases k
    · exact differentiableAt_id.prodMk (differentiableAt_const _)
    · exact (differentiableAt_const _).prodMk differentiableAt_id
    · exact (differentiableAt_id.const_sub 1).prodMk (differentiableAt_const _)
    · exact (differentiableAt_const _).prodMk (differentiableAt_id.const_sub 1)
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => (fderiv ℝ h (side k x.1)).comp
      ((fderiv ℝ (side k) x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) (fun x hx => ?_) fun x _ => ?_
  · exact ((hd _ (side_mem k hx.1)).hasFDerivAt.comp x
      ((ds x.1).hasFDerivAt.comp x hasFDerivAt_fst)).hasFDerivWithinAt
  · rw [det_eq]
    simp [det2]

lemma onSide {p : P} (hp : p ∈ Q) (h : p ∉ interior Q) : ∃ k, ∃ u ∈ Icc (0:ℝ) 1, p = side k u := by
  obtain ⟨⟨a,b⟩,c,d⟩ := hp
  by_contra! k
  refine h ?_
  rw [Q_interior]
  refine ⟨⟨a.lt_of_ne ?_,b.lt_of_ne ?_⟩,c.lt_of_ne ?_,d.lt_of_ne ?_⟩ <;> intro e
  · exact k 3 (1-p.2) ⟨by linarith,by linarith⟩ (by simp [side,e])
  · exact k 1 p.2 ⟨c,d⟩ (by simp [side,← e])
  · exact k 0 p.1 ⟨a,b⟩ (by simp [side,e])
  · exact k 2 (1-p.1) ⟨by linarith,by linarith⟩ (by simp [side,← e])

/-- Step 3 near the north pole. -/
lemma nearNorth (F : Family σ f) {W : Set V} (oW : IsOpen W) (hW : north ∈ W) :
    ∃ e ∈ W, Regular f e := by
  let κ (x : P) : V := ![x.1,x.2,√(1-(x.1^2+x.2^2))]
  have cκ : Continuous κ := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [κ] <;> fun_prop
  let W' : Set P := {x | x.1^2+x.2^2 < 1} ∩ κ ⁻¹' W
  have oW' : IsOpen W' := (isOpen_lt (by fun_prop) continuous_const).inter (oW.preimage cκ)
  have mW' : (0,0) ∈ W' := ⟨by simp,by simpa [κ,north] using hW⟩
  let B1 (i : I) : Set P := flat (f i) '' {p | p ∈ interior Q ∧ 0 < f i p 2 ∧ J (f i) p = 0}
  let B2 (x : I × Fin 4) : Set P := (fun y : P => flat (f x.1) (side x.2 y.1)) '' (Icc 0 1 ×ˢ univ)
  have n1 (i : I) : volume (B1 i) = 0 := by
    obtain ⟨U,oU,hQ,hf⟩ := F.smooth i
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ (flat (f i)))
      (fun p hp => ?_) fun p hp => ?_
    · exact ((flat1 oU hQ hf (interior_subset hp.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    · rw [det_fderiv,flat_det oU hQ hf (F.sphere i) (interior_subset hp.1),hp.2.2,mul_zero]
  have n2 (x : I × Fin 4) : volume (B2 x) = 0 := by
    obtain ⟨U,oU,hQ,hf⟩ := F.smooth x.1
    exact sideNull (fun p hp => (flat1 oU hQ hf hp).differentiableAt (by simp)) x.2
  have null : volume ((⋃ i, B1 i) ∪ ⋃ x, B2 x) = 0 :=
    measure_union_null (measure_iUnion_null n1) (measure_iUnion_null n2)
  obtain ⟨x,hx,hn⟩ : ∃ x ∈ W', x ∉ (⋃ i, B1 i) ∪ ⋃ x, B2 x := by
    by_contra! h
    exact (oW'.measure_pos volume ⟨_,mW'⟩).ne' (measure_mono_null h null)
  have pos : 0 < 1-(x.1^2+x.2^2) := sub_pos.mpr hx.1
  refine ⟨κ x,hx.2,?_,?_⟩
  · have := Real.mul_self_sqrt pos.le
    simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three,κ,Matrix.cons_val]
    linarith
  · rintro ⟨i,p⟩ ⟨hp,e⟩
    simp only at hp e ⊢
    have fl : flat (f i) p = x := by rw [flat,e]; rfl
    have inn : p ∈ interior Q := by
      by_contra h
      obtain ⟨k,u,hu,rfl⟩ := onSide hp h
      exact hn (Or.inr (mem_iUnion.mpr ⟨(i,k),(u,0),⟨hu,mem_univ _⟩,fl⟩))
    refine ⟨inn,fun h => hn (Or.inl (mem_iUnion.mpr ⟨i,p,⟨inn,?_,h⟩,fl⟩))⟩
    rw [e]
    exact Real.sqrt_pos.mpr pos

/-- top.intersections.sphere-count.proof, step 3. -/
theorem step3 (F : Family σ f) {W : Set V} (oW : IsOpen W) (hW : (W ∩ Sphere).Nonempty) :
    ∃ e ∈ W, Regular f e := by
  obtain ⟨e,he,hS⟩ := hW
  obtain ⟨R,re,rd,rt⟩ := rotation hS
  obtain ⟨d,hd,reg⟩ := nearNorth (family_rot F R rd) (oW.preimage R.symm.continuous)
    (show R.symm north ∈ W by rwa [← re,R.symm_apply_apply])
  refine ⟨R.symm d,hd,?_,fun x hx => ?_⟩
  · have := rd (R.symm d) (R.symm d)
    rw [R.apply_symm_apply] at this
    exact this.symm.trans reg.1
  · have := reg.2 x ⟨hx.1,by simp [hx.2]⟩
    rwa [J_rot R rt] at this

lemma integer (F : Family σ f) : ∃ n : ℤ, A f = n := by
  obtain ⟨e,_,he⟩ := step3 F isOpen_univ ⟨north,mem_univ _,by
    simp [Sphere,north,dotProduct,Fin.sum_univ_three]⟩
  exact ⟨_,(step2 F he).2⟩

/-- top.intersections.sphere-count.proof, step 4. -/
theorem step4 {f : ℝ → I → P → V} (F : ∀ u ∈ Icc (0:ℝ) 1, Family σ (f u))
    (h0 : ∀ i, ContinuousOn (fun x : ℝ × P => f x.1 i x.2) (Icc 0 1 ×ˢ Q))
    (h1 : ∀ i, ContinuousOn (fun x : ℝ × P => ds (f x.1 i) x.2) (Icc 0 1 ×ˢ Q))
    (h2 : ∀ i, ContinuousOn (fun x : ℝ × P => dt (f x.1 i) x.2) (Icc 0 1 ×ˢ Q)) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, A (f u) = A (f v) := by
  have cj (i : I) : ContinuousOn (fun x : ℝ × P => J (f x.1 i) x.2) (Icc 0 1 ×ˢ Q) := by
    have a := continuousOn_pi.mp (h0 i)
    have b := continuousOn_pi.mp (h1 i)
    have c := continuousOn_pi.mp (h2 i)
    unfold J
    simp only [det3_eq]
    have := a 0; have := a 1; have := a 2; have := b 0; have := b 1; have := b 2
    have := c 0; have := c 1; have := c 2
    fun_prop
  have each (i : I) : ContinuousOn (fun u => ∫ p in Q, J (f u i) p) (Icc 0 1) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod Q_compact).exists_bound_of_continuousOn (cj i)
    refine continuousOn_of_dominated (bound := fun _ => C) (fun u hu => ?_) (fun u hu => ?_)
      (integrableOn_const Q_compact.measure_lt_top.ne) ?_
    · exact ((cj i).comp (f := fun p => (u,p)) (by fun_prop) fun p hp => ⟨hu,hp⟩).aestronglyMeasurable
        Q_compact.measurableSet
    · filter_upwards [ae_restrict_mem Q_compact.measurableSet] with p hp using hC (u,p) ⟨hu,hp⟩
    · filter_upwards [ae_restrict_mem Q_compact.measurableSet] with p hp
      exact (cj i).comp (f := fun u => (u,p)) (by fun_prop) fun u hu => ⟨hu,hp⟩
  have c : ContinuousOn (fun u => A (f u)) (Icc 0 1) := by
    have : ContinuousOn (fun u => 1/(4*Real.pi)*∑ i, ∫ p in Q, J (f u i) p) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => each i)
    refine this.congr fun u hu => ?_
    simp only [A]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨U,oU,hQ,hf⟩ := (F u hu).smooth i
    exact integral_Q (cJ oU hQ hf)
  intro u hu v hv
  have disc : DiscreteTopology (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  exact isPreconnected_Icc.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) ⟨disc⟩ c
    (fun w hw => by obtain ⟨n,hn⟩ := integer (F w hw); exact ⟨n,hn.symm⟩) hu hv

/-- top.intersections.sphere-count.proof, all three parts. -/
theorem sphereCount :
    (∀ f : I → P → V, Family σ f →
      (∀ e, Regular f e → (Sol f e).Finite ∧
        A f = count (Sol f e) fun x => J (f x.1) x.2) ∧
      (∀ W : Set V, IsOpen W → (W ∩ Sphere).Nonempty → ∃ e ∈ W, Regular f e) ∧
      (∃ n : ℤ, A f = n) ∧
      ∀ e e', Regular f e → Regular f e' →
        count (Sol f e) (fun x => J (f x.1) x.2) = count (Sol f e') fun x => J (f x.1) x.2) ∧
    ∀ f : ℝ → I → P → V, (∀ u ∈ Icc (0:ℝ) 1, Family σ (f u)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => f x.1 i x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => ds (f x.1 i) x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => dt (f x.1 i) x.2) (Icc 0 1 ×ˢ Q)) →
      ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, A (f u) = A (f v) := by
  refine ⟨fun f F => ⟨fun e h => step2 F h,fun W o h => step3 F o h,integer F,fun e e' h h' => ?_⟩,
    fun f F a b c => step4 F a b c⟩
  exact_mod_cast (step2 F h).2.symm.trans (step2 F h').2
end family

end Arche.Lessons.VectorFields.SphereCount
