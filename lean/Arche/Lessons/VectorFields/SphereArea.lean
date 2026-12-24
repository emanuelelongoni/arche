import Arche.Lessons.VectorFields.Charts
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Filter Topology MeasureTheory
open scoped Matrix
namespace Arche.Lessons.VectorFields.SphereArea
open Squares Charts

section one
variable {f : P → V} {U : Set P} (oU : IsOpen U) (hQ : Q ⊆ U) (hf : ContDiffOn ℝ 2 f U)
include oU hQ hf

lemma at2 {p : P} (hp : p ∈ Q) : ContDiffAt ℝ 2 f p :=
  hf.contDiffAt (oU.mem_nhds (hQ hp))
lemma diffDir {p : P} (hp : p ∈ Q) (v : P) : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q v) p :=
  ((at2 oU hQ hf hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
lemma cf : ContinuousOn f Q := (hf.continuousOn).mono hQ
lemma cs : ContinuousOn (ds f) Q := fun p hp =>
  (diffDir oU hQ hf hp (1,0)).continuousAt.continuousWithinAt
lemma ct : ContinuousOn (dt f) Q := fun p hp =>
  (diffDir oU hQ hf hp (0,1)).continuousAt.continuousWithinAt
lemma cJ : ContinuousOn (J f) Q := by
  have a := cf oU hQ hf
  have b := cs oU hQ hf
  have c := ct oU hQ hf
  unfold J
  simp only [det3_eq]
  rw [continuousOn_pi] at a b c
  have := a 0; have := a 1; have := a 2; have := b 0; have := b 1; have := b 2
  have := c 0; have := c 1; have := c 2
  fun_prop

omit hQ in
lemma mixed {p : P} (hp : p ∈ U) : fderiv ℝ (dt f) p (1,0) = fderiv ℝ (ds f) p (0,1) := by
  have c := hf.contDiffAt (oU.mem_nhds hp)
  have d : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (c.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e (v w : P) : fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := by
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  unfold ds dt
  rw [e,e]
  exact (c.isSymmSndFDerivAt (by simp)).eq _ _

/-- The partial derivatives are perpendicular to `f`, also at the border of the square. -/
lemma tangent (hs : ∀ p ∈ Q, f p ∈ Sphere) {p : P} (hp : p ∈ Q) :
    f p ⬝ᵥ ds f p = 0 ∧ f p ⬝ᵥ dt f p = 0 := by
  have inside (v : P) (q : P) (hq : q ∈ interior Q) : f q ⬝ᵥ fderiv ℝ f q v = 0 := by
    have d := ((at2 oU hQ hf (interior_subset hq)).differentiableAt (by simp)).hasFDerivAt
    have k (i : Fin 3) := hasFDerivAt_pi'.mp d i
    have e := (((k 0).mul (k 0)).add ((k 1).mul (k 1))).add ((k 2).mul (k 2))
    have z : (fun q => f q 0*f q 0+f q 1*f q 1+f q 2*f q 2) =ᶠ[𝓝 q] fun _ => 1 := by
      filter_upwards [isOpen_interior.mem_nhds hq] with r hr
      have := hs r (interior_subset hr)
      simpa [Sphere,dotProduct,Fin.sum_univ_three] using this
    have u := congrArg (fun L : P →L[ℝ] ℝ => L v) (e.unique ((hasFDerivAt_const (1:ℝ) q).congr_of_eventuallyEq z))
    simp at u
    simp [dotProduct,Fin.sum_univ_three]
    linarith
  have ext (v : P) (hc : ContinuousOn (fun q => fderiv ℝ f q v) Q) : f p ⬝ᵥ fderiv ℝ f p v = 0 := by
    have c : ContinuousOn (fun q => f q ⬝ᵥ fderiv ℝ f q v) Q := by
      have a := cf oU hQ hf
      simp only [dotProduct]
      rw [continuousOn_pi] at a hc
      fun_prop
    exact EqOn.of_subset_closure (f := fun q => f q ⬝ᵥ fderiv ℝ f q v) (g := fun _ => 0)
      (inside v) c continuousOn_const interior_subset Q_closure.ge hp
  exact ⟨ext _ (cs oU hQ hf),ext _ (ct oU hQ hf)⟩
end one

/-- For perpendicular `a`, `b` the cross product is `det(x,a,b) x`. -/
lemma cross {x a b : V} (hx : x ∈ Sphere) (ha : x ⬝ᵥ a = 0) (hb : x ⬝ᵥ b = 0) :
    a 1*b 2-a 2*b 1 = x 0*det3 x a b ∧ a 2*b 0-a 0*b 2 = x 1*det3 x a b ∧
    a 0*b 1-a 1*b 0 = x 2*det3 x a b := by
  simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three] at hx ha hb
  rw [det3_eq]
  refine ⟨?_,?_,?_⟩
  · linear_combination -(a 1*b 2-a 2*b 1)*hx-(x 1*a 2-x 2*a 1)*hb+(x 1*b 2-x 2*b 1)*ha
  · linear_combination -(a 2*b 0-a 0*b 2)*hx-(x 2*a 0-x 0*a 2)*hb+(x 2*b 0-x 0*b 2)*ha
  · linear_combination -(a 0*b 1-a 1*b 0)*hx-(x 0*a 1-x 1*a 0)*hb+(x 0*b 1-x 1*b 0)*ha

/-- The form `β = (x dy - y dx)/(1 - z + ε)` at the point `x`, applied to `v`. -/
def beta (ε : ℝ) (x v : V) : ℝ := (x 0*v 1-x 1*v 0)/(1-x 2+ε)

lemma below {x : V} (hx : x ∈ Sphere) : x 2 ≤ 1 := by
  simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three] at hx
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2-1)]

section stokes
variable {f : P → V} {U : Set P} (oU : IsOpen U) (hQ : Q ⊆ U) (hf : ContDiffOn ℝ 2 f U)
  (hs : ∀ p ∈ Q, f p ∈ Sphere) {ε : ℝ} (he : 0 < ε)
include oU hQ hf hs he

set_option maxHeartbeats 800000 in
lemma betaD {p : P} (hp : p ∈ Q) (v : P) : ContDiffAt ℝ 1 (fun q => beta ε (f q) (fderiv ℝ f q v)) p := by
  have a (i : Fin 3) : ContDiffAt ℝ 1 (fun q => f q i) p :=
    contDiffAt_pi.mp ((at2 oU hQ hf hp).of_le (m := 1) (by norm_num)) i
  have b (i : Fin 3) : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q v i) p :=
    contDiffAt_pi.mp (diffDir oU hQ hf hp v) i
  have nz : 1-f p 2+ε ≠ 0 := by linarith [below (hs p hp)]
  exact (((a 0).mul (b 1)).sub ((a 1).mul (b 0))).div
    ((contDiffAt_const.sub (a 2)).add contDiffAt_const) nz

/-- The exterior derivative of `β`, pulled back. -/
lemma exterior {p : P} (hp : p ∈ Q) :
    fderiv ℝ (fun q => beta ε (f q) (dt f q)) p (1,0) +
      fderiv ℝ (fun q => -beta ε (f q) (ds f q)) p (0,1) =
    (2*ε+ε^2)*(J f p/(1-f p 2+ε)^2)-J f p := by
  have k (i : Fin 3) := hasFDerivAt_pi'.mp ((at2 oU hQ hf hp).differentiableAt (by simp)).hasFDerivAt i
  have k1 (i : Fin 3) := hasFDerivAt_pi'.mp ((diffDir oU hQ hf hp (1,0)).differentiableAt (by simp)).hasFDerivAt i
  have k2 (i : Fin 3) := hasFDerivAt_pi'.mp ((diffDir oU hQ hf hp (0,1)).differentiableAt (by simp)).hasFDerivAt i
  have nz : 1-f p 2+ε ≠ 0 := by linarith [below (hs p hp)]
  have den := ((k 2).const_sub 1).add_const ε
  have inv : HasFDerivAt (fun q => (1-f q 2+ε)⁻¹) _ p := (hasDerivAt_inv nz).comp_hasFDerivAt p den
  have d1 := ((((k 0).mul (k2 1)).sub ((k 1).mul (k2 0))).mul inv)
  have d2 := ((((k 0).mul (k1 1)).sub ((k 1).mul (k1 0))).mul inv).neg
  have e1 := congrArg (fun L : P →L[ℝ] ℝ => L (1,0)) d1.fderiv
  have e2 := congrArg (fun L : P →L[ℝ] ℝ => L (0,1)) d2.fderiv
  have m := mixed oU hf (hQ hp)
  obtain ⟨t1,t2⟩ := tangent oU hQ hf hs hp
  obtain ⟨c0,c1,c2⟩ := cross (hs p hp) t1 t2
  have sp := hs p hp
  simp only [Sphere,mem_ofPred_eq,dotProduct,Fin.sum_univ_three] at sp
  change fderiv ℝ (fun q => beta ε (f q) (dt f q)) p (1,0) = _ at e1
  change fderiv ℝ (fun q => -beta ε (f q) (ds f q)) p (0,1) = _ at e2
  rw [e1,e2]
  change fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (1,0) = fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (0,1) at m
  simp [J]
  rw [m]
  generalize det3 (f p) (ds f p) (dt f p) = j at *
  simp only [ds,dt] at c0 c1 c2
  field_simp
  linear_combination 2*(1-f p 2+ε)*c2-f p 0*c0-f p 1*c1-j*sp

/-- The integral of `β` along a side of the square. -/
def edge (ε : ℝ) (f : P → V) (k : Fin 4) : ℝ :=
  ∫ u in (0:ℝ)..1, beta ε (f (side k u)) (derivWithin (fun u => f (side k u)) (Icc 0 1) u)

omit hf hs he hQ oU in
lemma beta_neg (x v : V) : beta ε x (-v) = -beta ε x v := by simp [beta]; ring

omit hf hs he hQ oU in
lemma side_mem (k : Fin 4) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : side k u ∈ Q := by
  obtain ⟨a,b⟩ := hu
  fin_cases k <;> simp [side,Q] <;> constructor <;> linarith

omit hs he in
lemma sideD (k : Fin 4) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    derivWithin (fun u => f (side k u)) (Icc 0 1) u =
      ![ds f (u,0),dt f (1,u),-ds f (1-u,1),-dt f (0,1-u)] k := by
  have d := ((at2 oU hQ hf (side_mem k hu)).differentiableAt (by simp)).hasFDerivAt
  have ud := uniqueDiffOn_Icc (zero_lt_one' ℝ) u hu
  have i := hasDerivAt_id' u
  have z (c : ℝ) := hasDerivAt_const u c
  have r := (hasDerivAt_id' u).const_sub 1
  have neg (a b : ℝ) (p : P) : fderiv ℝ f p (-a,-b) = -fderiv ℝ f p (a,b) := by
    rw [← map_neg]; rfl
  fin_cases k
  · exact (d.comp_hasDerivAt u (i.prodMk (z 0))).hasDerivWithinAt.derivWithin ud
  · exact (d.comp_hasDerivAt u ((z 1).prodMk i)).hasDerivWithinAt.derivWithin ud
  · refine ((d.comp_hasDerivAt u (r.prodMk (z 1))).hasDerivWithinAt.derivWithin ud).trans ?_
    have := neg 1 0 (1-u,1)
    rw [neg_zero] at this
    exact this
  · refine ((d.comp_hasDerivAt u ((z 0).prodMk r)).hasDerivWithinAt.derivWithin ud).trans ?_
    have := neg 0 1 (0,1-u)
    rw [neg_zero] at this
    exact this

/-- The fundamental theorem of calculus for `β` on one square. -/
lemma border : (∫ p in Q, ((2*ε+ε^2)*(J f p/(1-f p 2+ε)^2)-J f p)) = ∑ k, edge ε f k := by
  have cj := cJ oU hQ hf
  have cz : ContinuousOn (fun p => f p 2) Q := continuousOn_pi.mp (cf oU hQ hf) 2
  have nz : ∀ p ∈ Q, (1-f p 2+ε)^2 ≠ 0 := fun p hp =>
    pow_ne_zero _ (by linarith [below (hs p hp)])
  have cg : ContinuousOn (fun p => (2*ε+ε^2)*(J f p/(1-f p 2+ε)^2)-J f p) Q := by
    fun_prop (disch := assumption)
  have uq : Q = uIcc (0:ℝ) 1 ×ˢ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one,Q]
  have ins : ∀ x ∈ Ioo (min (0:ℝ) 1) (max 0 1) ×ˢ Ioo (min (0:ℝ) 1) (max 0 1), x ∈ Q := by
    intro x hx
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one] at hx
    exact ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
  have b1 (p) (hp : p ∈ Q) := betaD oU hQ hf hs he hp (0,1)
  have b2 (p) (hp : p ∈ Q) := (betaD oU hQ hf hs he hp (1,0)).neg
  have H := integral2_divergence_prod_of_hasFDerivAt
    (fun q => beta ε (f q) (dt f q)) (fun q => -beta ε (f q) (ds f q))
    (fderiv ℝ (fun q => beta ε (f q) (dt f q))) (fderiv ℝ (fun q => -beta ε (f q) (ds f q)))
    0 0 1 1
    (by rw [← uq]; exact fun p hp => (b1 p hp).continuousAt.continuousWithinAt)
    (by rw [← uq]; exact fun p hp => (b2 p hp).continuousAt.continuousWithinAt)
    (fun x hx => ((b1 x (ins x hx)).differentiableAt (by simp)).hasFDerivAt)
    (fun x hx => ((b2 x (ins x hx)).differentiableAt (by simp)).hasFDerivAt)
    (by
      rw [← uq]
      exact (cg.integrableOn_compact Q_compact).congr_fun
        (fun p hp => (exterior oU hQ hf hs he hp).symm) Q_compact.measurableSet)
  have L : (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      fderiv ℝ (fun q => beta ε (f q) (dt f q)) (s,t) (1,0) +
      fderiv ℝ (fun q => -beta ε (f q) (ds f q)) (s,t) (0,1)) =
      ∫ p in Q, ((2*ε+ε^2)*(J f p/(1-f p 2+ε)^2)-J f p) := by
    rw [← integral_Q cg]
    refine intervalIntegral.integral_congr fun s h1 => intervalIntegral.integral_congr fun t h2 => ?_
    exact exterior oU hQ hf hs he (by rw [uq]; exact ⟨h1,h2⟩)
  rw [← L,H]
  have e (k : Fin 4) : edge ε f k = ∫ u in (0:ℝ)..1, beta ε (f (side k u))
      (![ds f (u,0),dt f (1,u),-ds f (1-u,1),-dt f (0,1-u)] k) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [sideD oU hQ hf k hu]
  have e0 : edge ε f 0 = ∫ u in (0:ℝ)..1, beta ε (f (u,0)) (ds f (u,0)) := e 0
  have e1 : edge ε f 1 = ∫ u in (0:ℝ)..1, beta ε (f (1,u)) (dt f (1,u)) := e 1
  have e2 : edge ε f 2 = ∫ u in (0:ℝ)..1, -beta ε (f (u,1)) (ds f (u,1)) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u => -beta ε (f (u,1)) (ds f (u,1))) (1:ℝ)
    rw [sub_self,sub_zero] at this
    rw [e 2,← this]
    exact intervalIntegral.integral_congr fun u _ => beta_neg _ _
  have e3 : edge ε f 3 = ∫ u in (0:ℝ)..1, -beta ε (f (0,u)) (dt f (0,u)) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u => -beta ε (f (0,u)) (dt f (0,u))) (1:ℝ)
    rw [sub_self,sub_zero] at this
    rw [e 3,← this]
    exact intervalIntegral.integral_congr fun u _ => beta_neg _ _
  rw [Fin.sum_univ_four,e0,e1,e2,e3]
  simp only [intervalIntegral.integral_neg]
  ring
end stokes

open scoped Pointwise in
/-- Paired sides give opposite integrals. -/
lemma opposite {ε : ℝ} {f g : P → V} {k l : Fin 4}
    (h : ∀ u ∈ Icc (0:ℝ) 1, f (side k u) = g (side l (1-u))) : edge ε f k = -edge ε g l := by
  have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u => beta ε (g (side l u)) (derivWithin (fun u => g (side l u)) (Icc 0 1) u)) (1:ℝ)
  rw [sub_self,sub_zero] at H
  unfold edge
  rw [← H,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  have e : derivWithin (fun u => f (side k u)) (Icc 0 1) u =
      -derivWithin (fun u => g (side l u)) (Icc 0 1) (1-u) := by
    rw [derivWithin_congr h (h u hu)]
    have r : (1:ℝ) +ᵥ -Icc (0:ℝ) 1 = Icc 0 1 := by
      rw [neg_Icc,vadd_Icc]; simp
    have := derivWithin_comp_const_sub (f := fun u => g (side l u)) (s := Icc 0 1) (1:ℝ) u
    rw [this,r]
  simp only [e,beta_neg,h u hu]

section family
variable {I : Type} [Fintype I] {σ : Pairing I} {f : I → P → V} (F : Family σ f)
include F

/-- top.intersections.sphere-count.proof, step 1. -/
theorem step1 {ε : ℝ} (he : 0 < ε) : ∑ i, ∫ p in Q, J (f i) p =
    (2*ε+ε^2) * ∑ i, ∫ p in Q, J (f i) p/(1-f i p 2+ε)^2 := by
  have cancel : ∑ i, ∑ k, edge ε (f i) k = 0 := by
    rw [← Fintype.sum_prod_type']
    let e : Equiv.Perm (I × Fin 4) := ⟨σ.mate,σ.mate,σ.twice,σ.twice⟩
    have a : ∑ x : I × Fin 4, edge ε (f x.1) x.2 = ∑ x, edge ε (f (e x).1) (e x).2 :=
      (Equiv.sum_comp e fun x : I × Fin 4 => edge ε (f x.1) x.2).symm
    have b : ∑ x : I × Fin 4, edge ε (f x.1) x.2 = -∑ x, edge ε (f (e x).1) (e x).2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => opposite (F.compatible x.1 x.2)
    linarith
  have each (i : I) : (2*ε+ε^2) * (∫ p in Q, J (f i) p/(1-f i p 2+ε)^2) - ∫ p in Q, J (f i) p =
      ∑ k, edge ε (f i) k := by
    obtain ⟨U,oU,hQ,hf⟩ := F.smooth i
    have hs := F.sphere i
    have cj := cJ oU hQ hf
    have cz : ContinuousOn (fun p => f i p 2) Q := continuousOn_pi.mp (cf oU hQ hf) 2
    have nz : ∀ p ∈ Q, (1-f i p 2+ε)^2 ≠ 0 := fun p hp =>
      pow_ne_zero _ (by linarith [below (hs p hp)])
    have cg : ContinuousOn (fun p => J (f i) p/(1-f i p 2+ε)^2) Q := by
      fun_prop (disch := assumption)
    rw [← border oU hQ hf hs he,integral_sub ((cg.integrableOn_compact Q_compact).const_mul _)
      (cj.integrableOn_compact Q_compact),integral_const_mul]
  rw [← Finset.sum_congr rfl fun i _ => each i,Finset.sum_sub_distrib,← Finset.mul_sum] at cancel
  linarith
end family

/-- Polar coordinates. -/
lemma polar {η : ℝ} (h0 : 0 < η) (g : ℝ → ℝ) :
    ∫ q in disc (0,0) η, g (q.1^2+q.2^2) = 2*Real.pi*∫ r in (0:ℝ)..η, r*g (r^2) := by
  rw [← integral_indicator (disc_open _ _).measurableSet,← integral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target, p.1 • (disc (0,0) η).indicator
      (fun q : P => g (q.1^2+q.2^2)) (polarCoord.symm p) =
      (Iio η).indicator (fun r => r*g (r^2)) p.1 * (fun _ => 1) p.2 := by
    rintro ⟨r,θ⟩ hp
    have hr : 0 < r := hp.1
    have sq : (r*Real.cos θ)^2+(r*Real.sin θ)^2 = r^2 := by
      linear_combination r^2*Real.sin_sq_add_cos_sq θ
    by_cases h : r < η
    · have m : polarCoord.symm (r,θ) ∈ disc (0,0) η := by
        change (r*Real.cos θ-0)^2+(r*Real.sin θ-0)^2 < η^2
        rw [sub_zero,sub_zero,sq]
        exact pow_lt_pow_left₀ h hr.le (by norm_num)
      rw [indicator_of_mem m,indicator_of_mem (show (r,θ).1 ∈ Iio η from h)]
      change r*g ((r*Real.cos θ)^2+(r*Real.sin θ)^2) = r*g (r^2)*1
      rw [sq,mul_one]
    · have m : polarCoord.symm (r,θ) ∉ disc (0,0) η := by
        intro k
        replace k : (r*Real.cos θ-0)^2+(r*Real.sin θ-0)^2 < η^2 := k
        rw [sub_zero,sub_zero,sq] at k
        exact h (lt_of_pow_lt_pow_left₀ 2 h0.le k)
      rw [indicator_of_notMem m,indicator_of_notMem (show (r,θ).1 ∉ Iio η from h)]
      simp
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet e,polarCoord_target,
    Measure.volume_eq_prod,setIntegral_prod_mul ((Iio η).indicator fun r => r*g (r^2)) fun _ => 1,
    setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h0.le]
  simp [Real.pi_pos.le,two_mul]
  ring

/-- The integral over the cap: `r dr = -z dz`. -/
lemma cap {η ε : ℝ} (h0 : 0 < η) (h1 : η < 1) (he : 0 < ε) :
    ∫ q in disc (0,0) η, 1/(√(1-(q.1^2+q.2^2))*(1-√(1-(q.1^2+q.2^2))+ε)^2) =
      2*Real.pi*(1/ε-1/(1-√(1-η^2)+ε)) := by
  rw [polar h0 fun t => 1/(√(1-t)*(1-√(1-t)+ε)^2)]
  congr 1
  have pos (r : ℝ) (hr : r ∈ uIcc 0 η) : 0 < 1-r^2 := by
    rw [uIcc_of_le h0.le] at hr
    nlinarith [hr.1,hr.2]
  have le (r : ℝ) : 0 < 1-√(1-r^2)+ε := by
    have := Real.sqrt_le_one.mpr (show 1-r^2 ≤ 1 by nlinarith [sq_nonneg r])
    linarith
  have d (r : ℝ) (hr : r ∈ uIcc 0 η) : HasDerivAt (fun r => -(1-√(1-r^2)+ε)⁻¹)
      (r*(1/(√(1-r^2)*(1-√(1-r^2)+ε)^2))) r := by
    have a := ((((hasDerivAt_id' r).pow 2).const_sub 1).sqrt (pos r hr).ne').const_sub 1
    have b := ((a.add_const ε).inv (le r).ne').neg
    convert b using 1
    have := (Real.sqrt_pos.mpr (pos r hr)).ne'
    have := (le r).ne'
    simp
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d]
  · simp; ring
  · refine ContinuousOn.intervalIntegrable fun r hr => ContinuousAt.continuousWithinAt ?_
    have := (Real.sqrt_pos.mpr (pos r hr)).ne'
    have := (le r).ne'
    fun_prop (disch := positivity)

end Arche.Lessons.VectorFields.SphereArea
