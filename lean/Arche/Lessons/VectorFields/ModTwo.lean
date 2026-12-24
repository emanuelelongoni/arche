import Arche.Lessons.VectorFields.Charts
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
namespace Arche.Lessons.VectorFields.ModTwo
open Squares Charts

/-- A continuously differentiable function `ρ ≥ 0` with the period `1` and the mean value `1`. -/
structure Weight (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 ρ
  nonneg : ∀ x, 0 ≤ ρ x
  period : Function.Periodic ρ 1
  mean : ∫ x in (0:ℝ)..1, ρ x = 1

/-- The curves of the statement: `γ(s+1) = γ(s) + m` and `δ(t+1) = δ(t) + n`. -/
structure Curves (γ δ : ℝ → P) (m n : ℤ × ℤ) : Prop where
  smooth1 : ContDiff ℝ 1 γ
  smooth2 : ContDiff ℝ 1 δ
  step1 : ∀ s, γ (s+1) = γ s+((m.1:ℝ),(m.2:ℝ))
  step2 : ∀ t, δ (t+1) = δ t+((n.1:ℝ),(n.2:ℝ))

/-- The parameters of the meetings on the torus. -/
def Meet (γ δ : ℝ → P) : Set P := {p | ∃ k : ℤ × ℤ, γ p.1-δ p.2 = ((k.1:ℝ),(k.2:ℝ))}

/-- The determinant of the tangent vectors. -/
def w (γ δ : ℝ → P) (p : P) : ℝ := det2 (deriv γ p.1) (deriv δ p.2)

lemma swap {F : ℝ → ℝ → ℝ} (h : Continuous fun p : P => F p.1 p.2) :
    ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F s t = ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, F s t :=
  intervalIntegral_intervalIntegral_swap (F := F)
    ((h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

section mass
variable {γ δ : ℝ → P} {m n : ℤ × ℤ} (C : Curves γ δ m n) {ρ : ℝ → ℝ} (W : Weight ρ)
include C

lemma coords : (∀ s, HasDerivAt (fun s => (γ s).1) (deriv γ s).1 s) ∧
    (∀ s, HasDerivAt (fun s => (γ s).2) (deriv γ s).2 s) ∧
    (∀ t, HasDerivAt (fun t => (δ t).1) (deriv δ t).1 t) ∧
    (∀ t, HasDerivAt (fun t => (δ t).2) (deriv δ t).2 t) ∧
    Continuous (deriv γ) ∧ Continuous (deriv δ) := by
  have g (s) := (C.smooth1.differentiable (by simp) s).hasDerivAt
  have d (t) := (C.smooth2.differentiable (by simp) t).hasDerivAt
  exact ⟨fun s => (hasFDerivAt_fst (p := γ s)).comp_hasDerivAt s (g s),
    fun s => (hasFDerivAt_snd (p := γ s)).comp_hasDerivAt s (g s),
    fun t => (hasFDerivAt_fst (p := δ t)).comp_hasDerivAt t (d t),
    fun t => (hasFDerivAt_snd (p := δ t)).comp_hasDerivAt t (d t),
    C.smooth1.continuous_deriv (by simp),C.smooth2.continuous_deriv (by simp)⟩

lemma dstep : deriv γ 1 = deriv γ 0 ∧ deriv δ 1 = deriv δ 0 := by
  constructor
  · have : deriv (fun s => γ (s+1)) 0 = deriv γ 0 := by
      rw [funext C.step1]; exact deriv_add_const _
    rwa [deriv_comp_add_const,zero_add] at this
  · have : deriv (fun s => δ (s+1)) 0 = deriv δ 0 := by
      rw [funext C.step2]; exact deriv_add_const _
    rwa [deriv_comp_add_const,zero_add] at this

include W
set_option maxHeartbeats 800000 in
/-- top.intersections.mod-two.proof, step 1. The number `J` of the prose is `-w`. -/
theorem step1 : ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
    ρ ((γ s).1-(δ t).1)*ρ ((γ s).2-(δ t).2)*-w γ δ (s,t) = -((m.1:ℝ)*n.2-m.2*n.1) := by
  obtain ⟨g1,g2,d1,d2,cg,cd⟩ := coords C
  have cρ := W.smooth.continuous
  have dρ (x) := (W.smooth.differentiable (by simp) x).hasDerivAt
  have cρ' := W.smooth.continuous_deriv (by simp)
  have gc := C.smooth1.continuous
  have dc := C.smooth2.continuous
  -- the periodic function `h` with `h' = ρ - 1`
  let h (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, (ρ y-1)
  have hh (x : ℝ) : HasDerivAt h (ρ x-1) x :=
    (cρ.sub continuous_const).integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have ph : Function.Periodic h 1 := by
    intro x
    have i (a b : ℝ) : IntervalIntegrable (fun y => ρ y-1) volume a b :=
      (cρ.sub continuous_const).intervalIntegrable _ _
    have p : Function.Periodic (fun y => ρ y-1) 1 := fun y => by simp only [W.period y]
    have e := p.intervalIntegral_add_eq x 0
    have z : ∫ y in (0:ℝ)..0+1, (ρ y-1) = 0 := by
      rw [zero_add,intervalIntegral.integral_sub (cρ.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),W.mean]
      simp
    change ∫ y in (0:ℝ)..(x+1), (ρ y-1) = ∫ y in (0:ℝ)..x, (ρ y-1)
    rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 x) (i x (x+1)),e,z,add_zero]
  let G (s t : ℝ) : ℝ := h ((γ s).1-(δ t).1)*ρ ((γ s).2-(δ t).2)*-(deriv δ t).2
    -h ((γ s).2-(δ t).2)*-(deriv δ t).1
  let H (s t : ℝ) : ℝ := h ((γ s).1-(δ t).1)*ρ ((γ s).2-(δ t).2)*(deriv γ s).2
    -h ((γ s).2-(δ t).2)*(deriv γ s).1
  let G' (s t : ℝ) : ℝ := (((ρ ((γ s).1-(δ t).1)-1)*(deriv γ s).1)*ρ ((γ s).2-(δ t).2)+
    h ((γ s).1-(δ t).1)*(deriv ρ ((γ s).2-(δ t).2)*(deriv γ s).2))*-(deriv δ t).2
    -((ρ ((γ s).2-(δ t).2)-1)*(deriv γ s).2)*-(deriv δ t).1
  let H' (s t : ℝ) : ℝ := (((ρ ((γ s).1-(δ t).1)-1)*-(deriv δ t).1)*ρ ((γ s).2-(δ t).2)+
    h ((γ s).1-(δ t).1)*(deriv ρ ((γ s).2-(δ t).2)*-(deriv δ t).2))*(deriv γ s).2
    -((ρ ((γ s).2-(δ t).2)-1)*-(deriv δ t).2)*(deriv γ s).1
  have dG (t s : ℝ) : HasDerivAt (fun s => G s t) (G' s t) s := by
    have a := (g1 s).sub_const (δ t).1
    have b := (g2 s).sub_const (δ t).2
    exact ((((hh _).comp s a).mul ((dρ _).comp s b)).mul_const _).sub (((hh _).comp s b).mul_const _)
  have dH (s t : ℝ) : HasDerivAt (fun t => H s t) (H' s t) t := by
    have a := (d1 t).const_sub (γ s).1
    have b := (d2 t).const_sub (γ s).2
    exact ((((hh _).comp t a).mul ((dρ _).comp t b)).mul_const _).sub (((hh _).comp t b).mul_const _)
  have cG : Continuous fun p : P => G' p.1 p.2 := by fun_prop
  have cH : Continuous fun p : P => H' p.1 p.2 := by fun_prop
  have hi (k : ℤ) (x : ℝ) : h (x+k) = h x := by simpa using ph.int_mul k x
  have ρi (k : ℤ) (x : ℝ) : ρ (x+k) = ρ x := by simpa using W.period.int_mul k x
  have hi' (k : ℤ) (x : ℝ) : h (x-k) = h x := by simpa [← sub_eq_add_neg] using hi (-k) x
  have ρi' (k : ℤ) (x : ℝ) : ρ (x-k) = ρ x := by simpa [← sub_eq_add_neg] using ρi (-k) x
  have g01 := C.step1 0
  have d01 := C.step2 0
  rw [zero_add] at g01 d01
  have zG (t : ℝ) : ∫ s in (0:ℝ)..1, G' s t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dG t s)
      ((cG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simp only [G,g01,Prod.fst_add,Prod.snd_add,add_sub_right_comm,hi,ρi,sub_self]
  have zH (s : ℝ) : ∫ t in (0:ℝ)..1, H' s t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dH s t)
      ((cH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simp only [H,d01,Prod.fst_add,Prod.snd_add,← sub_sub,hi',ρi',sub_self]
  have split (s t : ℝ) : ρ ((γ s).1-(δ t).1)*ρ ((γ s).2-(δ t).2)*-w γ δ (s,t) =
      G' s t-H' s t-((deriv γ s).1*(deriv δ t).2-(deriv γ s).2*(deriv δ t).1) := by
    simp only [G',H',w,det2]; ring
  have total : ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, G' s t = 0 := by
    rw [swap cG]; simp only [zG,intervalIntegral.integral_zero]
  have i1 (s : ℝ) : IntervalIntegrable (fun t => G' s t) volume 0 1 :=
    (cG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have i2 (s : ℝ) : IntervalIntegrable (fun t => H' s t) volume 0 1 :=
    (cH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have ints : (∫ s in (0:ℝ)..1, (deriv γ s).1) = m.1 ∧ (∫ s in (0:ℝ)..1, (deriv γ s).2) = m.2 ∧
      (∫ t in (0:ℝ)..1, (deriv δ t).1) = n.1 ∧ (∫ t in (0:ℝ)..1, (deriv δ t).2) = n.2 := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => g1 s) (cg.fst.intervalIntegrable _ _),g01]; simp
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => g2 s) (cg.snd.intervalIntegrable _ _),g01]; simp
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d1 s) (cd.fst.intervalIntegrable _ _),d01]; simp
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d2 s) (cd.snd.intervalIntegrable _ _),d01]; simp
  have inner (s : ℝ) : ∫ t in (0:ℝ)..1, ρ ((γ s).1-(δ t).1)*ρ ((γ s).2-(δ t).2)*-w γ δ (s,t) =
      (∫ t in (0:ℝ)..1, G' s t)-((deriv γ s).1*n.2-(deriv γ s).2*n.1) := by
    have j : ∫ t in (0:ℝ)..1, ((deriv γ s).1*(deriv δ t).2-(deriv γ s).2*(deriv δ t).1) =
        (deriv γ s).1*n.2-(deriv γ s).2*n.1 := by
      rw [intervalIntegral.integral_sub ((cd.snd.intervalIntegrable _ _).const_mul _)
        ((cd.fst.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,ints.2.2.1,ints.2.2.2]
    simp only [split]
    rw [intervalIntegral.integral_sub ((i1 s).sub (i2 s)) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (i1 s) (i2 s),zH,sub_zero,j]
  have cI : Continuous fun s => ∫ t in (0:ℝ)..1, G' s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0 1
  simp only [inner]
  rw [intervalIntegral.integral_sub (cI.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    total,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,ints.1,ints.2.1]
  ring
end mass

/-- The distance from the integers. -/
def dz (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

lemma dz_cont : Continuous dz := continuous_norm.comp (AddCircle.continuous_mk' 1)
lemma dz_near {x : ℝ} {k : ℤ} (h : |x-k| ≤ 1/2) : dz x = |x-k| := by
  have e : ((x-k : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_sub,sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨k,by simp⟩
  rw [dz,← e]
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using h)
lemma dz_round (x : ℝ) : dz x = |x-round x| := dz_near (abs_sub_round x)

/-- Weights that vanish outside a small neighbourhood of the integers. -/
lemma weight {r : ℝ} (h0 : 0 < r) (h1 : r < 1/2) :
    ∃ ρ, Weight ρ ∧ ∀ x, r ≤ dz x → ρ x = 0 := by
  let f (x : ℝ) : ℝ := Real.smoothTransition (Real.cos (2*Real.pi*x)-Real.cos (2*Real.pi*r))
  have pp := Real.pi_pos
  have cf : ContDiff ℝ 1 f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have fp : Function.Periodic f 1 := fun x => by
    simp only [f,mul_add,mul_one,Real.cos_add_two_pi]
  have f0 : 0 < f 0 := by
    refine Real.smoothTransition.pos_of_pos ?_
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2*Real.pi*r) le_rfl
      (by nlinarith) (by positivity)
    rw [mul_zero]; linarith
  have pos : 0 < ∫ x in (0:ℝ)..1, f x := intervalIntegral.integral_pos one_pos
    cf.continuous.continuousOn (fun x _ => Real.smoothTransition.nonneg _) ⟨0,by simp,f0⟩
  refine ⟨fun x => (∫ x in (0:ℝ)..1, f x)⁻¹*f x,⟨contDiff_const.mul cf,
    fun x => mul_nonneg (inv_pos.mpr pos).le (Real.smoothTransition.nonneg _),
    fun x => by simp only [fp x],?_⟩,fun x hx => ?_⟩
  · rw [intervalIntegral.integral_const_mul,inv_mul_cancel₀ pos.ne']
  · have z : f x = 0 := by
      refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ?_)
      have e : Real.cos (2*Real.pi*x) = Real.cos (2*Real.pi*dz x) := by
        have a : 2*Real.pi*|x-round x| = |2*Real.pi*(x-round x)| := by
          rw [abs_mul,abs_of_pos Real.two_pi_pos]
        rw [dz_round,a,Real.cos_abs,mul_sub,mul_comm _ ((round x : ℤ) : ℝ),Real.cos_sub_int_mul_two_pi]
      rw [e]
      have := abs_sub_round x
      rw [← dz_round] at this
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        (mul_le_mul_of_nonneg_left hx (by positivity))
    simp only [z,mul_zero]

/-- The integral of `ρ₂` over a disc around a lattice point. -/
lemma discMass {ρ : ℝ → ℝ} (W : Weight ρ) {η r : ℝ} (h0 : 0 < η) (h1 : η < 1/2) (hr : 2*r ≤ η)
    (z : ∀ x, r ≤ dz x → ρ x = 0) (k : ℤ × ℤ) :
    ∫ q in disc ((k.1:ℝ),(k.2:ℝ)) η, ρ q.1*ρ q.2 = 1 := by
  let B : Set P := Ioc ((k.1:ℝ)-1/2) (k.1-1/2+1) ×ˢ Ioc ((k.2:ℝ)-1/2) (k.2-1/2+1)
  have one (a : ℝ) : ∫ x in Ioc a (a+1), ρ x = 1 := by
    rw [← intervalIntegral.integral_of_le (by linarith),W.period.intervalIntegral_add_eq a 0,zero_add,W.mean]
  have full : ∫ q in B, ρ q.1*ρ q.2 = 1 := by
    rw [Measure.volume_eq_prod,setIntegral_prod_mul ρ ρ,one,one,one_mul]
  rw [← full]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioc.prod measurableSet_Ioc) (fun q hq => ?_) fun q hq => ?_
  · replace hq : (q.1-k.1)^2+(q.2-k.2)^2 < η^2 := hq
    have a := abs_lt.mp (abs_lt_of_sq_lt_sq (show (q.1-k.1)^2 < η^2 by nlinarith [sq_nonneg (q.2-k.2)]) h0.le)
    have b := abs_lt.mp (abs_lt_of_sq_lt_sq (show (q.2-k.2)^2 < η^2 by nlinarith [sq_nonneg (q.1-k.1)]) h0.le)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · obtain ⟨⟨⟨a,b⟩,c,d⟩,e⟩ := hq
    have e : η^2 ≤ (q.1-k.1)^2+(q.2-k.2)^2 := not_lt.mp e
    have x1 := dz_near (x := q.1) (k := k.1) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have x2 := dz_near (x := q.2) (k := k.2) (abs_le.mpr ⟨by linarith,by linarith⟩)
    by_cases l : r ≤ dz q.1
    · rw [z _ l,zero_mul]
    · have : r ≤ dz q.2 := by
        by_contra! l'
        push Not at l
        rw [x1] at l
        rw [x2] at l'
        rw [← sq_abs (q.1-k.1),← sq_abs (q.2-k.2)] at e
        nlinarith [abs_nonneg (q.1-k.1),abs_nonneg (q.2-k.2)]
      rw [z _ this,mul_zero]

section unit
variable {γ δ : ℝ → P} {m n : ℤ × ℤ} (C : Curves γ δ m n)
include C

def diff (γ δ : ℝ → P) (p : P) : P := γ p.1-δ p.2

lemma diff1 : ContDiff ℝ 1 (diff γ δ) :=
  (C.smooth1.comp contDiff_fst).sub (C.smooth2.comp contDiff_snd)

lemma diffJ (p : P) : det2 (ds (diff γ δ) p) (dt (diff γ δ) p) = -w γ δ p := by
  have g := (C.smooth1.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have d := (C.smooth2.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd
  have h : HasFDerivAt (diff γ δ) _ p := g.sub d
  have e1 : ds (diff γ δ) p = deriv γ p.1 := by rw [ds,h.fderiv]; simp
  have e2 : dt (diff γ δ) p = -deriv δ p.2 := by rw [dt,h.fderiv]; simp
  rw [e1,e2,w]
  simp only [det2,Prod.fst_neg,Prod.snd_neg]
  ring

lemma meet_closed : IsClosed (Meet γ δ) := by
  have L : IsClosed (range fun k : ℤ × ℤ => ((k.1:ℝ),(k.2:ℝ))) :=
    (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real).isClosed_range
  convert L.preimage (diff1 C).continuous using 1
  ext p
  exact ⟨fun ⟨k,h⟩ => ⟨k,h.symm⟩,fun ⟨k,h⟩ => ⟨k,h.symm⟩⟩

variable (gen : ∀ p ∈ Meet γ δ, LinearIndependent ℝ ![deriv γ p.1,deriv δ p.2])
include gen

lemma finiteQ : (Meet γ δ ∩ Q).Finite := by
  refine finite_of_isolated (Q_compact.inter_left (meet_closed C)) ?_
  rintro p ⟨hp,_⟩
  have nz : det2 (ds (diff γ δ) p) (dt (diff γ δ) p) ≠ 0 := by
    rw [diffJ C]; exact neg_ne_zero.mpr ((indep_iff _ _).mp (gen p hp))
  obtain ⟨r,hr,k⟩ := chart (diff1 C).contDiffAt nz univ_mem
  obtain ⟨W,_,c⟩ := k (min r (1/2)) (lt_min hr (by norm_num)) (min_le_left _ _)
  refine ⟨W,c.isOpen.mem_nhds c.mem,fun q hq hS => c.inj hq c.mem ?_⟩
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hS.1
  have im : diff γ δ q ∈ disc (diff γ δ p) (min r (1/2)) := c.image ▸ mem_image_of_mem _ hq
  replace im : ((diff γ δ q).1-(diff γ δ p).1)^2+((diff γ δ q).2-(diff γ δ p).2)^2 < (min r (1/2))^2 := im
  rw [show diff γ δ q = _ from hb,show diff γ δ p = _ from ha] at im ⊢
  have l : (min r (1/2))^2 ≤ 1/4 := by
    have := min_le_right r (1/2)
    have : 0 < min r (1/2) := lt_min hr (by norm_num)
    nlinarith
  have close (x y : ℤ) (z : ℝ) (h : ((x:ℝ)-y)^2+z^2 < 1/4) : x = y := by
    have : ((x:ℝ)-y)^2 < 1 := by nlinarith [sq_nonneg z]
    have : (x-y)^2 < 1 := by exact_mod_cast this
    by_contra ne
    have := sub_ne_zero.mpr ne
    have : 0 < (x-y)^2 := by positivity
    linarith
  have e1 := close b.1 a.1 ((b.2:ℝ)-a.2) (by simpa using im.trans_le l)
  have e2 := close b.2 a.2 ((b.1:ℝ)-a.1) (by rw [add_comm]; simpa using im.trans_le l)
  rw [e1,e2]

/-- Step 2 when no meeting lies on the border of the square. -/
lemma counted (inn : ∀ p ∈ Meet γ δ, p ∈ Q → p ∈ interior Q) :
    count (Meet γ δ ∩ cell) (w γ δ) = m.1*n.2-m.2*n.1 := by
  have fin := finiteQ C gen
  have cd := diff1 C
  have sets : Meet γ δ ∩ cell = Meet γ δ ∩ Q := by
    ext p
    refine ⟨fun h => ⟨h.1,Ico_subset_Icc_self h.2.1,Ico_subset_Icc_self h.2.2⟩,fun h => ⟨h.1,?_⟩⟩
    have i := inn p h.1 h.2
    rw [Q_interior] at i
    exact ⟨Ioo_subset_Ico_self i.1,Ioo_subset_Ico_self i.2⟩
  have nz : ∀ p ∈ Meet γ δ ∩ Q, det2 (ds (diff γ δ) p) (dt (diff γ δ) p) ≠ 0 := fun p hp => by
    rw [diffJ C]; exact neg_ne_zero.mpr ((indep_iff _ _).mp (gen p hp.1))
  obtain ⟨r,hr,k⟩ := charts fin (fun p _ => cd.contDiffAt) nz
    (N := fun _ => interior Q) fun p hp => isOpen_interior.mem_nhds (inn p hp.1 hp.2)
  let η := min r (1/4)
  have e0 : 0 < η := lt_min hr (by norm_num)
  have e1 : η < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨U,dis,ch⟩ := k η e0 (min_le_left _ _)
  let K := Q \ ⋃ p ∈ Meet γ δ ∩ Q, U p
  have cK : IsCompact K := Q_compact.diff (isOpen_biUnion fun p hp => (ch p hp).2.isOpen)
  -- a positive distance from the lattice outside the charts
  obtain ⟨a,ha,hle⟩ : ∃ a > 0, ∀ p ∈ K, a ≤ max (dz (diff γ δ p).1) (dz (diff γ δ p).2) := by
    have c : Continuous fun p => max (dz (diff γ δ p).1) (dz (diff γ δ p).2) :=
      (dz_cont.comp cd.continuous.fst).max (dz_cont.comp cd.continuous.snd)
    refine cK.exists_forall_le' c.continuousOn fun p hp => ?_
    by_contra! l
    have l1 : dz (diff γ δ p).1 = 0 := le_antisymm ((le_max_left _ _).trans l) (norm_nonneg _)
    have l2 : dz (diff γ δ p).2 = 0 := le_antisymm ((le_max_right _ _).trans l) (norm_nonneg _)
    rw [dz_round,abs_eq_zero,sub_eq_zero] at l1 l2
    have hS : p ∈ Meet γ δ ∩ Q := ⟨⟨(round (diff γ δ p).1,round (diff γ δ p).2),Prod.ext l1 l2⟩,hp.1⟩
    exact hp.2 (mem_biUnion hS (ch p hS).2.mem)
  obtain ⟨ρ,W,zero⟩ := weight (r := min η a/2) (half_pos (lt_min e0 ha))
    (by linarith [min_le_left η a])
  have cρ := W.smooth.continuous
  have cw : Continuous (w γ δ) := by
    have := (coords C).2.2.2.2
    have := this.1
    have := (coords C).2.2.2.2.2
    unfold w det2
    fun_prop
  have cdc := cd.continuous
  have cg : Continuous fun p : P => ρ (diff γ δ p).1*ρ (diff γ δ p).2*-w γ δ p := by fun_prop
  have S1 := step1 C W
  have S2 : ∫ p in Q, ρ (diff γ δ p).1*ρ (diff γ δ p).2*-w γ δ p = -((m.1:ℝ)*n.2-m.2*n.1) :=
    (integral_Q cg.continuousOn).symm.trans S1
  rw [split fin dis (fun p hp => ⟨(ch p hp).2.isOpen,(ch p hp).1.trans interior_subset⟩)
    (cg.continuousOn.integrableOn_compact Q_compact)] at S2
  have rest : ∫ p in K, ρ (diff γ δ p).1*ρ (diff γ δ p).2*-w γ δ p = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have l : min η a/2 ≤ max (dz (diff γ δ p).1) (dz (diff γ δ p).2) := by
      have := hle p hp
      have := min_le_right η a
      linarith
    rcases le_max_iff.mp l with l | l <;> rw [zero _ l] <;> ring
  have loc (p : P) (hp : p ∈ Meet γ δ ∩ Q) :
      ∫ q in U p, ρ (diff γ δ q).1*ρ (diff γ δ q).2*-w γ δ q = -(SignType.sign (w γ δ p) : ℝ) := by
    have H := (ch p hp).2.integral fun q : P => ρ q.1*ρ q.2
    simp only [diffJ C] at H
    obtain ⟨k,hk⟩ := hp.1
    rw [H,show diff γ δ p = _ from hk,discMass W e0 e1 (by linarith [min_le_left η a]) zero,
      Left.sign_neg,mul_one]
    simp
  change _+∫ p in K, _ = _ at S2
  rw [rest,add_zero,Finset.sum_congr rfl fun p hp => loc p (by simpa using hp),
    Finset.sum_neg_distrib,neg_inj] at S2
  rw [sets,count,finsum_mem_eq_finite_toFinset_sum _ fin]
  have : ((∑ p ∈ fin.toFinset, (SignType.sign (w γ δ p) : ℤ) : ℤ) : ℝ) = (m.1*n.2-m.2*n.1 : ℤ) := by
    push_cast
    exact S2
  exact_mod_cast this

/-- top.intersections.mod-two.proof, step 2, part (a). -/
theorem parta : (Meet γ δ ∩ cell).Finite ∧ count (Meet γ δ ∩ cell) (w γ δ) = m.1*n.2-m.2*n.1 := by
  have fin := finiteQ C gen
  refine ⟨fin.subset fun p h => ⟨h.1,Ico_subset_Icc_self h.2.1,Ico_subset_Icc_self h.2.2⟩,?_⟩
  have per {f : ℝ → P} {m : ℤ × ℤ} (h : ∀ s, f (s+1) = f s+((m.1:ℝ),(m.2:ℝ))) (k : ℤ) (s : ℝ) :
      f (s+k) = f s+(((k*m.1 : ℤ) : ℝ),((k*m.2 : ℤ) : ℝ)) := by
    have p : Function.Periodic (fun s => f s-s • ((m.1:ℝ),(m.2:ℝ))) 1 := fun s => by
      simp only [h,add_smul,one_smul]; abel
    have := p.int_mul k s
    simp only [mul_one,add_smul] at this
    have := sub_eq_iff_eq_add.mp this
    rw [this]
    ext <;> simp <;> ring
  have dper {f : ℝ → P} {m : ℤ × ℤ} (h : ∀ s, f (s+1) = f s+((m.1:ℝ),(m.2:ℝ))) (k : ℤ) (s : ℝ) :
      deriv f (s+k) = deriv f s := by
    rw [← deriv_comp_add_const,funext (per h k)]
    exact deriv_add_const _
  have hS (a b : ℤ) (p : P) : p+((a:ℝ),(b:ℝ)) ∈ Meet γ δ ↔ p ∈ Meet γ δ := by
    have e : γ (p.1+a)-δ (p.2+b) = γ p.1-δ p.2+
        (((a*m.1-b*n.1 : ℤ) : ℝ),((a*m.2-b*n.2 : ℤ) : ℝ)) := by
      rw [per C.step1,per C.step2]
      ext <;> simp <;> ring
    change (∃ k : ℤ × ℤ, γ (p.1+a)-δ (p.2+b) = _) ↔ ∃ k : ℤ × ℤ, γ p.1-δ p.2 = _
    rw [e]
    constructor
    · rintro ⟨k,h⟩
      refine ⟨(k.1-(a*m.1-b*n.1),k.2-(a*m.2-b*n.2)),?_⟩
      rw [eq_sub_of_add_eq h]
      ext <;> simp
    · rintro ⟨k,h⟩
      refine ⟨(k.1+(a*m.1-b*n.1),k.2+(a*m.2-b*n.2)),?_⟩
      rw [h]
      ext <;> simp
  have hw (a b : ℤ) (p : P) : w γ δ (p+((a:ℝ),(b:ℝ))) = w γ δ p := by
    change det2 (deriv γ (p.1+a)) (deriv δ (p.2+b)) = _
    rw [dper C.step1,dper C.step2]; rfl
  obtain ⟨c,off⟩ := offBorder hS fin
  have C' : Curves (fun s => γ (s+c.1)) (fun t => δ (t+c.2)) m n :=
    ⟨C.smooth1.comp (contDiff_id.add contDiff_const),C.smooth2.comp (contDiff_id.add contDiff_const),
      fun s => by simp only [add_right_comm s 1,C.step1],fun s => by simp only [add_right_comm s 1,C.step2]⟩
  have d1 : deriv (fun s => γ (s+c.1)) = fun s => deriv γ (s+c.1) := by
    ext1 s; exact deriv_comp_add_const _ _ _
  have d2 : deriv (fun s => δ (s+c.2)) = fun s => deriv δ (s+c.2) := by
    ext1 s; exact deriv_comp_add_const _ _ _
  rw [shift hS hw c,← counted C' (fun p hp => by rw [d1,d2]; exact gen (p+c) hp)
    fun p hp hQ => off p hp hQ]
  refine count_congr fun p _ => ?_
  simp only [w,d1,d2]
  rfl
end unit

/-- A sum of `k` numbers `±1` has the parity of `k`. -/
lemma parity {S : Set P} (fin : S.Finite) {v : P → ℝ} (h : ∀ p ∈ S, v p ≠ 0) :
    Even (count S v) ↔ Even S.ncard := by
  rw [← ZMod.intCast_eq_zero_iff_even,← ZMod.natCast_eq_zero_iff_even,count,
    finsum_mem_eq_finite_toFinset_sum _ fin,ncard_eq_toFinset_card S fin,Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_congr rfl fun p hp => ?_]
  rcases lt_or_gt_of_ne (h p (by simpa using hp)) with k | k
  · rw [sign_neg k]; decide
  · rw [sign_pos k]; decide

/-- top.intersections.mod-two.proof, step 3: closed curves in the plane. -/
theorem partc {γ δ : ℝ → P} (sg : ContDiff ℝ 1 γ) (sd : ContDiff ℝ 1 δ)
    (pg : Function.Periodic γ 1) (pd : Function.Periodic δ 1)
    (gen : ∀ p : P, γ p.1 = δ p.2 → LinearIndependent ℝ ![deriv γ p.1,deriv δ p.2]) :
    ({p | γ p.1 = δ p.2} ∩ cell).Finite ∧ Even ({p | γ p.1 = δ p.2} ∩ cell).ncard ∧
    count ({p | γ p.1 = δ p.2} ∩ cell) (w γ δ) = 0 := by
  obtain ⟨M,hM⟩ := (pg.isBounded_of_continuous one_ne_zero sg.continuous).exists_norm_le
  obtain ⟨N,hN⟩ := (pd.isBounded_of_continuous one_ne_zero sd.continuous).exists_norm_le
  have bd (s t : ℝ) : ‖γ s-δ t‖ ≤ M+N :=
    (norm_sub_le _ _).trans (add_le_add (hM _ (mem_range_self s)) (hN _ (mem_range_self t)))
  have M0 : 0 ≤ M+N := (norm_nonneg _).trans (bd 0 0)
  let ε := (M+N+1)⁻¹
  have e0 : 0 < ε := by positivity
  have small (s t : ℝ) : ‖ε • γ s-ε • δ t‖ < 1 := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg e0.le,inv_mul_lt_iff₀ (by positivity)]
    linarith [bd s t]
  have C : Curves (fun s => ε • γ s) (fun t => ε • δ t) (0,0) (0,0) :=
    ⟨sg.const_smul ε,sd.const_smul ε,fun s => by simp [pg s],fun t => by simp [pd t]⟩
  have same : Meet (fun s => ε • γ s) (fun t => ε • δ t) = {p | γ p.1 = δ p.2} := by
    ext p
    constructor
    · rintro ⟨k,hk⟩
      have b := small p.1 p.2
      rw [hk,Prod.norm_def,max_lt_iff] at b
      have z (k : ℤ) (h : ‖(k:ℝ)‖ < 1) : k = 0 := by
        rw [Real.norm_eq_abs] at h
        have : |k| < 1 := by exact_mod_cast h
        exact Int.abs_lt_one_iff.mp this
      rw [z _ b.1,z _ b.2] at hk
      have hk : ε • γ p.1-ε • δ p.2 = 0 := by rw [hk]; simp
      exact smul_right_injective P e0.ne' (sub_eq_zero.mp hk)
    · intro h
      have h : γ p.1 = δ p.2 := h
      exact ⟨(0,0),by simp only [h,sub_self,Int.cast_zero]; rfl⟩
  have d1 (s : ℝ) : deriv (fun s => ε • γ s) s = ε • deriv γ s :=
    ((sg.differentiable (by simp) s).hasDerivAt.const_smul ε).deriv
  have d2 (s : ℝ) : deriv (fun s => ε • δ s) s = ε • deriv δ s :=
    ((sd.differentiable (by simp) s).hasDerivAt.const_smul ε).deriv
  have ww (p : P) : w (fun s => ε • γ s) (fun t => ε • δ t) p = ε*ε*w γ δ p := by
    simp only [w,d1,d2,det2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have H := parta C fun p hp => by
    rw [same] at hp
    rw [indep_iff]
    change w (fun s => ε • γ s) (fun t => ε • δ t) p ≠ 0
    rw [ww]
    exact mul_ne_zero (by positivity) ((indep_iff _ _).mp (gen p hp))
  rw [same] at H
  have zero : count ({p | γ p.1 = δ p.2} ∩ cell) (w γ δ) = 0 := by
    have := H.2
    simp only [mul_zero,sub_zero] at this
    rw [← this]
    refine count_congr fun p _ => ?_
    rw [ww,sign_mul,sign_pos (mul_pos e0 e0),one_mul]
  exact ⟨H.1,(parity H.1 fun p hp => (indep_iff _ _).mp (gen p hp.1)).mp (by
    change Even (count _ (w γ δ))
    rw [zero]; simp),zero⟩

/-- top.intersections.mod-two.proof, all three parts. -/
theorem modTwo :
    (∀ (γ δ : ℝ → P) (m n : ℤ × ℤ), ContDiff ℝ 1 γ → ContDiff ℝ 1 δ →
      (∀ s, γ (s+1) = γ s+((m.1:ℝ),(m.2:ℝ))) → (∀ t, δ (t+1) = δ t+((n.1:ℝ),(n.2:ℝ))) →
      (∀ p ∈ Meet γ δ, LinearIndependent ℝ ![deriv γ p.1,deriv δ p.2]) →
      ((Meet γ δ ∩ cell).Finite ∧
        count (Meet γ δ ∩ cell) (fun p => det2 (deriv γ p.1) (deriv δ p.2)) = m.1*n.2-m.2*n.1) ∧
      (Even (m.1*n.2-m.2*n.1) → Even (Meet γ δ ∩ cell).ncard) ∧
      (Odd (m.1*n.2-m.2*n.1) → Odd (Meet γ δ ∩ cell).ncard)) ∧
    ∀ γ δ : ℝ → P, ContDiff ℝ 1 γ → ContDiff ℝ 1 δ →
      Function.Periodic γ 1 → Function.Periodic δ 1 →
      (∀ p : P, γ p.1 = δ p.2 → LinearIndependent ℝ ![deriv γ p.1,deriv δ p.2]) →
      ({p : P | γ p.1 = δ p.2} ∩ cell).Finite ∧ Even ({p : P | γ p.1 = δ p.2} ∩ cell).ncard ∧
      count ({p : P | γ p.1 = δ p.2} ∩ cell) (fun p => det2 (deriv γ p.1) (deriv δ p.2)) = 0 := by
  refine ⟨fun γ δ m n sg sd hg hd gen => ?_,fun _ _ sg sd pg pd gen => partc sg sd pg pd gen⟩
  have H := parta ⟨sg,sd,hg,hd⟩ gen
  have K := parity H.1 fun p hp => (indep_iff _ _).mp (gen p hp.1)
  change Even (count (Meet γ δ ∩ cell) (w γ δ)) ↔ _ at K
  rw [H.2] at K
  refine ⟨H,K.mp,fun o => ?_⟩
  rw [← Nat.not_even_iff_odd,← K,Int.not_even_iff_odd]
  exact o

end Arche.Lessons.VectorFields.ModTwo
