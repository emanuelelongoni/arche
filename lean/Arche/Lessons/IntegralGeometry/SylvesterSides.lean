import Arche.Lessons.IntegralGeometry.Santalo
import Mathlib.Probability.Distributions.Uniform

/-!
# Four random points: the number of sides of the hull (`geo.integral.sylvester`, part (a))
-/

namespace Arche.Lessons.IntegralGeometry.SylvesterSides
open Set Real MeasureTheory Lines Body SharedB ProbabilityTheory
open Santalo (through through_val mem_through)
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

/-! ### Sides of a line -/

/-- Twice the signed area of the triangle `x, y, z`. Its sign says on which side of the line
through `x` and `y` the point `z` lies. -/
def dt (x y z : Plane) : ℝ := (y 0 - x 0)*(z 1 - x 1) - (y 1 - x 1)*(z 0 - x 0)

lemma continuous_dt : Continuous fun q : Plane × Plane × Plane => dt q.1 q.2.1 q.2.2 := by
  unfold dt; fun_prop

lemma dt_chart (θ p t s : ℝ) (z : Plane) :
    dt (chart θ p t) (chart θ p s) z = (s-t)*(p-⟪z,u θ⟫) := by
  have h := sin_sq_add_cos_sq θ
  rw [inner_u]
  simp only [dt,chart,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u_zero,u_one,
    cos_add_pi_div_two,sin_add_pi_div_two]
  linear_combination (s-t)*p*h

/-- Any two different points in coordinates along their line. -/
lemma exists_chart {x y : Plane} (h : x ≠ y) : ∃ θ p t s, t ≠ s ∧ x = chart θ p t ∧
    y = chart θ p s ∧ through x y = mk θ p := by
  obtain ⟨θ,p,e⟩ := exists_mk (through x y)
  have hm := mem_through h
  rw [e] at hm
  obtain ⟨hx,hy⟩ := hm
  change _ ∈ lineSet θ p at hx hy
  rw [lineSet_eq_range] at hx hy
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨θ,p,t,s,by rintro rfl; exact h rfl,rfl,rfl,e⟩

/-- The line through `x ≠ y` is the set of the points with `dt x y z = 0`. -/
lemma mem_through_iff {x y : Plane} (h : x ≠ y) (z : Plane) :
    z ∈ (through x y).1 ↔ dt x y z = 0 := by
  obtain ⟨θ,p,t,s,hts,rfl,rfl,e⟩ := exists_chart h
  rw [e,dt_chart,mul_eq_zero]
  change ⟪z,u θ⟫ = p ↔ _
  constructor
  · intro h; right; linarith
  · rintro (h|h)
    · exact absurd (sub_eq_zero.mp h).symm hts
    · linarith

/-- A line has the area `0`. -/
lemma volume_line {x y : Plane} (h : x ≠ y) : volume {z | dt x y z = 0} = 0 := by
  obtain ⟨θ,p,t,s,hts,rfl,rfl,-⟩ := exists_chart h
  have e : {z | dt (chart θ p t) (chart θ p s) z = 0} = {z | ⟪z,u θ⟫ = p} := by
    ext z
    simp only [mem_ofPred_eq,dt_chart,mul_eq_zero]
    constructor
    · rintro (h|h)
      · exact absurd (sub_eq_zero.mp h).symm hts
      · linarith
    · intro h; right; linarith
  have hm : MeasurableSet {z : Plane | ⟪z,u θ⟫ = p} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [e,← lintegral_indicator_one hm,lintegral_chart θ (measurable_one.indicator hm)]
  simp only [indicator,mem_ofPred_eq,inner_chart]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [volume.ae_ne p] with q hq
  simp [hq]

/-- `F`: the area of the part of `K` on one side of the line through `x` and `y`, divided by
`A(K)`. -/
def share (K : Set Plane) (x y : Plane) : ℝ := A (K ∩ {z | 0 < dt x y z}) / A K

/-! ### Four points in general position -/

lemma isLinear_dt (c d : Plane) (k : ℝ) :
    Convex ℝ {z : Plane | 0 ≤ k * dt z c d} := by
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred_eq] at hx hy ⊢
  have e : k * dt (a•x+b•y) c d = a*(k*dt x c d)+b*(k*dt y c d) := by
    obtain rfl : b = 1-a := by linarith
    simp only [dt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [e]
  positivity

/-- When a point lies in the triangle of three others. -/
lemma mem_hull {a b c d : Plane} (h0 : dt b c d ≠ 0) (h1 : dt a c d ≠ 0) (h2 : dt a b d ≠ 0)
    (h3 : dt a b c ≠ 0) :
    a ∈ convexHull ℝ {b,c,d} ↔ 0 < dt b c d * dt a c d ∧ dt b c d * dt a b d < 0 ∧
      0 < dt b c d * dt a b c := by
  constructor
  · intro h
    have key (k : ℝ) (p q : Plane) (hb : 0 ≤ k * dt b p q) (hc : 0 ≤ k * dt c p q)
        (hd : 0 ≤ k * dt d p q) : 0 ≤ k * dt a p q :=
      convexHull_min (by rintro z (rfl|rfl|rfl) <;> assumption) (isLinear_dt p q k) h
    have s0 : 0 < dt b c d * dt b c d := mul_self_pos.mpr h0
    have e1 : dt c c d = 0 := by unfold dt; ring
    have e2 : dt d c d = 0 := by unfold dt; ring
    have e3 : dt b b d = 0 := by unfold dt; ring
    have e4 : dt c b d = -dt b c d := by unfold dt; ring
    have e5 : dt d b d = 0 := by unfold dt; ring
    have e6 : dt b b c = 0 := by unfold dt; ring
    have e7 : dt c b c = 0 := by unfold dt; ring
    have e8 : dt d b c = dt b c d := by unfold dt; ring
    have k1 := key (dt b c d) c d s0.le (by rw [e1,mul_zero]) (by rw [e2,mul_zero])
    have k2 := key (-dt b c d) b d (by rw [e3,mul_zero]) (by rw [e4]; linarith) (by rw [e5,mul_zero])
    have k3 := key (dt b c d) b c (by rw [e6,mul_zero]) (by rw [e7,mul_zero]) (by rw [e8]; exact s0.le)
    have n2 := mul_ne_zero h0 h2
    exact ⟨lt_of_le_of_ne k1 (mul_ne_zero h0 h1).symm,lt_of_le_of_ne (by linarith) n2,
      lt_of_le_of_ne k3 (mul_ne_zero h0 h3).symm⟩
  · rintro ⟨h1,h2,h3⟩
    have hs : 0 < dt b c d^2 := by positivity
    let w : Fin 3 → ℝ := ![dt b c d * dt a c d / dt b c d^2,-(dt b c d * dt a b d) / dt b c d^2,
      dt b c d * dt a b c / dt b c d^2]
    let z : Fin 3 → Plane := ![b,c,d]
    have hsum : ∑ i, w i = 1 := by
      simp only [w,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
      field_simp
      unfold dt; ring
    have ha : a = ∑ i, w i • z i := by
      simp only [w,z,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
      apply plane_ext <;> simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
        field_simp <;> unfold dt <;> ring
    rw [ha]
    apply (convex_convexHull ℝ {b,c,d}).sum_mem
    · intro i _
      fin_cases i <;> simp only [w] <;> apply div_nonneg _ hs.le
      · exact h1.le
      · exact (neg_pos.mpr h2).le
      · exact h3.le
    · exact hsum
    · intro i _
      apply subset_convexHull
      fin_cases i <;> simp [z]

/-- The other two points lie on the same side of the line through `x` and `y`. -/
def same (x y z w : Plane) : Prop := 0 < dt x y z * dt x y w

/-- One of the points lies in the triangle formed by the other three. -/
def inner (Q : Fin 4 → Plane) : Prop := ∃ i, Q i ∈ convexHull ℝ (Q '' {i}ᶜ)

set_option linter.unusedSimpArgs false in
open Classical in
/-- The numbers of the text for all signs of the four areas. -/
lemma signs {e0 e1 e2 e3 : ℝ} (n0 : e0 ≠ 0) (n1 : e1 ≠ 0) (n2 : e2 ≠ 0) (n3 : e3 ≠ 0)
    (rel : e0-e1+e2-e3 = 0) {J s1 s2 s3 s4 s5 s6 : Prop}
    (hh : J ↔ (0 < e0*e1 ∧ e0*e2 < 0 ∧ 0 < e0*e3) ∨ (0 < e1*e0 ∧ e1*(-e2) < 0 ∧ 0 < e1*(-e3)) ∨
      (0 < e2*(-e0) ∧ e2*(-e1) < 0 ∧ 0 < e2*e3) ∨ (0 < e3*e0 ∧ e3*e1 < 0 ∧ 0 < e3*e2))
    (h1 : s1 ↔ 0 < e3*e2) (h2 : s2 ↔ 0 < (-e3)*e1) (h3 : s3 ↔ 0 < (-e2)*(-e1))
    (h4 : s4 ↔ 0 < e3*e0) (h5 : s5 ↔ 0 < e2*(-e0)) (h6 : s6 ↔ 0 < e1*e0) :
    (if s1 then (1:ℝ) else 0) + (if s2 then 1 else 0) + (if s3 then 1 else 0) +
    (if s4 then 1 else 0) + (if s5 then 1 else 0) + (if s6 then 1 else 0) =
      4 - (if J then 1 else 0) := by
  rcases lt_or_gt_of_ne n0 with t0|t0 <;> rcases lt_or_gt_of_ne n1 with t1|t1 <;>
  rcases lt_or_gt_of_ne n2 with t2|t2 <;> rcases lt_or_gt_of_ne n3 with t3|t3 <;>
  first
  | (exfalso; linarith)
  | (simp only [mul_pos_iff,mul_neg_iff,neg_pos,neg_lt_zero,t0,t1,t2,t3,t0.not_gt,t1.not_gt,
      t2.not_gt,t3.not_gt,and_true,true_and,and_false,false_and,or_true,true_or,or_false,
      false_or,and_self,or_self] at hh h1 h2 h3 h4 h5 h6
     simp only [hh,h1,h2,h3,h4,h5,h6]
     norm_num)

open Classical in
/-- Step 1 for four points in general position: the number of the pairs that form a side of the
hull is `3` if one point lies in the triangle of the others, and `4` otherwise. -/
theorem count {Q : Fin 4 → Plane} (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → dt (Q i) (Q j) (Q k) ≠ 0) :
    (if same (Q 0) (Q 1) (Q 2) (Q 3) then (1:ℝ) else 0) +
    (if same (Q 0) (Q 2) (Q 1) (Q 3) then 1 else 0) +
    (if same (Q 0) (Q 3) (Q 1) (Q 2) then 1 else 0) +
    (if same (Q 1) (Q 2) (Q 0) (Q 3) then 1 else 0) +
    (if same (Q 1) (Q 3) (Q 0) (Q 2) then 1 else 0) +
    (if same (Q 2) (Q 3) (Q 0) (Q 1) then 1 else 0) = 4 - (if inner Q then 1 else 0) := by
  have i0 : Q '' {0}ᶜ = {Q 1,Q 2,Q 3} := by
    ext z; simp [Fin.exists_fin_succ,eq_comm]
  have i1 : Q '' {1}ᶜ = {Q 0,Q 2,Q 3} := by
    ext z; simp [Fin.exists_fin_succ,eq_comm]
  have i2 : Q '' {2}ᶜ = {Q 0,Q 1,Q 3} := by
    ext z; simp [Fin.exists_fin_succ,eq_comm]
  have i3 : Q '' {3}ᶜ = {Q 0,Q 1,Q 2} := by
    ext z; simp [Fin.exists_fin_succ,eq_comm]
  have hh : inner Q ↔ Q 0 ∈ convexHull ℝ {Q 1,Q 2,Q 3} ∨ Q 1 ∈ convexHull ℝ {Q 0,Q 2,Q 3} ∨
      Q 2 ∈ convexHull ℝ {Q 0,Q 1,Q 3} ∨ Q 3 ∈ convexHull ℝ {Q 0,Q 1,Q 2} := by
    unfold inner
    rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ]
    simp only [IsEmpty.exists_iff,or_false]
    change (Q 0 ∈ convexHull ℝ (Q '' {0}ᶜ) ∨ Q 1 ∈ convexHull ℝ (Q '' {1}ᶜ) ∨
      Q 2 ∈ convexHull ℝ (Q '' {2}ᶜ) ∨ Q 3 ∈ convexHull ℝ (Q '' {3}ᶜ)) ↔ _
    rw [i0,i1,i2,i3]
  rw [mem_hull (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide))
      (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide)),
    mem_hull (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide))
      (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide)),
    mem_hull (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide))
      (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide)),
    mem_hull (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide))
      (h _ _ _ (by decide) (by decide) (by decide)) (h _ _ _ (by decide) (by decide) (by decide))] at hh
  have n0 := h 1 2 3 (by decide) (by decide) (by decide)
  have n1 := h 0 2 3 (by decide) (by decide) (by decide)
  have n2 := h 0 1 3 (by decide) (by decide) (by decide)
  have n3 := h 0 1 2 (by decide) (by decide) (by decide)
  have rel : dt (Q 1) (Q 2) (Q 3) - dt (Q 0) (Q 2) (Q 3) + dt (Q 0) (Q 1) (Q 3) -
      dt (Q 0) (Q 1) (Q 2) = 0 := by unfold dt; ring
  have a1 : dt (Q 1) (Q 0) (Q 3) = -dt (Q 0) (Q 1) (Q 3) := by unfold dt; ring
  have a2 : dt (Q 1) (Q 0) (Q 2) = -dt (Q 0) (Q 1) (Q 2) := by unfold dt; ring
  have a3 : dt (Q 2) (Q 1) (Q 3) = -dt (Q 1) (Q 2) (Q 3) := by unfold dt; ring
  have a4 : dt (Q 2) (Q 0) (Q 3) = -dt (Q 0) (Q 2) (Q 3) := by unfold dt; ring
  have a5 : dt (Q 2) (Q 0) (Q 1) = dt (Q 0) (Q 1) (Q 2) := by unfold dt; ring
  have a6 : dt (Q 3) (Q 1) (Q 2) = dt (Q 1) (Q 2) (Q 3) := by unfold dt; ring
  have a7 : dt (Q 3) (Q 0) (Q 2) = dt (Q 0) (Q 2) (Q 3) := by unfold dt; ring
  have a8 : dt (Q 3) (Q 0) (Q 1) = dt (Q 0) (Q 1) (Q 3) := by unfold dt; ring
  have b1 : dt (Q 0) (Q 2) (Q 1) = -dt (Q 0) (Q 1) (Q 2) := by unfold dt; ring
  have b2 : dt (Q 0) (Q 3) (Q 1) = -dt (Q 0) (Q 1) (Q 3) := by unfold dt; ring
  have b3 : dt (Q 0) (Q 3) (Q 2) = -dt (Q 0) (Q 2) (Q 3) := by unfold dt; ring
  have b4 : dt (Q 1) (Q 2) (Q 0) = dt (Q 0) (Q 1) (Q 2) := by unfold dt; ring
  have b5 : dt (Q 1) (Q 3) (Q 0) = dt (Q 0) (Q 1) (Q 3) := by unfold dt; ring
  have b6 : dt (Q 1) (Q 3) (Q 2) = -dt (Q 1) (Q 2) (Q 3) := by unfold dt; ring
  have b7 : dt (Q 2) (Q 3) (Q 0) = dt (Q 0) (Q 2) (Q 3) := by unfold dt; ring
  have b8 : dt (Q 2) (Q 3) (Q 1) = dt (Q 1) (Q 2) (Q 3) := by unfold dt; ring
  simp only [a1,a2,a3,a4,a5,a6,a7,a8] at hh
  simp only [same,b1,b2,b3,b4,b5,b6,b7,b8]
  exact signs n0 n1 n2 n3 rel hh Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl

/-! ### Independent uniform points -/

section chance
variable {K : Set Plane}

/-- The uniform law on `K`. -/
def ν (K : Set Plane) : Measure Plane := cond volume K

lemma volume_ne_zero (hi : (interior K).Nonempty) : volume K ≠ 0 :=
  (Measure.measure_pos_of_nonempty_interior volume hi).ne'

lemma prob_ν (hK : IsBody K) (hi : (interior K).Nonempty) : IsProbabilityMeasure (ν K) :=
  cond_isProbabilityMeasure_of_finite (volume_ne_zero hi) hK.volume_ne_top

lemma abs_ν : ν K ≪ volume := cond_absolutelyContinuous

lemma measurableSet_pos (x y : Plane) : MeasurableSet {z | 0 < dt x y z} :=
  (isOpen_lt continuous_const (by unfold dt; fun_prop)).measurableSet

lemma share_eq (hK : IsBody K) (x y : Plane) :
    share K x y = (ν K).real {z | 0 < dt x y z} := by
  rw [share,ν,measureReal_def,cond_apply hK.measurableSet,ENNReal.toReal_mul,ENNReal.toReal_inv,
    A,A]
  ring

lemma dt_swap (x y z : Plane) : dt y x z = -dt x y z := by unfold dt; ring

/-- The shares of the two sides have the sum `1`. -/
lemma share_add (hK : IsBody K) (hi : (interior K).Nonempty) {x y : Plane} (h : x ≠ y) :
    share K x y + share K y x = 1 := by
  have := prob_ν hK hi
  have h0 : (ν K).real {z | dt x y z = 0} = 0 := by
    rw [measureReal_def,abs_ν (volume_line h)]; rfl
  have hc : (ν K).real {z | 0 < dt y x z} = (ν K).real {z | 0 < dt x y z}ᶜ := by
    apply measureReal_congr
    have h0' : ∀ᵐ z ∂ν K, dt x y z ≠ 0 := by
      apply abs_ν.ae_le
      exact measure_eq_zero_iff_ae_notMem.mp (volume_line h)
    filter_upwards [h0'] with z hz
    change (0 < dt y x z) ↔ ¬ (0 < dt x y z)
    rw [dt_swap,not_lt]
    exact ⟨fun h => by linarith,fun h => by
      have := lt_of_le_of_ne h hz
      linarith⟩
  rw [share_eq hK,share_eq hK,hc,probReal_compl_eq_one_sub (measurableSet_pos x y)]
  ring

/-- `F(1-F)` does not depend on the choice of the side. -/
lemma share_symm (hK : IsBody K) (hi : (interior K).Nonempty) (x y : Plane) :
    share K x y * (1 - share K x y) = share K y x * (1 - share K y x) := by
  rcases eq_or_ne x y with rfl|h
  · rfl
  have := share_add hK hi h
  rw [show share K y x = 1 - share K x y by linarith]; ring

lemma share_mem (hK : IsBody K) (hi : (interior K).Nonempty) (x y : Plane) :
    0 ≤ share K x y ∧ share K x y ≤ 1 := by
  have := prob_ν hK hi
  rw [share_eq hK]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

lemma measurable_share (hK : IsBody K) (hi : (interior K).Nonempty) :
    Measurable fun q : Plane × Plane => share K q.1 q.2 := by
  have := prob_ν hK hi
  simp_rw [share_eq hK]
  have hs : MeasurableSet {q : (Plane × Plane) × Plane | 0 < dt q.1.1 q.1.2 q.2} :=
    (isOpen_lt continuous_const (by unfold dt; fun_prop)).measurableSet
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

/-- The mean of `F(1-F)` for two independent uniform points. -/
def mean (K : Set Plane) : ℝ :=
  ∫ q : Plane × Plane, share K q.1 q.2 * (1 - share K q.1 q.2) ∂((ν K).prod (ν K))

lemma ae_ne (hK : IsBody K) (hi : (interior K).Nonempty) :
    ∀ᵐ q ∂((ν K).prod (ν K)), q.1 ≠ q.2 := by
  have := prob_ν hK hi
  have hs : MeasurableSet {q : Plane × Plane | q.1 = q.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  suffices h : ((ν K).prod (ν K)) {q : Plane × Plane | q.1 = q.2} = 0 from
    measure_eq_zero_iff_ae_notMem.mp h
  apply (Measure.measure_prod_null hs).mpr
  apply Filter.Eventually.of_forall
  intro x
  apply abs_ν
  have : Prod.mk x ⁻¹' {q : Plane × Plane | q.1 = q.2} = {x} := by
    ext y; simp [eq_comm]
  rw [this]; simp

/-- For a given line the other two points are on the same side with the probability
`F² + (1-F)²`. -/
lemma same_fibre (hK : IsBody K) (hi : (interior K).Nonempty) {x y : Plane} (h : x ≠ y) :
    ((ν K).prod (ν K)).real {q | same x y q.1 q.2} = 1 - 2*(share K x y * (1 - share K x y)) := by
  have := prob_ν hK hi
  have e : {q : Plane × Plane | same x y q.1 q.2} =
      {z | 0 < dt x y z} ×ˢ {z | 0 < dt x y z} ∪ {z | 0 < dt y x z} ×ˢ {z | 0 < dt y x z} := by
    ext q
    simp only [same,mem_ofPred_eq,mem_union,mem_prod,dt_swap x y,mul_pos_iff,neg_pos]
  rw [e,measureReal_union]
  · rw [measureReal_prod_prod,measureReal_prod_prod,← share_eq hK,← share_eq hK]
    have := share_add hK hi h
    rw [show share K y x = 1 - share K x y by linarith]; ring
  · apply disjoint_left.mpr
    rintro q ⟨h1,_⟩ ⟨h2,_⟩
    simp only [mem_ofPred_eq,dt_swap x y] at h1 h2
    linarith
  · exact (measurableSet_pos _ _).prod (measurableSet_pos _ _)

lemma measurableSet_same :
    MeasurableSet {q : (Plane × Plane) × (Plane × Plane) | same q.1.1 q.1.2 q.2.1 q.2.2} :=
  (isOpen_lt continuous_const (by unfold dt; fun_prop)).measurableSet

lemma integrable_mean (hK : IsBody K) (hi : (interior K).Nonempty) :
    Integrable (fun q : Plane × Plane => share K q.1 q.2 * (1 - share K q.1 q.2))
      ((ν K).prod (ν K)) := by
  have := prob_ν hK hi
  have hm := measurable_share hK hi
  apply Integrable.of_bound (hm.mul (measurable_const.sub hm)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro q
  obtain ⟨h0,h1⟩ := share_mem hK hi q.1 q.2
  change ‖share K q.1 q.2 * (1 - share K q.1 q.2)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 (by linarith))]
  nlinarith

lemma same_total (hK : IsBody K) (hi : (interior K).Nonempty) :
    (((ν K).prod (ν K)).prod ((ν K).prod (ν K))).real
      {q | same q.1.1 q.1.2 q.2.1 q.2.2} = 1 - 2*mean K := by
  have := prob_ν hK hi
  have hg := integrable_mean hK hi
  unfold mean
  have hf := fun q : Plane × Plane => fun h : q.1 ≠ q.2 => same_fibre hK hi h
  have hae := ae_ne hK hi
  have hp : IsProbabilityMeasure ((ν K).prod (ν K)) := inferInstance
  generalize (ν K).prod (ν K) = m at *
  rw [measureReal_def,Measure.prod_apply measurableSet_same,← integral_toReal
    (measurable_measure_prodMk_left measurableSet_same).aemeasurable
    (Filter.Eventually.of_forall fun q => measure_lt_top _ _)]
  have e : (fun q => (m (Prod.mk q ⁻¹'
      {q : (Plane × Plane) × (Plane × Plane) | same q.1.1 q.1.2 q.2.1 q.2.2})).toReal) =ᵐ[m]
      fun q => 1 - 2*(share K q.1 q.2 * (1 - share K q.1 q.2)) := by
    filter_upwards [hae] with q hq
    exact hf q hq
  rw [integral_congr_ae e,integral_sub (integrable_const _) (hg.const_mul 2),integral_const_mul]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 4 → Ω → Plane}

/-- The joint law of two pairs of the four points. -/
lemma law (hU : ∀ i, pdf.IsUniform (X i) K P volume) (hX : iIndepFun X P)
    (hK : IsBody K) (hi : (interior K).Nonempty)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    P.map (fun ω => ((X i ω,X j ω),(X k ω,X l ω))) = ((ν K).prod (ν K)).prod ((ν K).prod (ν K)) := by
  have := prob_ν hK hi
  have hP : IsProbabilityMeasure P := (hU 0).isProbabilityMeasure (volume_ne_zero hi) hK.volume_ne_top
  have hm (i) : AEMeasurable (X i) P := (hU i).aemeasurable
  have h1 := hX.indepFun_prodMk_prodMk₀ hm i j k l hik hil hjk hjl
  have two {i j : Fin 4} (h : i ≠ j) : P.map (fun ω => (X i ω,X j ω)) = (ν K).prod (ν K) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hm i) (hm j)).mp (hX.indepFun h),(hU i).map_eq,
      (hU j).map_eq]; rfl
  rw [(indepFun_iff_map_prod_eq_prod_map_map ((hm i).prodMk (hm j)) ((hm k).prodMk (hm l))).mp h1,
    two hij,two hkl]

lemma law_pair (hU : ∀ i, pdf.IsUniform (X i) K P volume) (hX : iIndepFun X P)
    (hK : IsBody K) (hi : (interior K).Nonempty) {i j : Fin 4} (h : i ≠ j) :
    P.map (fun ω => (X i ω,X j ω)) = (ν K).prod (ν K) := by
  have hP : IsProbabilityMeasure P := (hU 0).isProbabilityMeasure (volume_ne_zero hi) hK.volume_ne_top
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hU i).aemeasurable (hU j).aemeasurable).mp
    (hX.indepFun h),(hU i).map_eq,(hU j).map_eq]; rfl

/-- With probability `1` no three of the points lie on a line. -/
lemma general (hU : ∀ i, pdf.IsUniform (X i) K P volume) (hX : iIndepFun X P)
    (hK : IsBody K) (hi : (interior K).Nonempty) :
    ∀ᵐ ω ∂P, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → dt (X i ω) (X j ω) (X k ω) ≠ 0 := by
  have := prob_ν hK hi
  simp only [ae_all_iff]
  intro i j k hij hik hjk
  obtain ⟨l,h1,h2,h3⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l := by revert i j k; decide
  have hl := law hU hX hK hi hij hik h1 hjk h2 h3
  have hm : AEMeasurable (fun ω => ((X i ω,X j ω),(X k ω,X l ω))) P :=
    ((hU i).aemeasurable.prodMk (hU j).aemeasurable).prodMk
      ((hU k).aemeasurable.prodMk (hU l).aemeasurable)
  have hs : MeasurableSet {q : (Plane × Plane) × (Plane × Plane) | dt q.1.1 q.1.2 q.2.1 = 0} :=
    (isClosed_eq (by unfold dt; fun_prop) continuous_const).measurableSet
  refine ae_of_ae_map (p := fun q => dt q.1.1 q.1.2 q.2.1 ≠ 0) hm ?_
  rw [hl]
  suffices h : (((ν K).prod (ν K)).prod ((ν K).prod (ν K)))
      {q : (Plane × Plane) × (Plane × Plane) | dt q.1.1 q.1.2 q.2.1 = 0} = 0 from
    measure_eq_zero_iff_ae_notMem.mp h
  apply (Measure.measure_prod_null hs).mpr
  filter_upwards [ae_ne hK hi] with q hq
  have e : Prod.mk q ⁻¹' {q : (Plane × Plane) × (Plane × Plane) | dt q.1.1 q.1.2 q.2.1 = 0} =
      {z | dt q.1 q.2 z = 0} ×ˢ univ := by ext z; simp
  rw [e,Measure.prod_prod,abs_ν (volume_line hq),zero_mul]; rfl

lemma integral_one_of {S : Set Ω} (h : NullMeasurableSet S P) :
    ∫ ω, S.indicator (1 : Ω → ℝ) ω ∂P = P.real S := by
  rw [integral_indicator₀ h]; simp

open Classical in
/-- Certifies part (a) of `geo.integral.sylvester.proof`: for four independent uniform points
`p(K) = 12 E(F(1-F)) - 2`. -/
theorem sides (hU : ∀ i, pdf.IsUniform (X i) K P volume) (hX : iIndepFun X P)
    (hK : IsBody K) (hi : (interior K).Nonempty) :
    P.real {ω | inner fun i => X i ω} = 12*mean K - 2 := by
  have hP : IsProbabilityMeasure P := (hU 0).isProbabilityMeasure (volume_ne_zero hi) hK.volume_ne_top
  let S (i j k l : Fin 4) : Set Ω := {ω | same (X i ω) (X j ω) (X k ω) (X l ω)}
  let f (i j k l : Fin 4) (ω : Ω) : ℝ := if same (X i ω) (X j ω) (X k ω) (X l ω) then 1 else 0
  have key {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l) :
      Integrable (f i j k l) P ∧ ∫ ω, f i j k l ω ∂P = 1 - 2*mean K := by
    have hm : AEMeasurable (fun ω => ((X i ω,X j ω),(X k ω,X l ω))) P :=
      ((hU i).aemeasurable.prodMk (hU j).aemeasurable).prodMk
        ((hU k).aemeasurable.prodMk (hU l).aemeasurable)
    have hn : NullMeasurableSet (S i j k l) P := hm.nullMeasurableSet_preimage measurableSet_same
    have e : f i j k l = (S i j k l).indicator 1 := by
      funext ω; simp only [f,S,indicator,mem_ofPred_eq]; rfl
    rw [e]
    refine ⟨(integrable_indicator_iff₀ hn).mpr (integrable_const _).integrableOn,?_⟩
    rw [integral_one_of hn,← same_total hK hi,← law hU hX hK hi hij hik hil hjk hjl hkl,
      map_measureReal_apply_of_aemeasurable hm measurableSet_same]
    rfl
  obtain ⟨i1,e1⟩ := key (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i2,e2⟩ := key (i := 0) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i3,e3⟩ := key (i := 0) (j := 3) (k := 1) (l := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i4,e4⟩ := key (i := 1) (j := 2) (k := 0) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i5,e5⟩ := key (i := 1) (j := 3) (k := 0) (l := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i6,e6⟩ := key (i := 2) (j := 3) (k := 0) (l := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let N : Ω → ℝ := f 0 1 2 3 + f 0 2 1 3 + f 0 3 1 2 + f 1 2 0 3 + f 1 3 0 2 + f 2 3 0 1
  have hN : Integrable N P := ((((i1.add i2).add i3).add i4).add i5).add i6
  have eN : ∫ ω, N ω ∂P = 6*(1-2*mean K) := by
    simp only [N]
    rw [integral_add' ((((i1.add i2).add i3).add i4).add i5) i6,
      integral_add' (((i1.add i2).add i3).add i4) i5,integral_add' ((i1.add i2).add i3) i4,
      integral_add' (i1.add i2) i3,integral_add' i1 i2,e1,e2,e3,e4,e5,e6]
    ring
  have hc : ∀ᵐ ω ∂P, {ω | inner fun i => X i ω}.indicator (1 : Ω → ℝ) ω = 4 - N ω := by
    filter_upwards [general hU hX hK hi] with ω hω
    have h := count (Q := fun i => X i ω) hω
    simp only [N,f,indicator,mem_ofPred_eq,Pi.one_apply,Pi.add_apply]
    linarith
  have hn : NullMeasurableSet {ω | inner fun i => X i ω} P := by
    have h1 : AEMeasurable ({ω | inner fun i => X i ω}.indicator (1 : Ω → ℝ)) P :=
      (aemeasurable_const.sub hN.aemeasurable).congr (hc.mono fun ω h => h.symm)
    have h2 := h1.nullMeasurableSet_preimage (measurableSet_singleton (1:ℝ))
    convert h2 using 1
    ext ω
    by_cases h : inner fun i => X i ω <;> simp [indicator,h]
  rw [← integral_one_of hn,integral_congr_ae hc,integral_sub (integrable_const _) hN,eN]
  simp; ring

/-- The mean of `F(1-F)` for the line through any two of the points. -/
theorem mean_eq (hU : ∀ i, pdf.IsUniform (X i) K P volume) (hX : iIndepFun X P)
    (hK : IsBody K) (hi : (interior K).Nonempty) {i j : Fin 4} (h : i ≠ j) :
    ∫ ω, share K (X i ω) (X j ω) * (1 - share K (X i ω) (X j ω)) ∂P = mean K := by
  have hm := measurable_share hK hi
  have hF : Measurable fun q : Plane × Plane => share K q.1 q.2 * (1 - share K q.1 q.2) :=
    hm.mul (measurable_const.sub hm)
  rw [mean,← law_pair hU hX hK hi h,integral_map
    ((hU i).aemeasurable.prodMk (hU j).aemeasurable) hF.aestronglyMeasurable]

end chance

end
end Arche.Lessons.IntegralGeometry.SylvesterSides
