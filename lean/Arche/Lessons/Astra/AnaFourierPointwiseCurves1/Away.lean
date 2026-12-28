import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Localize

/-! # The second mean value estimate away from the discontinuity -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Away

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared Kernel Gibbs

/-- The second mean value formula in the differentiable case needed here.
Integration by parts makes the quotient a weighted average of the
primitive, with a nonnegative endpoint contribution. -/
lemma second_mean {a b : ℝ} (ab : a ≤ b) {g g' F f : ℝ → ℝ}
    (dg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (df : ∀ t ∈ Icc a b, HasDerivAt F (f t) t)
    (ig : IntervalIntegrable g' volume a b) (ifr : IntervalIntegrable f volume a b)
    (pos : 0 < g a) (nonneg : 0 ≤ g b) (neg : ∀ t ∈ Icc a b, g' t ≤ 0) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, g t * f t) = g a * (∫ t in a..ξ, f t) := by
  have cg : ContinuousOn g (Icc a b) := fun t h ↦ (dg t h).continuousAt.continuousWithinAt
  have c : ContinuousOn F (Icc a b) := fun t h ↦ (df t h).continuousAt.continuousWithinAt
  have cg' : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le ab]
  have c' : ContinuousOn F (uIcc a b) := by rwa [uIcc_of_le ab]
  have sub : Ioo (min a b) (max a b) ⊆ Icc a b := by
    rw [min_eq_left ab,max_eq_right ab]
    exact Ioo_subset_Icc_self
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cg' c'
    (fun t h ↦ dg t (sub h)) (fun t h ↦ df t (sub h)) ig ifr
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t h ↦ dg t (by rwa [← uIcc_of_le ab])) ig
  obtain ⟨l,hl,lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) c
  obtain ⟨r,hr,hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) c
  have L := intervalIntegral.integral_mono_on ab (ig.mul_continuousOn c') (ig.mul_const (F l))
    (fun t ht ↦ mul_le_mul_of_nonpos_left (lo ht) (neg t ht))
  have U := intervalIntegral.integral_mono_on ab (ig.mul_const (F r)) (ig.mul_continuousOn c')
    (fun t ht ↦ mul_le_mul_of_nonpos_left (hi ht) (neg t ht))
  rw [intervalIntegral.integral_mul_const,u] at L U
  have hb : b ∈ Icc a b := ⟨ab,le_rfl⟩
  let v := g b * F b - ∫ t in a..b, g' t * F t
  have m : v / g a ∈ Icc (F l) (F r) := by
    unfold v
    rw [mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor
    · linarith only [L,mul_le_mul_of_nonneg_left (lo hb) nonneg]
    linarith only [U,mul_le_mul_of_nonneg_left (hi hb) nonneg]
  obtain ⟨ξ,hξ,e⟩ := isPreconnected_Icc.intermediate_value hl hr c m
  have s : uIcc a ξ ⊆ Icc a b := by
    rw [uIcc_of_le hξ.1]
    exact Icc_subset_Icc le_rfl hξ.2
  have i := ifr.mono_set (show uIcc a ξ ⊆ uIcc a b by rwa [uIcc_of_le ab])
  refine ⟨ξ,hξ,?_⟩
  rw [parts,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ df t (s ht)) i,e,
    mul_sub,mul_div_cancel₀ _ pos.ne']
  unfold v
  ring

def freq (n : ℕ) := width n * π
lemma positive (n : ℕ) : 0 < freq n := mul_pos (width_pos _) Real.pi_pos

def prim (n : ℕ) (t : ℝ) := -Real.cos (freq n * t) / freq n
lemma dprim (n : ℕ) (t : ℝ) :
    HasDerivAt (prim n) (Real.sin (freq n * t)) t := by
  have p := positive n
  convert (((hasDerivAt_id' t).const_mul (freq n)).cos.neg.div_const (freq n)) using 1
  · rfl
  field_simp

lemma linear (n : ℕ) (a b : ℝ) :
    |∫ t in a..b, Real.sin (freq n*t)| ≤ 2 / freq n := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ dprim n t)
    (Continuous.intervalIntegrable (by fun_prop) _ _),prim,prim,← sub_div,abs_div,
    abs_of_pos (positive _)]
  apply div_le_div_of_nonneg_right _ (positive _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_neg]
  linarith [Real.abs_cos_le_one (freq n * a),Real.abs_cos_le_one (freq n * b)]


lemma tail (n : ℕ) {y : ℝ} (p : 0 < y) (q : y ≤ 1/2) :
    ∃ ξ ∈ Icc y (1/2), (∫ t in y..1/2, D n t) =
      (Real.sin (π*y))⁻¹ * (∫ t in y..ξ, Real.sin (freq n*t)) := by
  let g (t : ℝ) := (Real.sin (π*t))⁻¹
  let dg (t : ℝ) := -(Real.cos (π*t) * π) / Real.sin (π*t)^2
  have pos (t : ℝ) (ht : t ∈ Icc y (1/2)) := sin_pos (p.trans_le ht.1) ht.2
  have d (t : ℝ) (ht : t ∈ Icc y (1/2)) : HasDerivAt g (dg t) t := by
    have r : HasDerivAt (fun z ↦ π*z) π t := by
      simpa using (hasDerivAt_id' t).const_mul π
    exact r.sin.inv (pos t ht).ne'
  have ci : ContinuousOn dg (uIcc y (1/2)) := by
    rw [uIcc_of_le q]
    have a : Continuous (fun t : ℝ ↦ -(Real.cos (π*t)*π)) := by fun_prop
    have b : Continuous (fun t : ℝ ↦ Real.sin (π*t)^2) := by fun_prop
    exact a.continuousOn.div b.continuousOn fun t ht ↦ pow_ne_zero _ (pos t ht).ne'
  have neg (t : ℝ) (ht : t ∈ Icc y (1/2)) : dg t ≤ 0 := by
    have u := p.trans_le ht.1
    have c := Real.cos_nonneg_of_mem_Icc (x := π*t)
      ⟨by nlinarith [Real.pi_pos],by nlinarith [ht.2,Real.pi_pos]⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg c Real.pi_pos.le)) (sq_nonneg _)
  have e : (∫ t in y..1/2, D n t) = ∫ t in y..1/2, g t * Real.sin (freq n*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le q] at ht
    rw [D_quot n (p.trans_le ht.1) ht.2,div_eq_inv_mul]
    rfl
  rw [e]
  exact second_mean q d (fun t _ ↦ dprim n t) ci.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (inv_pos.mpr (sin_pos p q)) (inv_nonneg.mpr (pos _ ⟨q,le_rfl⟩).le) neg

lemma odd (n : ℕ) (x : ℝ) : s n (-x) = -s n x := by
  rw [← s_per n (-x),show -x+1 = 1-x by ring,s_odd]

lemma error (n : ℕ) {η y : ℝ} (p : 0 < η) (h : y ∈ Icc η (1/2)) :
    |s n y - w y| ≤ 2 / (freq n * Real.sin (π*η)) := by
  have t := p.trans_le h.1
  obtain ⟨ξ,_,e⟩ := tail n t h.2
  have v := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((D_cont n).intervalIntegrable 0 y) ((D_cont n).intervalIntegrable y (1/2))
  rw [D_half] at v
  have z : s n y - w y = -(∫ u in y..1/2, D n u) := by
    rw [s_eq,P,w_in t (by linarith [h.2])]
    linarith
  rw [z,abs_neg,e,abs_mul,abs_of_pos (inv_pos.mpr (sin_pos t h.2)),
    div_mul_eq_div_div,div_eq_inv_mul (2/freq n)]
  exact mul_le_mul ((inv_le_inv₀ (sin_pos t h.2) (sin_pos p (h.1.trans h.2))).mpr
    (Localize.sine_mono p h)) (linear n y ξ) (abs_nonneg _)
    (inv_nonneg.mpr (sin_pos p (h.1.trans h.2)).le)

lemma sawtail {η : ℝ} (p : 0 < η) (q : η ≤ 1/2) :
    TendstoUniformlyOn s w atTop {y | η ≤ |y| ∧ |y| ≤ 1/2} := by
  have a : Tendsto (fun n ↦ 2 / (freq n * Real.sin (π*η))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((widens.atTop_mul_const Real.pi_pos).atTop_mul_const (sin_pos p q))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε u ↦ ?_
  filter_upwards [a.eventually (gt_mem_nhds u)] with n hn y hy
  rw [dist_comm,Real.dist_eq]
  have h : |y| ∈ Icc η (1/2) := hy
  have r := (error n p h).trans_lt hn
  rcases le_total 0 y with t|t
  · rwa [abs_of_nonneg t] at r
  have z : w (-y) = - w y := by
    have b := p.trans_le hy.1
    rw [abs_of_nonpos t] at b h
    rw [w_in b (by linarith [h.2]),← w_per y,w_in (by linarith [h.2]) (by linarith)]
    ring
  rwa [abs_of_nonpos t,odd,z,neg_sub_neg,abs_sub_comm] at r

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Away
