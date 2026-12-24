import Mathlib
open Set Filter intervalIntegral
open scoped Topology
namespace Arche.Lessons.Variations.Lemma

variable {a b : ℝ}

def Test (a b : ℝ) (u v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc a b) ∧ (∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t) ∧
  u a = 0 ∧ u b = 0

def ramp (x : ℝ) := max x 0 ^ 2

lemma dramp (x : ℝ) : HasDerivAt ramp (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [ramp, max_eq_right (le_of_lt hy)]
  · have l : HasDerivWithinAt ramp 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro y hy
        simp [ramp, max_eq_right (show y ≤ 0 from hy)]
      · simp [ramp]
    have r : HasDerivWithinAt ramp 0 (Ici 0) 0 := by
      have d : HasDerivAt (fun y : ℝ => y^2) 0 0 := by
        simpa using! (hasDerivAt_id' (0 : ℝ)).pow 2
      apply d.hasDerivWithinAt.congr
      · intro y hy
        simp [ramp, max_eq_left (show 0 ≤ y from hy)]
      · simp [ramp]
    simpa using l.union r
  · rw [max_eq_left h.le]
    have d : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [ramp, max_eq_left (le_of_lt hy)]

set_option maxHeartbeats 800000 in
lemma nonpos {h : ℝ → ℝ} (ab : a < b) (hc : ContinuousOn h (Icc a b))
    (H : ∀ u v, Test a b u v → (∫ t in a..b, h t * u t) = 0)
    (x : ℝ) (hx : x ∈ Icc a b) : h x ≤ 0 := by
  by_contra! hp
  have cl : x ∈ closure (Ioo a b) := by rwa [closure_Ioo ab.ne]
  have := mem_closure_iff_nhdsWithin_neBot.mp cl
  obtain ⟨y,hy,py⟩ := ((eventually_mem_nhdsWithin (s := Ioo a b) (a := x)).and
    ((hc x hx |>.mono Ioo_subset_Icc_self).eventually (lt_mem_nhds hp))).exists
  have N : Ioo a b ∩ {z | 0 < h z} ∈ 𝓝 y :=
    inter_mem (isOpen_Ioo.mem_nhds hy)
      ((hc.continuousAt (Icc_mem_nhds hy.1 hy.2)) (lt_mem_nhds py))
  obtain ⟨c,d,⟨cy,yd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp N
  let u := fun t => ramp (t-c) * ramp (d-t)
  let v := fun t => 2 * max (t-c) 0 * ramp (d-t) + ramp (t-c) * (2 * max (d-t) 0 * (-1))
  have du (t : ℝ) : HasDerivAt u (v t) t := by
    simpa [u,v,Function.comp_def,Pi.mul_def] using!
      ((dramp (t-c)).comp t ((hasDerivAt_id' t).sub_const c)).mul
        ((dramp (d-t)).comp t ((hasDerivAt_id' t).const_sub d))
  have off (t : ℝ) (ht : t ∉ Ioo c d) : u t = 0 := by
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with h1|h1
    · simp [u,ramp,max_eq_right (sub_nonpos.mpr h1)]
    · simp [u,ramp,max_eq_right (sub_nonpos.mpr h1)]
  have test : Test a b u v := by
    refine ⟨by unfold v ramp; exact Continuous.continuousOn (by fun_prop), fun t _ => (du t).hasDerivWithinAt,
      off a (fun ha => (lt_irrefl a (sub ha).1.1)), off b (fun hb => (lt_irrefl b (sub hb).1.2))⟩
  have pos := integral_pos (f := fun t => h t * u t) ab (hc.mul (show Continuous u from
    continuous_iff_continuousAt.mpr fun t => (du t).continuousAt).continuousOn)
  apply (H u v test).not_gt
  apply pos
  · intro t _
    by_cases ht : t ∈ Ioo c d
    · exact mul_nonneg (le_of_lt (show 0 < h t from (sub ht).2)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp [off t ht]
  · refine ⟨y,Ioo_subset_Icc_self hy,mul_pos py ?_⟩
    unfold u ramp
    have hcy := sub_pos.mpr cy
    have := sub_pos.mpr yd
    positivity

/-- ana.variations.lemma.proof (a), by a quartic bump of either sign. -/
theorem fundamental {h : ℝ → ℝ} (ab : a < b) (hc : ContinuousOn h (Icc a b))
    (H : ∀ u v, Test a b u v → (∫ t in a..b, h t * u t) = 0) :
    ∀ x ∈ Icc a b, h x = 0 := by
  intro x hx
  refine le_antisymm (nonpos ab hc H x hx) (neg_nonpos.mp (nonpos ab hc.neg ?_ x hx))
  intro u v hv
  simp [neg_mul, integral_neg,H u v hv]

/-- ana.variations.lemma.proof (b), testing with the primitive of the centered function. -/
theorem duBois {h : ℝ → ℝ} (ab : a < b) (hc : ContinuousOn h (Icc a b))
    (H : ∀ u v, Test a b u v → (∫ t in a..b, h t * v t) = 0) :
    ∃ c, ∀ x ∈ Icc a b, h x = c := by
  let c := (∫ t in a..b, h t) / (b-a)
  let v := fun t => h t - c
  have vc : ContinuousOn v (Icc a b) := hc.sub continuousOn_const
  have vi : IntervalIntegrable v MeasureTheory.volume a b := vc.intervalIntegrable_of_Icc ab.le
  have zero : (∫ t in a..b, v t) = 0 := by
    unfold v c
    rw [integral_sub (hc.intervalIntegrable_of_Icc ab.le) intervalIntegrable_const,
      integral_const, smul_eq_mul, mul_div_cancel₀ _ (sub_pos.mpr ab).ne', sub_self]
  let w := fun t => v (max a (min t b))
  have wc : Continuous w := vc.comp_continuous (by fun_prop)
    (fun t => ⟨le_max_left _ _, max_le ab.le (min_le_right _ _)⟩)
  have we (t) (ht : t ∈ Icc a b) : w t = v t := by
    simp [w,min_eq_left ht.2,max_eq_right ht.1]
  let u := fun t => ∫ s in a..t, w s
  have test : Test a b u v := by
    refine ⟨vc, fun t ht => ?_, by simp [u], ?_⟩
    · rw [← we t ht]
      exact (integral_hasDerivAt_right (wc.intervalIntegrable _ _)
        (wc.stronglyMeasurableAtFilter _ _) wc.continuousAt).hasDerivWithinAt
    · exact (integral_congr (by rw [uIcc_of_le ab.le]; exact we)).trans zero
  have sq : (∫ t in a..b, (v t)^2) = 0 := by
    have eq : (fun t => v t ^ 2) = fun t => h t * v t - c * v t := by
      ext t; unfold v; ring
    rw [eq,integral_sub (f := fun t => h t * v t) ((hc.mul vc).intervalIntegrable_of_Icc ab.le) (vi.const_mul c),
      integral_const_mul,H u v test,zero,mul_zero,sub_zero]
  refine ⟨c,fun x hx => ?_⟩
  by_contra hn
  exact sq.not_gt (integral_pos ab (vc.pow 2) (fun _ _ => sq_nonneg _)
    ⟨x,hx,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩)

/-- ana.variations.lemma.proof. Both forms of the fundamental lemma. -/
theorem both {h : ℝ → ℝ} (ab : a < b) (hc : ContinuousOn h (Icc a b)) :
    ((∀ u v, Test a b u v → (∫ t in a..b, h t * u t) = 0) →
      ∀ x ∈ Icc a b, h x = 0) ∧
    ((∀ u v, Test a b u v → (∫ t in a..b, h t * v t) = 0) →
      ∃ c, ∀ x ∈ Icc a b, h x = c) :=
  ⟨fundamental ab hc, duBois ab hc⟩

end Arche.Lessons.Variations.Lemma
