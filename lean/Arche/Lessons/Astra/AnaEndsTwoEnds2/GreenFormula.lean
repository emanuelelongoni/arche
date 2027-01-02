import Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.GreenFormula

open Set Filter MeasureTheory Topology Shared
noncomputable section

variable {P : Coeff} {q f u v y z : F} {l r : BC} {c : ℂ}

def K (c : ℂ) (u y : F) (x s : ℝ) := u (min x s) * y (max x s) / c

def A (P : Coeff) (u f : F) (x : ℝ) := ∫ s in P.a..x, u s * f s
def B (P : Coeff) (y f : F) (x : ℝ) := ∫ s in x..P.b, y s * f s
def U (P : Coeff) (c : ℂ) (u y f : F) (x : ℝ) :=
  (y x * A P u f x + u x * B P y f x) / c
def V (P : Coeff) (c : ℂ) (u v y z f : F) (x : ℝ) :=
  (z x * A P u f x + v x * B P y f x) / c

theorem continuousK (c : ℂ) (cu : ContinuousOn u P.I) (cy : ContinuousOn y P.I) :
    ContinuousOn (K c u y).uncurry (P.I ×ˢ P.I) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.mul
  · exact cu.comp (continuous_fst.min continuous_snd).continuousOn
      (fun _ h => min_rec' (fun t => t ∈ P.I) h.1 h.2)
  · exact cy.comp (continuous_fst.max continuous_snd).continuousOn
      (fun _ h => max_rec' (fun t => t ∈ P.I) h.1 h.2)

lemma integrable {a b : ℝ} (ha : a ∈ P.I) (hb : b ∈ P.I) (hf : ContinuousOn f P.I) :
    IntervalIntegrable f volume a b :=
  (hf.mono ((convex_Icc P.a P.b).ordConnected.uIcc_subset ha hb)).intervalIntegrable

theorem split (c : ℂ) (cu : ContinuousOn u P.I) (cy : ContinuousOn y P.I)
    (hf : ContinuousOn f P.I) :
    EqOn (fun x => ∫ s in P.a..P.b, K c u y x s * f s) (U P c u y f) P.I := by
  intro x hx
  have hg : ContinuousOn (fun s => K c u y x s * f s) P.I :=
    ((continuousK c cu cy).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hx, hs⟩)).mul hf
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable P.left hx hg) (integrable hx P.right hg)]
  unfold U A B
  rw [add_div, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_div]
  congr 1
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx.1] at hs
    simp only [K, min_eq_right hs.2, max_eq_left hs.2]
    ring
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx.2] at hs
    simp only [K, min_eq_left hs.1, max_eq_right hs.1]
    ring

lemma primitive {a : ℝ} (ha : a ∈ P.I) (hf : ContinuousOn f P.I)
    (t : ℝ) (ht : t ∈ P.I) :
    HasDerivWithinAt (fun x => ∫ s in a..x, f s) (f t) P.I t := by
  have hm : MeasurableSet P.I := measurableSet_Icc
  have : TendstoIxxClass Ioc (𝓟 P.I) (𝓟 P.I) :=
    tendstoIxxClass_principal.mpr fun _ hx _ hy => Ioc_subset_Icc_self.trans
      ((convex_Icc P.a P.b).ordConnected.out hx hy)
  have : intervalIntegral.FTCFilter t (𝓝[P.I] t) (𝓝[P.I] t) :=
    { toTendstoIxxClass := tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin ht
      le_nhds := inf_le_left
      meas_gen := hm.nhdsWithin_isMeasurablyGenerated _ }
  exact intervalIntegral.integral_hasDerivWithinAt_right (integrable ha ht hf)
    (hf.stronglyMeasurableAtFilter_nhdsWithin hm t) (hf t ht)

theorem solution (hu : Sol P q 0 u v) (hy : Sol P q 0 y z)
    (hl : l.holds P P.a u v) (hr : r.holds P P.b y z)
    (hc : ∀ x ∈ P.I, W u v y z x = -c) (h0 : c ≠ 0)
    (hf : ContinuousOn f P.I) :
    Adm P q l r f (U P c u y f) (V P c u v y z f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have da : HasDerivWithinAt (A P u f) (u x * f x) P.I x :=
      primitive P.left (hu.cu.mul hf) x hx
    have db : HasDerivWithinAt (B P y f) (-(y x * f x)) P.I x := by
      have t := (primitive P.right (hy.cu.mul hf) x hx).neg
      have e : B P y f = -(fun t => ∫ s in P.b..t, (y * f) s) := by
        funext t
        exact intervalIntegral.integral_symm _ _
      rw [e]
      exact t
    constructor
    · convert ((((hy x hx).1.mul da).add ((hu x hx).1.mul db)).div_const c) using 1 <;> try rfl
      unfold V
      ring
    · convert ((((hy x hx).2.mul da).add ((hu x hx).2.mul db)).div_const c) using 1 <;> try rfl
      unfold U
      simp only [Pi.zero_apply, sub_zero]
      have e := hc x hx
      unfold W at e
      field_simp
      linear_combination -(f x) * e
  · unfold BC.holds at *
    simp only [U,V,A,intervalIntegral.integral_same, mul_zero, zero_add]
    linear_combination (B P y f P.a / c) * hl
  · unfold BC.holds at *
    simp only [U,V,B,intervalIntegral.integral_same, mul_zero, add_zero]
    linear_combination (A P u f P.b / c) * hr

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.GreenFormula
