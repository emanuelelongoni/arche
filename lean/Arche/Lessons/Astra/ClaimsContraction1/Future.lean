import Arche.Lessons.Contractions.Picard

noncomputable section
namespace Arche.Lessons.Astra.ClaimsContraction1.Future

open Set Filter Function Topology
open Arche.Lessons.Contractions.Gronwall Arche.Lessons.Contractions.Picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b L : ℝ} {F : ℝ × E → E} {a : E}

def step (F : ℝ × E → E) (a : E) (y : ℝ → E) (t : ℝ) :=
  a + ∫ s in (0:ℝ)..t, F (s, y s)

def solves (F : ℝ × E → E) (a : E) (b : ℝ) (y : ℝ → E) :=
  y 0 = a ∧ ∀ t ∈ Icc 0 b, HasDerivWithinAt y (F (t,y t)) (Icc 0 b) t

variable (cf : ContinuousOn F (Icc 0 b ×ˢ univ))
    (lip : ∀ t ∈ Icc 0 b, ∀ y z : E, ‖F (t,y) - F (t,z)‖ ≤ L * ‖y-z‖)

include cf
omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma fieldCont {x : ℝ → E} (cx : ContinuousOn x (Icc 0 b)) :
    ContinuousOn (fun s => F (s,x s)) (Icc 0 b) :=
  cf.comp (continuousOn_id.prodMk cx) (fun _ hs => ⟨hs,mem_univ _⟩)

private lemma stepDeriv {x : ℝ → E} (cx : ContinuousOn x (Icc 0 b))
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (step F a x) (F (t,x t)) (Icc 0 b) t :=
  (primitive (fieldCont cf cx) ht).const_add a

private lemma preserves {x : ℝ → E} (cx : ContinuousOn x (Icc 0 b)) :
    ContinuousOn (step F a x) (Icc 0 b) :=
  fun _ ht => (stepDeriv cf cx ht).continuousWithinAt

private lemma equiv (hb : 0 ≤ b) (x : ℝ → E) :
    solves F a b x ↔ ContinuousOn x (Icc 0 b) ∧ EqOn x (step F a x) (Icc 0 b) := by
  constructor
  · rintro ⟨h0,hd⟩
    have cx : ContinuousOn x (Icc 0 b) := fun t ht => (hd t ht).continuousWithinAt
    refine ⟨cx, fun t ht => ?_⟩
    unfold step
    rw [recover (fieldCont cf cx) hd ht, h0, add_sub_cancel]
  · rintro ⟨cx,e⟩
    exact ⟨by simpa [step] using e (left_mem_Icc.mpr hb),
      fun _ ht => (stepDeriv cf cx ht).congr (fun _ => @e _) (e ht)⟩

include lip
omit [CompleteSpace E] in
private lemma diff {x y : ℝ → E} (cx : ContinuousOn x (Icc 0 b))
    (cy : ContinuousOn y (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    dist (step F a x t) (step F a y t) ≤ ∫ s in (0:ℝ)..t, L * dist (x s) (y s) := by
  unfold step
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
    (integ (fieldCont cf cx) ht) (integ (fieldCont cf cy) ht)]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply intervalIntegral.integral_mono_on ht.1
    (integ ((fieldCont cf cx).sub (fieldCont cf cy)).norm ht)
    (integ (continuousOn_const.mul (show ContinuousOn (fun s => dist (x s) (y s)) (Icc 0 b) by
      simp only [dist_eq_norm]
      exact (cx.sub cy).norm)) ht)
  intro s hs
  change _ ≤ L * dist (x s) (y s)
  rw [dist_eq_norm]
  exact lip s ⟨hs.1, hs.2.trans ht.2⟩ _ _


private lemma walk (hl : 0 ≤ L) {x y : ℝ → E}
    (cx : ContinuousOn x (Icc 0 b)) (cy : ContinuousOn y (Icc 0 b))
    (hfix : EqOn x (step F a x) (Icc 0 b)) :
    TendstoUniformlyOn (fun n : ℕ => (step F a)^[n] y) x atTop (Icc 0 b) := by
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (cx.sub cy)
  have cont (n : ℕ) : ContinuousOn ((step F a)^[n] y) (Icc 0 b) := by
    induction n with
    | zero => exact cy
    | succ n ih => rw [iterate_succ_apply']; exact preserves cf ih
  have est (n : ℕ) : ∀ t ∈ Icc 0 b,
      dist (x t) ((step F a)^[n] y t) ≤ (L*(t-0))^n / n.factorial * |D| := by
    induction n with
    | zero =>
      intro t ht
      simpa [dist_eq_norm] using (hd t ht).trans (le_abs_self D)
    | succ n ih =>
      intro t ht
      rw [hfix ht, iterate_succ_apply', ← integratePower]
      apply (diff cf lip cx (cont n) ht).trans
      apply intervalIntegral.integral_mono_on ht.1
        (integ (continuousOn_const.mul (show ContinuousOn
          (fun s => dist (x s) ((step F a)^[n] y s)) (Icc 0 b) by
            simp only [dist_eq_norm]
            exact (cx.sub (cont n)).norm)) ht)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro s hs
      exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩) hl
  have hlim : Tendsto (fun n : ℕ => (L*b)^n / n.factorial * |D|) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (L*b)).mul_const |D|
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  apply lt_of_le_of_lt (est n t ht) (lt_of_le_of_lt _ hn)
  rw [sub_zero]
  have ht0 := ht.1
  gcongr
  exact ht.2

/-- Global Picard iteration. The derivatives at the endpoints are one-sided,
and the function values outside the time interval are immaterial. -/
theorem one_future (hb : 0 < b) (a : E) :
    ∃ x : ℝ → E, solves F a b x ∧
      (∀ y, solves F a b y → EqOn y x (Icc 0 b)) ∧
      ∀ y, ContinuousOn y (Icc 0 b) →
        TendstoUniformlyOn (fun n : ℕ => (step F a)^[n] y) x atTop (Icc 0 b) := by
  have lip' : ∀ t ∈ Icc 0 b, ∀ y z : E, ‖F (t,y) - F (t,z)‖ ≤ |L| * ‖y-z‖ :=
    fun t ht y z => (lip t ht y z).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  let val := fun (x : C(Icc 0 b,E)) s => x (projIcc 0 b hb.le s)
  have cv : ∀ x, ContinuousOn (val x) (Icc 0 b) :=
    fun x => (x.continuous.comp continuous_projIcc).continuousOn
  let T : C(Icc 0 b,E) → C(Icc 0 b,E) := fun x =>
    ⟨fun t => step F a (val x) t, continuousOn_iff_continuous_domRestrict.mp
      (preserves cf (cv x))⟩
  obtain ⟨u,hu,uniq⟩ := power hb.le (abs_nonneg L) T
    (fun x y t => diff cf lip' (cv x) (cv y) t.property)
  have hx : EqOn (val u) (step F a (val u)) (Icc 0 b) := by
    intro t ht
    unfold val
    rw [projIcc_of_mem hb.le ht]
    exact congrArg (fun z : C(Icc 0 b,E) => z ⟨t,ht⟩) hu.symm
  refine ⟨val u, (equiv cf hb.le _).mpr ⟨cv u,hx⟩, ?_,
    fun y cy => walk cf lip' (abs_nonneg L) (cv u) cy hx⟩
  intro y hy
  obtain ⟨cy,eq⟩ := (equiv cf hb.le _).mp hy
  let z : C(Icc 0 b,E) := ⟨fun t => y t, continuousOn_iff_continuous_domRestrict.mp cy⟩
  have ez : EqOn y (val z) (Icc 0 b) := by
    intro t ht
    simp [val,projIcc_of_mem hb.le ht,z]
    rfl
  have hz : IsFixedPt T z := by
    apply ContinuousMap.ext
    intro t
    change step F a (val z) t = y t
    rw [eq t.property]
    apply congrArg (a + ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    intro s hs
    dsimp only
    rw [← ez (show s ∈ Icc 0 b from ⟨hs.1,hs.2.trans t.property.2⟩)]
  rwa [uniq z hz] at ez

end Arche.Lessons.Astra.ClaimsContraction1.Future

