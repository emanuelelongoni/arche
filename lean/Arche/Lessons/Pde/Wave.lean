import Mathlib
noncomputable section
set_option maxHeartbeats 800000

namespace Arche.Lessons.Pde.Wave
open MeasureTheory Set
abbrev Field := ℝ → ℝ → ℝ

-- Record the continuous partials together with the chain rule on straight lines.
def C (u : Field) := ContinuousOn (Function.uncurry u) {z : ℝ × ℝ | 0 ≤ z.2}

structure Jet (u X T : Field) : Prop where
  cx : C X
  ct : C T
  dx : ∀ x t, 0 ≤ t → HasDerivAt (fun y => u y t) (X x t) x
  line : ∀ (r : ℝ → ℝ) v s, 0 ≤ s → HasDerivAt r v s →
    HasDerivWithinAt (fun a => u (r a) a) (T (r s) s + v * X (r s) s) (Ici 0) s

structure Sol (c : ℝ) (f g : ℝ → ℝ) (u X T A B : Field) : Prop where
  first : Jet u X T
  space : Jet X A B
  time : Jet T B (fun x t => c^2 * A x t)
  initial : ∀ x, u x 0 = f x
  velocity : ∀ x, T x 0 = g x

variable {c : ℝ} {f g : ℝ → ℝ} {u X T A B : Field}

lemma constantAlong {v : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (d : ∀ s ∈ Icc 0 t, HasDerivWithinAt v 0 (Ici 0) s) : v t = v 0 := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := v) (f' := fun _ => (0 : ℝ)) ht
    (fun s hs => (d s hs).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (d s (Ioo_subset_Icc_self hs)).hasDerivAt (Ici_mem_nhds hs.1))
    intervalIntegrable_const
  apply sub_eq_zero.mp
  simpa using eq.symm

def ray (f g : ℝ → ℝ) (b y : ℝ) := g y + b * deriv f y

/-- ana.pde.wave.proof, step 1 for both signs of the speed. -/
theorem travel (h : Sol c f g u X T A B) (b : ℝ) (hb : b^2 = c^2)
    (x t : ℝ) (ht : 0 ≤ t) :
    T x t + b * X x t = ray f g b (x + b*t) := by
  let r := fun s => x + b * (t - s)
  have d (s : ℝ) : HasDerivAt r (-b) s := by
    simpa [r] using (((hasDerivAt_id' s).const_sub t).const_mul b).const_add x
  have eq := constantAlong (v := fun s => T (r s) s + b * X (r s) s) ht (by
    intro s hs
    have e := (h.time.line r _ s hs.1 (d s)).add
      ((h.space.line r _ s hs.1 (d s)).const_mul b)
    convert e using 1
    rw [← hb]
    ring)
  have ini (y : ℝ) : X y 0 = deriv f y := by
    have e := (h.first.dx y 0 le_rfl).deriv
    simp_rw [h.initial] at e
    exact e.symm
  simpa [r, h.velocity, ini, ray] using eq

def primitive (g : ℝ → ℝ) (y : ℝ) := ∫ s in (0 : ℝ)..y, g s

def formula (c : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :=
  (f (x+c*t) + f (x-c*t))/2 + 1/(2*c) * ∫ s in x-c*t..x+c*t, g s

lemma dp (hg : Continuous g) (y : ℝ) : HasDerivAt (primitive g) (g y) y :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

def profile (f g : ℝ → ℝ) (b y : ℝ) := f y / 2 + primitive g y / (2*b)

lemma split (hg : Continuous g) (x t : ℝ) :
    formula c f g x t = profile f g c (x+c*t) + profile f g (-c) (x+ -c*t) := by
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (x-c*t)) (hg.intervalIntegrable _ (x+c*t))
  unfold formula profile primitive
  rw [show x+ -c*t = x-c*t by ring, eq_sub_iff_add_eq'.mpr e]
  ring

/-- ana.pde.wave.proof, step 2. Integrate the half-sum using its explicit primitive. -/
theorem determined (hc : 0 < c) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (h : Sol c f g u X T A B) (x t : ℝ) (ht : 0 ≤ t) :
    u x t = formula c f g x t := by
  have part (b : ℝ) (hb : b ≠ 0) (s : ℝ) :
      HasDerivAt (fun a => profile f g b (x+b*a)) (ray f g b (x+b*s)/2) s := by
    have d := ((((hf.differentiable (by decide)) (x+b*s)).hasDerivAt.div_const 2).add
      ((dp hg.continuous (x+b*s)).div_const (2*b))).comp s
        (((hasDerivAt_id' s).const_mul b).const_add x)
    apply d.congr_deriv
    unfold ray
    field_simp
    ring
  have eq := constantAlong (v := fun s => u x s -
    (profile f g c (x+c*s) + profile f g (-c) (x+ -c*s))) ht (by
    intro s hs
    have d := (h.first.line (fun _ => x) 0 s hs.1 (hasDerivAt_const _ _)).sub
      ((part c hc.ne' s).add (part (-c) (neg_ne_zero.mpr hc.ne') s)).hasDerivWithinAt
    apply d.congr_deriv
    rw [← travel h c rfl x s hs.1, ← travel h (-c) (by ring) x s hs.1]
    ring)
  rw [← split hg.continuous, ← split hg.continuous] at eq
  simpa [formula,h.initial,sub_eq_zero] using eq

def super (c : ℝ) (F G : ℝ → ℝ) : Field := fun x t => F (x+c*t) + G (x+ -c*t)
def speed (c : ℝ) (F : ℝ → ℝ) := fun y => c * F y

lemma combine {F G P Q : ℝ → ℝ} (p : ∀ y, HasDerivAt F (P y) y)
    (q : ∀ y, HasDerivAt G (Q y) y) (cp : Continuous P) (cq : Continuous Q) :
    Jet (super c F G) (super c P Q) (super c (speed c P) (speed (-c) Q)) := by
  constructor
  · apply Continuous.continuousOn
    unfold Function.uncurry super
    fun_prop
  · apply Continuous.continuousOn
    unfold Function.uncurry super speed
    fun_prop
  · intro x t _
    simpa [super,Function.comp_def,Pi.add_def] using
      ((p (x+c*t)).comp x ((hasDerivAt_id' x).add_const (c*t))).add
      ((q (x+ -c*t)).comp x ((hasDerivAt_id' x).add_const (-c*t)))
  · intro r v s _ dr
    have d := ((p (r s+c*s)).comp s (dr.add ((hasDerivAt_id' s).const_mul c))).add
      ((q (r s+ -c*s)).comp s (dr.add ((hasDerivAt_id' s).const_mul (-c))))
    apply HasDerivAt.hasDerivWithinAt
    apply d.congr_deriv
    unfold super speed
    ring

/-- ana.pde.wave.proof, step 2 converse. The two profiles give a classical solution. -/
theorem existsSolution (hc : 0 < c) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ∃ X T A B, Sol c f g (formula c f g) X T A B := by
  let P := fun b y => deriv f y / 2 + g y / (2*b)
  have p (b y : ℝ) : HasDerivAt (profile f g b) (P b y) y :=
    (((hf.differentiable (by decide)) y).hasDerivAt.div_const 2).add
      ((dp hg.continuous y).div_const (2*b))
  have df : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) f from hf)).2.2
  have smooth (b : ℝ) : ContDiff ℝ 1 (P b) :=
    (df.div_const 2).add (hg.div_const _)
  let R := fun b => deriv (P b)
  have r (b y : ℝ) : HasDerivAt (P b) (R b y) y :=
    ((smooth b).differentiable one_ne_zero y).hasDerivAt
  have cr (b : ℝ) : Continuous (R b) := (contDiff_one_iff_deriv.mp (smooth b)).2
  have rs (b y : ℝ) : HasDerivAt (speed b (P b)) (speed b (R b) y) y :=
    (r b y).const_mul b
  have cs (b : ℝ) : Continuous (speed b (R b)) := continuous_const.mul (cr b)
  have eq : formula c f g = super c (profile f g c) (profile f g (-c)) :=
    funext fun x => funext fun t => split hg.continuous x t
  refine ⟨super c (P c) (P (-c)), super c (speed c (P c)) (speed (-c) (P (-c))),
    super c (R c) (R (-c)), super c (speed c (R c)) (speed (-c) (R (-c))), ?_⟩
  constructor
  · rw [eq]
    exact combine (p c) (p (-c)) (smooth c).continuous (smooth (-c)).continuous
  · exact combine (r c) (r (-c)) (cr c) (cr (-c))
  · convert combine (c := c) (rs c) (rs (-c)) (cs c) (cs (-c)) using 1
    funext x t
    unfold super speed
    ring
  · intro x
    simp [formula]
  · intro x
    simp only [super,speed,P,mul_zero,add_zero]
    field_simp
    ring

/-- ana.pde.wave.proof (a), dependence on the closed interval. -/
theorem dependence {F G : ℝ → ℝ} {x t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (ef : EqOn f F (Icc (x-c*t) (x+c*t))) (eg : EqOn g G (Icc (x-c*t) (x+c*t))) :
    formula c f g x t = formula c F G x t := by
  have le : x-c*t ≤ x+c*t := by linarith [mul_nonneg hc.le ht]
  unfold formula
  rw [ef (right_mem_Icc.mpr le), ef (left_mem_Icc.mpr le),
    intervalIntegral.integral_congr (show EqOn g G (uIcc (x-c*t) (x+c*t)) by
      rwa [uIcc_of_le le])]

def density (c : ℝ) (X T : Field) (t x : ℝ) := T x t ^ 2 + c^2 * X x t ^ 2

/-- ana.pde.wave.proof (b). Integrate the squares of the two translated data. -/
theorem energy (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (h : Sol c f g u X T A B)
    (fi : Integrable fun x => deriv f x ^ 2) (gi : Integrable fun x => g x ^ 2)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (density c X T t) ∧
    (1/2 : ℝ) * (∫ x, density c X T t x) = 1/2 * ∫ x, density c X T 0 x := by
  let R := fun b y => ray f g b y ^ 2
  have ri (b : ℝ) : Integrable (R b) := by
    have df : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ (1+1) f from hf)).2.2
    have rc : Continuous (R b) := (hg.continuous.add
      (continuous_const.mul df.continuous)).pow 2
    apply (gi.add (fi.const_mul (b^2))).const_mul (2 : ℝ) |>.mono' rc.aestronglyMeasurable
    filter_upwards with x
    simp only [R,ray,Real.norm_eq_abs,abs_sq,Pi.add_apply]
    nlinarith [sq_nonneg (g x - b * deriv f x)]
  have step (s : ℝ) (hs : 0 ≤ s) :
      Integrable (density c X T s) ∧
      (∫ x, density c X T s x) = ((∫ x, R c x) + ∫ x, R (-c) x)/2 := by
    have tr (b : ℝ) : Integrable (fun x => R b (x+b*s)) :=
      (measurePreserving_add_right (volume : Measure ℝ) (b*s)).integrable_comp_of_integrable (g := R b) (ri b)
    have de : density c X T s = fun x => (R c (x+c*s) + R (-c) (x+ -c*s))/2 := by
      funext x
      unfold R density
      rw [← travel h c rfl x s hs, ← travel h (-c) (by ring) x s hs]
      ring
    rw [de]
    refine ⟨((tr c).add (tr (-c))).div_const 2, ?_⟩
    rw [integral_div, integral_add (tr c) (tr (-c)),
      integral_add_right_eq_self (R c), integral_add_right_eq_self (R (-c))]
  exact ⟨(step t ht).1, by rw [(step t ht).2, (step 0 le_rfl).2]⟩

/-- ana.pde.wave.proof. Existence, uniqueness on the half-plane, finite
propagation and conservation of the finite energy for square-integrable data. -/
theorem wave (hc : 0 < c) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∃ X T A B, Sol c f g (formula c f g) X T A B) ∧
    (∀ u X T A B, Sol c f g u X T A B → ∀ x t, 0 ≤ t → u x t = formula c f g x t) ∧
    (∀ F G x t, 0 ≤ t → EqOn f F (Icc (x-c*t) (x+c*t)) →
      EqOn g G (Icc (x-c*t) (x+c*t)) → formula c f g x t = formula c F G x t) ∧
    (∀ u X T A B, Sol c f g u X T A B →
      (Integrable fun x => deriv f x ^ 2) → (Integrable fun x => g x ^ 2) →
      ∀ t, 0 ≤ t → Integrable (density c X T t) ∧
      (1/2 : ℝ) * (∫ x, density c X T t x) = 1/2 * ∫ x, density c X T 0 x) :=
  ⟨existsSolution hc hf hg, fun _ _ _ _ _ h => determined hc hf hg h,
    fun _ _ _ _ ht => dependence hc ht, fun _ _ _ _ _ h => energy hf hg h⟩

end Arche.Lessons.Pde.Wave
