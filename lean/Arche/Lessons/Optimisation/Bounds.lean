import Mathlib
namespace Arche.Lessons.Optimisation.Bounds
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {G : E → E} {L m : ℝ}

structure COne (f : E → ℝ) (G : E → E) : Prop where
  grad : ∀ x, HasGradientAt f (G x) x
  cont : Continuous G

def Smooth (G : E → E) (L : ℝ) := 0 < L ∧ ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖
def Conv (f : E → ℝ) := ∀ x y t, 0 ≤ t → t ≤ (1 : ℝ) →
  f ((1-t) • x + t • y) ≤ (1-t)*f x + t*f y
def Strong (f : E → ℝ) (m : ℝ) := Conv (fun x => f x - m/2 * ‖x‖^2)

omit [FiniteDimensional ℝ E] in
lemma lineD (x d : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
  simpa using (((hasDerivAt_id' t).smul_const d).const_add x)

lemma along (h : COne f G) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪G (x+t • d), d⟫ t :=
  (h.grad _).hasFDerivAt.comp_hasDerivAt t (lineD x d t)

/-- ana.optimisation.bounds.proof (a), integration along a segment. -/
theorem upper (h : COne f G) (hs : Smooth G L) (x y : E) :
    f y ≤ f x + ⟪G x,y-x⟫ + L/2*‖y-x‖^2 := by
  let d := y-x
  let a := fun t : ℝ => ⟪G (x+t • d),d⟫
  have ha : Continuous a := (h.cont.comp (show Continuous (fun t : ℝ => x+t • d) by fun_prop)).inner continuous_const
  have hi := ha.intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => along h x d t) hi
  simp only [one_smul, zero_smul, add_zero, show x+d=y by unfold d; abel] at he
  let c := ⟪G x,d⟫
  have hb : IntervalIntegrable (fun t : ℝ => c + t*(L*‖d‖^2)) volume 0 1 :=
    (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_on zero_le_one hi hb (by
    intro t ht
    have u := (abs_le.mp (abs_real_inner_le_norm (G (x+t • d)-G x) d)).2.trans
      (mul_le_mul_of_nonneg_right (hs.2 _ _) (norm_nonneg d))
    rw [inner_sub_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at u
    dsimp [a,c]
    linarith)
  rw [he, intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t*(L*‖d‖^2)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id,
    smul_eq_mul] at bound
  change f y ≤ f x + c + L/2*‖d‖^2
  linarith

/-- ana.optimisation.bounds.proof (a), substitution of the gradient step. -/
theorem descent (h : COne f G) (hs : Smooth G L) (x : E) :
    f (x - (1/L) • G x) ≤ f x - 1/(2*L)*‖G x‖^2 := by
  have hl := hs.1
  have u := upper h hs x (x - (1/L) • G x)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at u
  apply u.trans
  field_simp
  linarith

def Lines (f : E → ℝ) (G : E → E) := ∀ x d,
  HasDerivAt (fun s : ℝ => f (x+s • d)) ⟪G x,d⟫ 0

lemma linesOf (h : COne f G) : Lines f G := by
  intro x d
  simpa using along h x d 0

omit [FiniteDimensional ℝ E] in
lemma tangent (h : Lines f G) : Conv f ↔ ∀ x y, f x + ⟪G x,y-x⟫ ≤ f y := by
  constructor
  · intro hc x y
    apply add_le_of_le_sub_left
    apply le_of_tendsto (h x (y-x)).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht hu
    change 0 < t at ht
    have u := hc x y t ht.le (le_of_lt hu)
    rw [show (1-t) • x + t • y = x + t • (y-x) by module] at u
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht]
    linarith
  · intro ht x y t ht0 ht1
    let z := (1-t) • x + t • y
    have e : (1-t) * ⟪G z,x-z⟫ + t * ⟪G z,y-z⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
        show (1-t) • (x-z) + t • (y-z) = 0 by unfold z; module, inner_zero_right]
    change f z ≤ _
    linarith [mul_le_mul_of_nonneg_left (ht z x) (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left (ht z y) ht0]

lemma support (h : COne f G) (hc : Conv f) (x y : E) : f x + ⟪G x,y-x⟫ ≤ f y :=
  (tangent (linesOf h)).mp hc x y

/-- ana.optimisation.bounds.proof (b), subtract the quadratic. -/
theorem lower (h : COne f G) (m : ℝ) : Strong f m ↔
    ∀ x y, f x + ⟪G x,y-x⟫ + m/2*‖y-x‖^2 ≤ f y := by
  have hd : Lines (fun x => f x - m/2*‖x‖^2) (fun x => G x - m • x) := by
    intro x d
    have e := (linesOf h x d).sub ((lineD x d 0).norm_sq.const_mul (m/2))
    simp only [zero_smul, add_zero, inner_sub_left, real_inner_smul_left] at *
    convert e using 1
    ring
  unfold Strong
  rw [tangent hd]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right x, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm y x]
  constructor <;> intro u <;> linarith

omit [FiniteDimensional ℝ E] in
lemma stationary (h : Lines f G) {a : E} (ha : ∀ y, f a ≤ f y) : G a = 0 := by
  have hu : IsLocalMin (fun t : ℝ => f (a+t • G a)) 0 := by
    filter_upwards with t
    simpa using ha (a+t • G a)
  exact inner_self_eq_zero.mp (hu.hasDerivAt_eq_zero (h a (G a)))

/-- ana.optimisation.bounds.proof (b), zero gradient. -/
theorem minimum (h : COne f G) (hc : Conv f) (a : E) (ha : G a = 0) :
    ∀ y, f a ≤ f y := by
  intro y
  simpa [ha] using support h hc a y

/-- ana.optimisation.bounds.proof (c), the completed square at any comparison point. -/
theorem gap (h : COne f G) (hc : Strong f m) (hm : 0 < m) (x a : E) :
    2*m*(f x-f a) ≤ ‖G x‖^2 := by
  have u := sq_nonneg ‖G x + m • (a-x)‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hm] at u
  linarith [mul_le_mul_of_nonneg_left ((lower h m).mp hc x a) hm.le]

/-- ana.optimisation.bounds.proof (c), bounded sublevel, stationarity and strict growth. -/
theorem uniqueMin (h : COne f G) (hc : Strong f m) (hm : 0 < m) :
    ∃! a, ∀ y, f a ≤ f y := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h.grad x).hasFDerivAt.continuousAt
  have b : Bornology.IsBounded {y | f y ≤ f 0} := by
    apply (Metric.isBounded_closedBall (x := (0 : E)) (r := 2*‖G 0‖/m)).subset
    intro y hy
    change f y ≤ f 0 at hy
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hm]
    have u := (lower h m).mp hc 0 y
    rw [sub_zero] at u
    by_cases hz : y = 0
    · simp [hz, norm_nonneg]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    linarith [(abs_le.mp (abs_real_inner_le_norm (G 0) y)).1]
  obtain ⟨a,ha⟩ := cf.exists_forall_le_of_isBounded 0 b
  refine ⟨a,ha,fun y hy => ?_⟩
  have u := (lower h m).mp hc a y
  rw [stationary (linesOf h) ha, inner_zero_left] at u
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  linarith [hy a, show 0 < m/2*‖y-a‖^2 by positivity]

/-- ana.optimisation.bounds.proof, all conclusions. -/
theorem bounds (h : COne f G) :
    (∀ L, Smooth G L →
      (∀ x y, f y ≤ f x + ⟪G x,y-x⟫ + L/2*‖y-x‖^2) ∧
      ∀ x, f (x - (1/L) • G x) ≤ f x - 1/(2*L)*‖G x‖^2) ∧
    (∀ m ≥ (0 : ℝ), Strong f m ↔ ∀ x y, f x + ⟪G x,y-x⟫ + m/2*‖y-x‖^2 ≤ f y) ∧
    (Conv f → ∀ a, G a = 0 → ∀ y, f a ≤ f y) ∧
    (∀ m > (0 : ℝ), Strong f m →
      (∃! a, ∀ y, f a ≤ f y) ∧ ∀ a, (∀ y, f a ≤ f y) →
        ∀ x, 2*m*(f x-f a) ≤ ‖G x‖^2) :=
  ⟨fun _ hs => ⟨upper h hs,descent h hs⟩,fun m _ => lower h m,minimum h,
   fun _ hm hc => ⟨uniqueMin h hc hm,fun a _ x => gap h hc hm x a⟩⟩

end
end Arche.Lessons.Optimisation.Bounds
