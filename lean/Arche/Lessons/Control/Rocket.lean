import Arche.Lessons.Control.BangBang
/-! # The rocket (`ana.control.rocket.proof`) -/
open Matrix NormedSpace MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Rocket
open Shared Reachable BangBang

/-- The system `x' = v`, `v' = u`. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- The control `ε` before the time `s`, and then `-ε`. -/
def step (ε s : ℝ) (t : ℝ) : V 1 := fun _ => if t < s then ε else -ε

/-- The time `√(x₀ + v₀²/2)`. -/
def second (x v : ℝ) : ℝ := √(x + 1/2 * v^2)

/-! ### The system -/

lemma expA (t : ℝ) : exp (t • -A) = !![1, -t; 0, 1] := by
  have h := exp_series_hasSum_exp' (𝕂 := ℝ) (t • -A)
  have sq : (t • -A) ^ 2 = 0 := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have f := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range 2)
    (f := fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • -A) ^ k) fun k hk => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hk))
      rw [pow_add, sq, zero_mul, smul_zero]
  refine (h.unique f).trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, Finset.sum_range_succ]

lemma integrand (t : ℝ) (w : V 1) : exp (t • -A) *ᵥ (B *ᵥ w) = ![-t * w 0, w 0] := by
  rw [expA]
  ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two]

/-- The pair is controllable, as `b` and `Ab` span the plane. -/
lemma controllable (i : Fin 1) : ∃ S : ℝ, 0 < S ∧ ControllableIn A (column B i) S := by
  refine ((Kalman.kalman A (column B i)).2.out 1 3).mpr
    ((Kalman.controllable_iff_rows A (column B i)).mpr fun y hy => ?_)
  have h0 := congrFun (hy 0 (by norm_num)) 0
  have h1 := congrFun (hy 1 (by norm_num)) 0
  fin_cases i
  simp [column, A, B, vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
  ext j; fin_cases j
  · exact h1
  · exact h0

lemma eigenvalue (z : ℂ) (h : (A.map Complex.ofReal).charpoly.IsRoot z) : z.im = 0 := by
  rw [Polynomial.IsRoot, charpoly_fin_two] at h
  simp [A, trace_fin_two, det_fin_two] at h
  simp [h]

/-! ### The controls with one change -/

lemma stepAdmissible {ε : ℝ} (hε : |ε| ≤ 1) (s T : ℝ) : Admissible T (step ε s) := by
  refine ⟨(Measurable.of_eval fun _ => Measurable.ite measurableSet_Iio measurable_const
    measurable_const).aestronglyMeasurable, fun t _ _ => ?_⟩
  simp only [step]; split_ifs
  · exact hε
  · rwa [abs_neg]

lemma stepIntegral {g : ℝ → ℝ} (hg : Continuous g) (ε : ℝ) {s T : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) :
    ∫ t in (0:ℝ)..T, g t * step ε s t 0 = ε * (∫ t in (0:ℝ)..s, g t) - ε * ∫ t in s..T, g t := by
  have e1 : ∀ᵐ t, t ∈ uIoc 0 s → ε * g t = g t * step ε s t 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) s)]
      with t ht hm
    rw [uIoc_of_le h0] at hm
    simp only [step, lt_of_le_of_ne hm.2 ht, ite_true]; ring
  have e2 : ∀ᵐ t, t ∈ uIoc s T → -ε * g t = g t * step ε s t 0 :=
    Eventually.of_forall fun t hm => by
      rw [uIoc_of_le h1] at hm
      simp only [step, hm.1.not_gt, ite_false]; ring
  have i1 : IntervalIntegrable (fun t => g t * step ε s t 0) volume 0 s :=
    ((hg.const_mul ε).intervalIntegrable 0 s).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr e1)
  have i2 : IntervalIntegrable (fun t => g t * step ε s t 0) volume s T :=
    ((hg.const_mul (-ε)).intervalIntegrable s T).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr e2)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_ae e1, ← intervalIntegral.integral_congr_ae e2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The two equations for the final place and the final velocity. -/
lemma stepReach {ε s T : ℝ} (hε : |ε| ≤ 1) (h0 : 0 ≤ s) (h1 : s ≤ T) :
    reach A B T (step ε s) = ![ε * (T^2/2 - s^2), ε * (2*s - T)] := by
  have i := (stepAdmissible hε s T).int A B (h0.trans h1)
  ext j
  rw [reach, integral_apply i]
  fin_cases j
  · refine (intervalIntegral.integral_congr (g := fun t => -t * step ε s t 0) fun t _ => by
      beta_reduce; rw [integrand]; rfl).trans ?_
    rw [stepIntegral continuous_neg ε h0 h1]
    have neg (a b : ℝ) : ∫ t in a..b, -t = -((b^2 - a^2)/2) := by
      rw [intervalIntegral.integral_neg, integral_id]
    rw [neg, neg]
    simp; ring
  · refine (intervalIntegral.integral_congr (g := fun t => 1 * step ε s t 0) fun t _ => by
      beta_reduce; rw [integrand, one_mul]; rfl).trans ?_
    rw [stepIntegral continuous_const ε h0 h1]
    simp; ring

lemma steers_iff {T x v : ℝ} (hT : 0 ≤ T) {u : ℝ → V 1} (hu : Admissible T u) :
    Steers A B T u ![x, v] 0 ↔ reach A B T u = ![-x, -v] := by
  rw [((reachable A B).1 T hT _).1 u hu]
  simp

/-- The equations determine the two times, and they need `x₀ ≥ -v₀|v₀|/2`. -/
lemma solve {x v s T : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) (ex : T^2/2 - s^2 = x) (ev : 2*s - T = v) :
    -(1/2) * v * |v| ≤ x ∧ s = v + second x v ∧ T = v + 2 * second x v := by
  have r : second x v = T - s := by
    rw [second, show x + 1/2 * v^2 = (T-s)^2 by rw [← ex, ← ev]; ring,
      Real.sqrt_sq (sub_nonneg.mpr h1)]
  refine ⟨?_, by rw [r, ← ev]; ring, by rw [r, ← ev]; ring⟩
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, ← ex, ← ev]; nlinarith [sq_nonneg (T-s)]
  · rw [abs_of_nonpos h, ← ex, ← ev]
    nlinarith [mul_nonneg h0 (show 0 ≤ 2*T - 3*s by linarith)]

/-- If `x₀ ≥ -v₀|v₀|/2`, the two times are possible. -/
lemma works {x v : ℝ} (h : -(1/2) * v * |v| ≤ x) : 0 ≤ second x v ∧ 0 ≤ v + second x v ∧
    (v + 2 * second x v)^2/2 - (v + second x v)^2 = x := by
  have r0 : 0 ≤ second x v := Real.sqrt_nonneg _
  have pos : 0 ≤ x + 1/2 * v^2 := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at h; nlinarith
    · rw [abs_of_nonpos hv] at h; nlinarith [sq_nonneg v]
  have r2 : second x v ^ 2 = x + 1/2 * v^2 := Real.sq_sqrt pos
  refine ⟨r0, ?_, by linear_combination r2⟩
  rcases le_total 0 v with hv | hv
  · linarith
  · rw [abs_of_nonpos hv] at h
    have := abs_le_of_sq_le_sq' (show v^2 ≤ second x v ^ 2 by rw [r2]; nlinarith) r0
    linarith [this.1]

/-! ### Step 1 -/

/-- Step 1. The optimal control has the values `1` and `-1` and at most one change. -/
lemma oneChange {x₀ : V 2} (h0 : x₀ ≠ 0) {T : ℝ} (h : IsLeast (Times A B x₀) T) {u : ℝ → V 1}
    (hu : Admissible T u) (st : Steers A B T u x₀ 0) :
    ∃ ε s : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ s ∧ s ≤ T ∧ ∀ᵐ t ∂mu T, u t = step ε s t := by
  obtain ⟨S, hS, card, pc⟩ := (((bangBang (A := A) (B := B) h0).2 T h u hu st).2
    controllable).2.2 eigenvalue 0
  have T0 : 0 ≤ T := h.1.1
  have nn (c : ℝ) : ∀ᵐ t ∂mu T, t ≠ c :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) c))
  -- a constant control changes at the end
  have const {ε : ℝ} (h : ∀ᵐ t ∂mu T, u t 0 = ε) : ∀ᵐ t ∂mu T, u t = step ε T t := by
    filter_upwards [h, nn T, ae_restrict_mem measurableSet_Icc] with t h1 h2 h3
    ext i; rw [Subsingleton.elim i 0, h1, step, ite_eq_left (lt_of_le_of_ne h3.2 h2)]
  have open' {a b ε : ℝ} (h : ∀ᵐ t ∂volume.restrict (Ioo a b), u t 0 = ε) :
      ∀ᵐ t ∂mu T, t ∈ Ioo a b → u t 0 = ε :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp h)
  rcases T0.eq_or_lt with rfl | T0
  · refine ⟨1, 0, Or.inl rfl, le_rfl, le_rfl, ?_⟩
    simp [mu]
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · obtain ⟨ε, hε, ae⟩ := pc 0 T le_rfl T0 le_rfl (by simp)
    refine ⟨ε, T, hε, T0.le, le_rfl, const ?_⟩
    filter_upwards [open' ae, nn 0, nn T, ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 h4
    exact h1 ⟨lt_of_le_of_ne h4.1 (Ne.symm h2), lt_of_le_of_ne h4.2 h3⟩
  · have only : ∀ r ∈ S, r = s := fun r hr => Finset.card_le_one.mp (by simpa using card) r hr s hs
    have sI := hS hs
    obtain ⟨ε, hε, ae⟩ := pc 0 s le_rfl sI.1 sI.2.le fun r hr => by rw [only r hr]; simp
    obtain ⟨δ, hδ, ae'⟩ := pc s T sI.1.le sI.2 le_rfl fun r hr => by rw [only r hr]; simp
    by_cases e : δ = ε
    · subst e
      refine ⟨δ, T, hδ, T0.le, le_rfl, const ?_⟩
      filter_upwards [open' ae, open' ae', nn 0, nn T, nn s, ae_restrict_mem measurableSet_Icc]
        with t h1 h1' h2 h3 h4 h5
      rcases lt_or_gt_of_ne h4 with h | h
      · exact h1 ⟨lt_of_le_of_ne h5.1 (Ne.symm h2), h⟩
      · exact h1' ⟨h, lt_of_le_of_ne h5.2 h3⟩
    · have e' : δ = -ε := by
        rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp_all
      refine ⟨ε, s, hε, sI.1.le, sI.2.le, ?_⟩
      filter_upwards [open' ae, open' ae', nn 0, nn T, nn s, ae_restrict_mem measurableSet_Icc]
        with t h1 h1' h2 h3 h4 h5
      ext i; rw [Subsingleton.elim i 0, step]
      rcases lt_or_gt_of_ne h4 with h | h
      · rw [ite_eq_left h]; exact h1 ⟨lt_of_le_of_ne h5.1 (Ne.symm h2), h⟩
      · rw [ite_eq_right h.not_gt, ← e']; exact h1' ⟨h, lt_of_le_of_ne h5.2 h3⟩

/-! ### Step 2 -/

lemma stepSteers {x v ε s T : ℝ} (hε : |ε| ≤ 1) (h0 : 0 ≤ s) (h1 : s ≤ T) :
    Steers A B T (step ε s) ![x, v] 0 ↔ ε * (T^2/2 - s^2) = -x ∧ ε * (2*s - T) = -v := by
  rw [steers_iff (h0.trans h1) (stepAdmissible hε s T), stepReach hε h0 h1]
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨a, b⟩; rw [a, b]

/-- The control for `x₀ ≥ -v₀|v₀|/2`. -/
lemma first {x v : ℝ} (h : -(1/2) * v * |v| ≤ x) :
    Steers A B (v + 2 * second x v) (step (-1) (v + second x v)) ![x, v] 0 := by
  obtain ⟨h0, h1, h2⟩ := works h
  rw [stepSteers (by simp) h1 (by linarith)]
  exact ⟨by rw [h2]; ring, by ring⟩

/-- The control for `x₀ ≤ -v₀|v₀|/2`: exchange the signs. -/
lemma other {x v : ℝ} (h : x ≤ -(1/2) * v * |v|) :
    Steers A B (-v + 2 * second (-x) (-v)) (step 1 (-v + second (-x) (-v))) ![x, v] 0 := by
  obtain ⟨h0, h1, h2⟩ := works (x := -x) (v := -v) (by rw [abs_neg]; linarith)
  rw [stepSteers (by simp) h1 (by linarith)]
  exact ⟨by rw [h2]; ring, by ring⟩

/-- On the curve `x₀ = -v₀|v₀|/2` the two descriptions give the same control. -/
lemma same {x v : ℝ} (h : x = -(1/2) * v * |v|) :
    v + 2 * second x v = -v + 2 * second (-x) (-v) ∧
    ∀ᵐ t ∂mu (v + 2 * second x v), step 1 (-v + second (-x) (-v)) t = step (-1) (v + second x v) t := by
  have nn (T c : ℝ) : ∀ᵐ t ∂mu T, t ≠ c :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) c))
  rcases le_total 0 v with hv | hv
  · have e1 : second x v = 0 := by
      rw [second, h, abs_of_nonneg hv, show -(1/2) * v * v + 1/2 * v^2 = 0 by ring, Real.sqrt_zero]
    have e2 : second (-x) (-v) = v := by
      rw [second, h, abs_of_nonneg hv, show -(-(1/2) * v * v) + 1/2 * (-v)^2 = v^2 by ring,
        Real.sqrt_sq hv]
    rw [e1, e2]
    refine ⟨by ring, ?_⟩
    filter_upwards [nn _ v, ae_restrict_mem measurableSet_Icc] with t h1 h2
    ext i
    have a : ¬ t < -v + v := by linarith [h2.1]
    have b : t < v + 0 := lt_of_le_of_ne (by linarith [h2.2]) (by simpa using h1)
    simp only [step, a, b, ite_true, ite_false]
  · have e1 : second x v = -v := by
      rw [second, h, abs_of_nonpos hv, show -(1/2) * v * -v + 1/2 * v^2 = (-v)^2 by ring,
        Real.sqrt_sq (by linarith)]
    have e2 : second (-x) (-v) = 0 := by
      rw [second, h, abs_of_nonpos hv, show -(-(1/2) * v * -v) + 1/2 * (-v)^2 = 0 by ring,
        Real.sqrt_zero]
    rw [e1, e2]
    refine ⟨by ring, ?_⟩
    filter_upwards [nn _ (-v), ae_restrict_mem measurableSet_Icc] with t h1 h2
    ext i
    have a : t < -v + 0 := lt_of_le_of_ne (by linarith [h2.2]) (by simpa using h1)
    have b : ¬ t < v + -v := by linarith [h2.1]
    simp only [step, a, b, ite_true, ite_false]; ring

/-- An optimal control is one of the two. -/
lemma oneOfTwo {x v : ℝ} (h0 : ![x, v] ≠ 0) {T : ℝ} (h : IsLeast (Times A B ![x, v]) T)
    {u : ℝ → V 1} (hu : Admissible T u) (st : Steers A B T u ![x, v] 0) :
    (-(1/2) * v * |v| ≤ x ∧ T = v + 2 * second x v ∧
      ∀ᵐ t ∂mu T, u t = step (-1) (v + second x v) t) ∨
    (x ≤ -(1/2) * v * |v| ∧ T = -v + 2 * second (-x) (-v) ∧
      ∀ᵐ t ∂mu T, u t = step 1 (-v + second (-x) (-v)) t) := by
  obtain ⟨ε, s, hε, s0, sT, ae⟩ := oneChange h0 h hu st
  have T0 := s0.trans sT
  have eps : |ε| ≤ 1 := by rcases hε with rfl | rfl <;> simp
  have re : reach A B T u = reach A B T (step ε s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp ae] with t ht hm
    rw [uIoc_of_le T0] at hm
    rw [ht (Ioc_subset_Icc_self hm)]
  have st' : Steers A B T (step ε s) ![x, v] 0 := by
    rw [steers_iff T0 (stepAdmissible eps s T), ← re]; exact (steers_iff T0 hu).mp st
  obtain ⟨a, b⟩ := (stepSteers eps s0 sT).mp st'
  rcases hε with rfl | rfl
  · obtain ⟨c, hs, hT⟩ := solve (x := -x) (v := -v) s0 sT (by linarith) (by linarith)
    rw [abs_neg] at c
    exact Or.inr ⟨by linarith, hT, by rwa [← hs]⟩
  · obtain ⟨c, hs, hT⟩ := solve (x := x) (v := v) s0 sT (by linarith) (by linarith)
    exact Or.inl ⟨c, hT, by rwa [← hs]⟩

/-- `u` steers `x₀` to `0` in the least time `T`, and it is the only admissible control that does,
up to sets of measure `0`. -/
def Optimal (x₀ : V 2) (T : ℝ) (u : ℝ → V 1) : Prop :=
  IsLeast (Times A B x₀) T ∧ Admissible T u ∧ Steers A B T u x₀ 0 ∧
    ∀ w, Admissible T w → Steers A B T w x₀ 0 → ∀ᵐ t ∂volume.restrict (Icc 0 T), w t = u t

/-- ana.control.rocket.proof. In both cases of the sign the control of (b) is optimal and unique;
so an optimal control exists, has the values `1` and `-1`, and changes at most once. -/
theorem rocket (x v : ℝ) (h0 : (x, v) ≠ (0, 0)) :
    (∃ (T : ℝ) (u : ℝ → V 1), 0 < T ∧ Optimal ![x, v] T u ∧
      ∃ ε s : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, u t = fun _ => if t < s then ε else -ε) ∧
    (-(1/2) * v * |v| ≤ x → 0 ≤ v + √(x + 1/2 * v^2) ∧
      Optimal ![x, v] (v + 2 * √(x + 1/2 * v^2))
        fun t _ => if t < v + √(x + 1/2 * v^2) then -1 else 1) ∧
    (x ≤ -(1/2) * v * |v| → 0 ≤ -v + √(-x + 1/2 * (-v)^2) ∧
      Optimal ![x, v] (-v + 2 * √(-x + 1/2 * (-v)^2))
        fun t _ => if t < -v + √(-x + 1/2 * (-v)^2) then 1 else -1) := by
  have h0' : ![x, v] ≠ 0 := fun e => h0 (Prod.ext (congrFun e 0) (congrFun e 1))
  have ne : (Times A B ![x, v]).Nonempty := by
    rcases le_total (-(1/2) * v * |v|) x with h | h
    · obtain ⟨a, b, -⟩ := works h
      exact ⟨_, by linarith, _, stepAdmissible (by simp) _ _, first h⟩
    · obtain ⟨a, b, -⟩ := works (x := -x) (v := -v) (by rw [abs_neg]; linarith)
      exact ⟨_, by linarith, _, stepAdmissible (by simp) _ _, other h⟩
  obtain ⟨T, T0, least⟩ := (bangBang (A := A) (B := B) h0').1 ne
  obtain ⟨u, hu, st⟩ := least.1.2
  have c1 (h : -(1/2) * v * |v| ≤ x) :
      Optimal ![x, v] (v + 2 * second x v) (step (-1) (v + second x v)) := by
    have key : T = v + 2 * second x v ∧ ∀ w, Admissible T w → Steers A B T w ![x, v] 0 →
        ∀ᵐ t ∂mu T, w t = step (-1) (v + second x v) t := by
      have one {w} (hw : Admissible T w) (sw : Steers A B T w ![x, v] 0) :
          T = v + 2 * second x v ∧ ∀ᵐ t ∂mu T, w t = step (-1) (v + second x v) t := by
        rcases oneOfTwo h0' least hw sw with ⟨-, a, b⟩ | ⟨le, a, b⟩
        · exact ⟨a, b⟩
        · obtain ⟨e, ae⟩ := same (le_antisymm le h)
          rw [← e] at a
          rw [← a] at ae
          exact ⟨a, by filter_upwards [b, ae] with t p q using p.trans q⟩
      exact ⟨(one hu st).1, fun w hw sw => (one hw sw).2⟩
    rw [← key.1]
    exact ⟨least, stepAdmissible (by simp) _ _, by rw [key.1]; exact first h, key.2⟩
  have c2 (h : x ≤ -(1/2) * v * |v|) :
      Optimal ![x, v] (-v + 2 * second (-x) (-v)) (step 1 (-v + second (-x) (-v))) := by
    have key : T = -v + 2 * second (-x) (-v) ∧ ∀ w, Admissible T w → Steers A B T w ![x, v] 0 →
        ∀ᵐ t ∂mu T, w t = step 1 (-v + second (-x) (-v)) t := by
      have one {w} (hw : Admissible T w) (sw : Steers A B T w ![x, v] 0) :
          T = -v + 2 * second (-x) (-v) ∧ ∀ᵐ t ∂mu T, w t = step 1 (-v + second (-x) (-v)) t := by
        rcases oneOfTwo h0' least hw sw with ⟨le, a, b⟩ | ⟨-, a, b⟩
        · obtain ⟨e, ae⟩ := same (le_antisymm h le)
          rw [← a] at ae
          exact ⟨a.trans e, by filter_upwards [b, ae] with t p q using p.trans q.symm⟩
        · exact ⟨a, b⟩
      exact ⟨(one hu st).1, fun w hw sw => (one hw sw).2⟩
    rw [← key.1]
    exact ⟨least, stepAdmissible (by simp) _ _, by rw [key.1]; exact other h, key.2⟩
  have e1 : (step (-1) (v + second x v)) =
      fun t _ => if t < v + √(x + 1/2 * v^2) then (-1:ℝ) else 1 := by
    funext t _; simp only [step, neg_neg]; rfl
  refine ⟨?_, fun h => ⟨(works h).2.1, e1 ▸ c1 h⟩, fun h =>
    ⟨(works (x := -x) (v := -v) (by rw [abs_neg]; linarith)).2.1, c2 h⟩⟩
  rcases le_total (-(1/2) * v * |v|) x with h | h
  · have o := c1 h
    exact ⟨_, _, by rwa [← o.1.unique least] at T0, o, -1, _, Or.inr rfl, fun t => rfl⟩
  · have o := c2 h
    exact ⟨_, _, by rwa [← o.1.unique least] at T0, o, 1, _, Or.inl rfl, fun t => rfl⟩

end Arche.Lessons.Control.Rocket
