import Arche.Lessons.Pde.HeatSmooth

/-! The theorem of ana.pde.heat-kernel, from step 1 (HeatKernel.lean) and step 2
(HeatSmooth.lean), with step 3, the convergence for `t → 0`. -/

open MeasureTheory Real Topology Filter ContDiff
namespace Arche.Lessons.Pde.HeatSolution
open Arche.Lessons.Pde.HeatKernel Arche.Lessons.Pde.HeatSmooth
noncomputable section
variable {n : ℕ}

/-- The bell curve `K_t(x) = (4πt)^(-n/2) exp(-|x|²/(4t))`. -/
def bell (t : ℝ) (x : X n) : ℝ := (4*π*t)^(-(n:ℝ)/2) * exp (-(∑ i, x i^2)/(4*t))

/-- The integral `u(x,t) = ∫ K_t(x-y) f(y) dy`. -/
def heat (f : X n → ℝ) (x : X n) (t : ℝ) : ℝ := ∫ y, bell t (x - y) * f y

lemma bell_eq {t : ℝ} (ht : 0 < t) (x : X n) : bell t x = K t x := by
  unfold bell K factor
  have h : 0 < 4*π*t := by positivity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← exp_sum, sqrt_eq_rpow, ← rpow_neg h.le, ← rpow_mul_natCast h.le]
  congr 2
  · ring
  · rw [← Finset.mul_sum]; ring

lemma heat_eq (f : X n → ℝ) (x : X n) {t : ℝ} (ht : 0 < t) : heat f x t = U f 1 (x, t) := by
  unfold heat U
  simp only [bell_eq ht, Pi.one_apply, one_mul, G]

/-- The derivatives along the coordinate lines. -/
lemma lines {g : P n → ℝ} {a : Fin n → ℝ} {b : ℝ} {x : X n} {t : ℝ}
    (H : HasFDerivAt g (form a b) (x, t)) :
    (∀ i, HasDerivAt (fun s => g (Function.update x i s, t)) (a i) (x i)) ∧
      HasDerivAt (fun s => g (x, s)) b t := by
  constructor
  · intro i
    have line : HasDerivAt (fun s : ℝ => ((Function.update x i s, t) : P n))
        (Pi.single i 1, 0) (x i) := (hasDerivAt_update x i (x i)).prodMk (hasDerivAt_const _ _)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((Function.update x i s, t) : P n))
      (x i) (l := g) (l' := form a b) (by simpa only [Function.update_eq_self] using H) line
    exact h.congr_deriv (by rw [form_apply]; simp [Pi.single_apply])
  · have line : HasDerivAt (fun s : ℝ => ((x, s) : P n)) (0, 1) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((x, s) : P n)) t (l := g) H line
    exact h.congr_deriv (by rw [form_apply]; simp)

lemma lineTwo {g : P n → ℝ} {a : Fin n → P n → ℝ} {b : P n → ℝ} {c : Fin n → ℝ} {d : ℝ}
    {x : X n} {t : ℝ} (i : Fin n)
    (H : ∀ x', HasFDerivAt g (form (fun i => a i (x', t)) (b (x', t))) (x', t))
    (H' : HasFDerivAt (a i) (form c d) (x, t)) :
    deriv (deriv fun s => g (Function.update x i s, t)) (x i) = c i := by
  have e : (deriv fun s => g (Function.update x i s, t)) =
      fun s => a i (Function.update x i s, t) := by
    funext s
    have h := (lines (H (Function.update x i s))).1 i
    simp only [Function.update_idem, Function.update_self] at h
    exact h.deriv
  rw [e]
  exact ((lines H').1 i).deriv

/-- ana.pde.heat-kernel.proof, step 2: the equation, from that of the bell curve. -/
theorem equation {f : X n → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (x : X n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => U f 1 (x, s))
      (∑ i, deriv (deriv fun s => U f 1 (Function.update x i s, t)) (x i)) t := by
  obtain ⟨q, r, hq, hr, H⟩ := step (one_mem (poly n))
  choose q' r' hq' hr' H' using fun i => step (hq i)
  have D := U_deriv hf hM (one_mem _) hq hr H
  have e (i) : deriv (deriv fun s => U f 1 (Function.update x i s, t)) (x i) =
      U f (q' i i) (x, t) :=
    lineTwo (a := fun i => U f (q i)) (b := U f r) i (fun x' => D (x', t) ht)
      (U_deriv hf hM (hq i) (hq' i) (hr' i) (H' i) (x, t) ht)
  have k (w : X n) : r (w, t) * G (w, t) = ∑ i, q' i i (w, t) * G (w, t) := by
    have h1 := (lines (H (w, t) ht)).2
    simp only [Pi.one_apply, one_mul] at h1
    rw [h1.unique (kernelEquation ht w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := lineTwo (a := fun i z => q i z * G z) (b := fun z => r z * G z) i
      (fun x' => H (x', t) ht) (H' i (w, t) ht)
    simpa only [Pi.one_apply, one_mul, G] using h2
  have s : U f r (x, t) = ∑ i, U f (q' i i) (x, t) := by
    unfold U
    rw [← integral_finsetSum _ fun i _ => U_int hf hM (hq' i i) ht x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [k, Finset.sum_mul]
  simp_rw [e]
  rw [← s]
  exact (lines (D (x, t) ht)).2

lemma K_cont {t : ℝ} : Continuous (K t : X n → ℝ) := by
  unfold K factor; fun_prop

lemma K_int {t : ℝ} (ht : 0 < t) : Integrable (K t : X n → ℝ) := by
  by_contra h
  have := mass n ht
  rw [show (∫ x : X n, ∏ i, factor t (x i)) = ∫ x, K t x from rfl, integral_undef h] at this
  exact zero_ne_one this

lemma mass_shift {t : ℝ} (ht : 0 < t) (x : X n) : ∫ y, K t (x - y) = 1 :=
  (integral_sub_left_eq_self (K t) volume x).trans (mass n ht)

/-- The bound `|u| ≤ M` from the positivity and the mass of the bell curve. -/
lemma bound {f : X n → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : X n) {t : ℝ} (ht : 0 < t) :
    |heat f x t| ≤ M := by
  unfold heat
  simp only [bell_eq ht]
  have h : ∀ y, ‖K t (x - y) * f y‖ ≤ K t (x - y) * M := fun y => by
    rw [norm_mul, Real.norm_of_nonneg (K_pos ht _).le]
    exact mul_le_mul_of_nonneg_left (hM y) (K_pos ht _).le
  have := norm_integral_le_of_norm_le (((K_int ht).comp_sub_left x).mul_const M)
    (Eventually.of_forall h)
  rwa [integral_mul_const, mass_shift ht, one_mul] at this

lemma positive {f : X n → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (h0 : ∀ y, 0 ≤ f y) (hne : f ≠ 0) (x : X n) {t : ℝ} (ht : 0 < t) : 0 < heat f x t := by
  obtain ⟨y0, hy0⟩ := Function.ne_iff.mp hne
  have i := U_int hf hM (one_mem (poly n)) ht x
  rw [heat_eq f x ht]
  have c := (poly_cont (one_mem (poly n)) ht x).mul hf
  have nn : ∀ y, 0 ≤ (1 : P n → ℝ) (x - y, t) * G (x - y, t) * f y := fun y => by
    rw [Pi.one_apply, one_mul]
    exact mul_nonneg (K_pos ht _).le (h0 y)
  refine integral_pos_of_integrable_nonneg_ne_zero c i nn (x := y0) ?_
  rw [Pi.one_apply, one_mul]
  exact mul_ne_zero (K_pos ht _).ne' hy0

/-- The change of variables `y = x - √t z`. -/
lemma rescaled (f : X n → ℝ) (x : X n) {t : ℝ} (ht : 0 < t) :
    heat f x t = ∫ z, K 1 z * f (x - √t • z) := by
  have hs : 0 < √t := sqrt_pos.mpr ht
  unfold heat
  simp only [bell_eq ht]
  have h1 := integral_sub_left_eq_self (fun y => K t y * f (x - y)) (volume : Measure (X n)) x
  simp only [sub_sub_cancel] at h1
  have h2 := Measure.integral_comp_smul (volume : Measure (X n))
    (fun y => K t y * f (x - y)) (√t)
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ (by positivity), ← integral_const_mul] at h2
  rw [h1, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have k : √t^n * K t (√t • z) = K 1 z := by
    unfold K
    rw [show √t^n = ∏ _i : Fin n, √t by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold factor
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt ht.le, sqrt_mul (by positivity) t, mul_one,
      mul_inv, ← mul_assoc, mul_comm (√t), mul_assoc _ _ (√t), inv_mul_cancel₀ hs.ne', mul_one]
    congr 2
    field_simp
  simp only [← k, mul_assoc]

/-- The mass of the bell curve outside a large ball is small. -/
lemma tail {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∫ z in {z : X n | L < ‖z‖}, K 1 z ≤ ε := by
  let s (k : ℕ) := {z : X n | (k:ℝ) < ‖z‖}
  have ms (k) : MeasurableSet (s k) := (isOpen_lt continuous_const continuous_norm).measurableSet
  have an : Antitone s := fun a b h z hz =>
    lt_of_le_of_lt (Nat.cast_le (α := ℝ).mpr h) (show (b:ℝ) < ‖z‖ from hz)
  have T := tendsto_setIntegral_of_antitone ms an ⟨0, (K_int (n := n) one_pos).integrableOn⟩
  have em : ⋂ k, s k = ∅ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    exact ⟨k, not_lt.mpr hk⟩
  rw [em, setIntegral_empty] at T
  obtain ⟨k, hk⟩ := (T.eventually (ge_mem_nhds hε)).exists
  exact ⟨k, k.cast_nonneg, hk⟩

/-- ana.pde.heat-kernel.proof, step 3: uniform convergence on bounded sets. -/
theorem convergence {f : X n → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {B : Set (X n)} (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn (fun t x => heat f x t) f (𝓝[>] 0) B := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨ε, hε, small⟩ : ∃ ε, 0 < ε ∧ ε + 2*M*ε < η :=
    ⟨η/(2*(1+2*M)), by positivity, by
      rw [show η/(2*(1+2*M)) + 2*M*(η/(2*(1+2*M))) = η/2 by field_simp]; linarith⟩
  obtain ⟨L, hL, tL⟩ := tail (n := n) hε
  have uc := (isCompact_closedBall (0 : X n) (R+L)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuousOn_iff.mp uc ε hε
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, √t * L < δ ∧ √t < 1 := by
    have c : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [sqrt_zero] at this
    have c' := c.mul_const L
    rw [zero_mul] at c'
    exact (c'.eventually (gt_mem_nhds hδ)).and (c.eventually (gt_mem_nhds one_pos))
  filter_upwards [ev, self_mem_nhdsWithin] with t htt ht x hx
  have ht : 0 < t := ht
  have ki := K_int (n := n) one_pos
  let S := {z : X n | L < ‖z‖}
  have mS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have fi : Integrable fun z => K 1 z * f (x - √t • z) :=
    ki.mul_bdd (c := M) (by fun_prop) (Eventually.of_forall fun z => hM _)
  have diff : heat f x t - f x = ∫ z, K 1 z * (f (x - √t • z) - f x) := by
    simp_rw [mul_sub]
    rw [integral_sub fi (ki.mul_const _), integral_mul_const,
      show (∫ z : X n, K 1 z) = 1 from mass n one_pos, one_mul, rescaled f x ht]
  have pt (z : X n) : ‖K 1 z * (f (x - √t • z) - f x)‖ ≤
      ε * K 1 z + 2*M * S.indicator (K 1) z := by
    have kp := K_pos one_pos z
    rw [norm_mul, Real.norm_of_nonneg kp.le]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have : ‖f (x - √t • z) - f x‖ ≤ 2*M := (norm_sub_le _ _).trans (by
        have := hM (x - √t • z); have := hM x
        simp only [Real.norm_eq_abs]; linarith)
      nlinarith [mul_pos hε kp]
    · rw [Set.indicator_of_notMem hz, mul_zero, add_zero, mul_comm]
      have hz : ‖z‖ ≤ L := not_lt.mp hz
      have nz : ‖√t • z‖ ≤ √t * L := by
        rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg t)]
        exact mul_le_mul_of_nonneg_left hz (sqrt_nonneg t)
      have h := near (x - √t • z) (mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans
          (add_le_add (hR x hx) (nz.trans (mul_le_of_le_one_left hL htt.2.le)))))
        x (mem_closedBall_zero_iff.mpr ((hR x hx).trans (by linarith)))
        (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact nz.trans_lt htt.1)
      exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact h.le) kp.le
  rw [dist_comm, dist_eq_norm, diff]
  refine (norm_integral_le_of_norm_le ((ki.const_mul ε).add ((ki.indicator mS).const_mul _))
    (Eventually.of_forall pt)).trans_lt ?_
  rw [integral_add' (ki.const_mul ε) ((ki.indicator mS).const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator mS, show (∫ z : X n, K 1 z) = 1 from mass n one_pos,
    mul_one]
  have : 2*M * ∫ z in S, K 1 z ≤ 2*M*ε := mul_le_mul_of_nonneg_left tL (by positivity)
  linarith

/-- ana.pde.heat-kernel.proof. For `f` continuous and bounded, `u(x,t) = ∫ K_t(x-y) f(y) dy`
is smooth of all orders in `(x,t)` for `t > 0`, solves the heat equation, is bounded by
`sup |f|`, tends to `f` uniformly on bounded sets, and is positive if `f ≥ 0`, `f ≠ 0`. -/
theorem heatKernel (f : X n → ℝ) (hf : Continuous f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    ContDiffOn ℝ ∞ (fun z : X n × ℝ => heat f z.1 z.2) {z | 0 < z.2} ∧
    (∀ x t, 0 < t → HasDerivAt (fun s => heat f x s)
      (∑ i, deriv (deriv fun s => heat f (Function.update x i s) t) (x i)) t) ∧
    (∀ x t, 0 < t → |heat f x t| ≤ ⨆ y, |f y|) ∧
    (∀ B : Set (X n), Bornology.IsBounded B →
      TendstoUniformlyOn (fun t x => heat f x t) f (𝓝[>] 0) B) ∧
    ((∀ y, 0 ≤ f y) → f ≠ 0 → ∀ x t, 0 < t → 0 < heat f x t) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨contDiffOn_infty.mpr fun m => ?_, fun x t ht => ?_, fun x t ht => ?_,
    fun B hB => convergence hf hM hB, fun h0 hne x t ht => positive hf hM h0 hne x ht⟩
  · exact (smooth hf hM m (one_mem _)).congr fun z hz => heat_eq f z.1 hz
  · simp only [heat_eq f _ ht]
    exact (equation hf hM x ht).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun s hs => heat_eq f x hs)
  · exact bound (fun y => le_ciSup (f := fun y => |f y|) ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ y)
      x ht

end
end Arche.Lessons.Pde.HeatSolution
