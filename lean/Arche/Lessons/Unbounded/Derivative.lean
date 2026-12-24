import Arche.Lessons.Unbounded.Deficiency
import Arche.Lessons.Unbounded.Interval

/-!
# The operator of the derivative on an interval

Helper for `ana.unbounded.momentum.proof`: the operators `P` and `Q` on an open interval `S`,
bounded or not, and the first three steps of the proof, which are the same for all intervals.
-/

open MeasureTheory Set Filter Topology ComplexConjugate Complex

noncomputable section

namespace Arche.Lessons.Unbounded.Derivative

open LinearPMap Basics Arche.Lessons.Unbounded.Interval

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {S : Set ℝ} (hS : OpenInterval S)

/-- The pairs `(f, -i f')`, where the continuous function `F` of `f ∈ W(S)` satisfies the linear
condition `F ∈ L`. -/
def graphOf (L : Submodule ℂ (ℝ → ℂ)) : Submodule ℂ (L2 S × L2 S) where
  carrier := {p | ∃ F ∈ L, ∃ g, Prim S F p.1 g ∧ p.2 = (-I) • g}
  zero_mem' := ⟨_, L.zero_mem, 0, Prim.zero hS, by simp⟩
  add_mem' := by
    rintro p q ⟨F, hF, g, h, e⟩ ⟨F', hF', g', h', e'⟩
    exact ⟨_, L.add_mem hF hF', g + g', h.add hS h', by rw [Prod.snd_add, e, e', smul_add]⟩
  smul_mem' := by
    rintro c p ⟨F, hF, g, h, e⟩
    exact ⟨_, L.smul_mem c hF, c • g, h.smul hS c, by rw [Prod.smul_snd, e, smul_comm]⟩

/-- The operator `f ↦ -i f'` on the functions of `W(S)` that satisfy the condition `L`. -/
def op (L : Submodule ℂ (ℝ → ℂ)) : L2 S →ₗ.[ℂ] L2 S := (graphOf hS L).toLinearPMap

theorem op_graph (L : Submodule ℂ (ℝ → ℂ)) : (op hS L).graph = graphOf hS L := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro ⟨f, h⟩ ⟨F, -, g, hg, e⟩ (rfl : f = 0)
  change h = (-I) • g at e
  change h = 0
  rw [e, hg.unique hS (Prim.zero hS), smul_zero]

theorem mem_op {L : Submodule ℂ (ℝ → ℂ)} {f h : L2 S} :
    (f, h) ∈ (op hS L).graph ↔ ∃ F ∈ L, ∃ g, Prim S F f g ∧ h = (-I) • g := by
  rw [op_graph]; rfl

theorem mem_op_domain {L : Submodule ℂ (ℝ → ℂ)} {f : L2 S} :
    f ∈ (op hS L).domain ↔ ∃ F ∈ L, ∃ g, Prim S F f g := by
  rw [mem_domain_iff]
  simp only [mem_op]
  exact ⟨fun ⟨_, F, hF, g, hg, _⟩ => ⟨F, hF, g, hg⟩, fun ⟨F, hF, g, hg⟩ => ⟨_, F, hF, g, hg, rfl⟩⟩

theorem op_mono {L L' : Submodule ℂ (ℝ → ℂ)} (h : L ≤ L') : op hS L ≤ op hS L' := by
  rw [← le_graph_iff]
  rintro ⟨f, g⟩ hp
  obtain ⟨F, hF, r⟩ := (mem_op hS).1 hp
  exact (mem_op hS).2 ⟨F, h hF, r⟩

/-- The functions that are `0` at the endpoints. -/
def vanishing (S : Set ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {F | ∀ x ∈ frontier S, F x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' h h' x hx := by rw [Pi.add_apply, h x hx, h' x hx, add_zero]
  smul_mem' c F h x hx := by rw [Pi.smul_apply, h x hx, smul_zero]

/-- `P f = -i f'` on `W₀(S)`. -/
def P : L2 S →ₗ.[ℂ] L2 S := op hS (vanishing S)

/-- `Q f = -i f'` on `W(S)`. -/
def Q : L2 S →ₗ.[ℂ] L2 S := op hS ⊤

theorem mem_P {f h : L2 S} : (f, h) ∈ (P hS).graph ↔
    ∃ F, (∀ x ∈ frontier S, F x = 0) ∧ ∃ g, Prim S F f g ∧ h = (-I) • g := mem_op hS

theorem mem_Q {f h : L2 S} : (f, h) ∈ (Q hS).graph ↔ ∃ F g, Prim S F f g ∧ h = (-I) • g := by
  refine (mem_op hS).trans ⟨fun ⟨F, _, h⟩ => ⟨F, h⟩, fun ⟨F, h⟩ => ⟨F, trivial, h⟩⟩

theorem P_le_Q : P hS ≤ Q hS := op_mono hS le_top

/-! ### Step 1. Integration by parts -/

include hS in
/-- Step 1. `⟨Q f, g⟩ - ⟨f, Q g⟩` is, up to the factor `i`, the difference of the boundary values. -/
theorem step_one {F G : ℝ → ℂ} {f f' g g' : L2 S} (hF : Prim S F f f') (hG : Prim S G g g') :
    ⟪(-I) • f', g⟫ - ⟪f, (-I) • g'⟫ = I * (rightValue S (fun t => conj (F t) * G t) -
      leftValue S (fun t => conj (F t) * G t)) := by
  rw [← hF.boundary hS hG, inner_smul_left, inner_smul_right, _root_.map_neg, conj_I]
  ring

include hS in
theorem sSup_mem_frontier (hb : BddAbove S) : sSup S ∈ frontier S := by
  refine ⟨csSup_mem_closure hS.nonempty hb, fun h => ?_⟩
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hS.isOpen.mem_nhds (interior_subset h))
  obtain ⟨y, hy, hy'⟩ := exists_between hab.2
  exact absurd (le_csSup hb (hsub ⟨hab.1.trans hy, hy'⟩)) (not_le.2 hy)

include hS in
theorem sInf_mem_frontier (hb : BddBelow S) : sInf S ∈ frontier S := by
  refine ⟨csInf_mem_closure hS.nonempty hb, fun h => ?_⟩
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hS.isOpen.mem_nhds (interior_subset h))
  obtain ⟨y, hy, hy'⟩ := exists_between hab.1
  exact absurd (csInf_le hb (hsub ⟨hy, hy'.trans hab.2⟩)) (not_le.2 hy')

include hS in
theorem frontier_disjoint {x : ℝ} (hx : x ∈ frontier S) : x ∉ S := fun h =>
  hx.2 (hS.isOpen.interior_eq.symm ▸ h)

include hS in
/-- An endpoint is the supremum or the infimum of the interval. -/
theorem frontier_cases {e : ℝ} (he : e ∈ frontier S) :
    (BddAbove S ∧ sSup S = e) ∨ (BddBelow S ∧ sInf S = e) := by
  obtain ⟨c, hc⟩ := hS.nonempty
  have hn := frontier_disjoint hS he
  have hne : c ≠ e := fun h => hn (h ▸ hc)
  rcases lt_or_gt_of_ne hne with h | h
  · have hu : ∀ x ∈ S, x ≤ e := fun x hx => by
      by_contra hlt
      exact hn (hS.conn.out hc hx ⟨h.le, (not_le.1 hlt).le⟩)
    have hb : BddAbove S := ⟨e, hu⟩
    refine Or.inl ⟨hb, le_antisymm (csSup_le hS.nonempty hu) ?_⟩
    exact closure_minimal (fun x hx => le_csSup hb hx) isClosed_Iic he.1
  · have hu : ∀ x ∈ S, e ≤ x := fun x hx => by
      by_contra hlt
      exact hn (hS.conn.out hx hc ⟨(not_le.1 hlt).le, h.le⟩)
    have hb : BddBelow S := ⟨e, hu⟩
    refine Or.inr ⟨hb, le_antisymm ?_ (le_csInf hS.nonempty hu)⟩
    exact closure_minimal (fun x hx => csInf_le hb hx) isClosed_Ici he.1

include hS in
/-- If the product of the two functions is `0` at the endpoints, the boundary terms are `0`. -/
theorem boundary_zero {Φ : ℝ → ℂ} (h : ∀ x ∈ frontier S, Φ x = 0) :
    rightValue S Φ - leftValue S Φ = 0 := by
  unfold rightValue leftValue
  split_ifs with h1 h2 h2
  · rw [h _ (sSup_mem_frontier hS h1), h _ (sInf_mem_frontier hS h2), sub_zero]
  · rw [h _ (sSup_mem_frontier hS h1), sub_zero]
  · rw [h _ (sInf_mem_frontier hS h2), sub_zero]
  · rw [sub_zero]

/-! ### Step 2. The adjoint of P -/

/-- A bounded measurable function that is `0` outside a bounded interval is square-integrable. -/
theorem memLp_of_bounded {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume) {a b C : ℝ}
    (hC : ∀ x ∈ Icc a b, ‖u x‖ ≤ C) (hz : ∀ x ∉ Icc a b, u x = 0) :
    MemLp u 2 (volume.restrict S) := by
  have e : u = (Icc a b).indicator u := by
    ext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hz x hx]
  have h : MemLp u 2 volume := by
    rw [e, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    refine MemLp.of_bound hu.restrict C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hC x hx
  exact h.restrict _

include hS in
/-- A real Lipschitz function that is `0` outside a bounded interval, for example one that is
linear on finitely many pieces, gives an element of `W(S)`. -/
theorem prim_of_lipschitz {φ : ℝ → ℝ} {K : NNReal} (h : LipschitzWith K φ) {a b : ℝ}
    (hz : ∀ x ∉ Icc a b, φ x = 0) :
    ∃ f f' : L2 S, Prim S (fun x => (φ x : ℂ)) f f' := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  have m1 : MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict S) := by
    refine memLp_of_bounded (continuous_ofReal.comp h.continuous).aestronglyMeasurable
      (C := C) (fun x hx => ?_) fun x hx => by rw [hz x hx, ofReal_zero]
    rw [norm_real]; exact hC x hx
  have m2 : MemLp (fun x => ((deriv φ x : ℝ) : ℂ)) 2 (volume.restrict S) := by
    have hm : Measurable (deriv φ) := measurable_deriv φ
    refine memLp_of_bounded (measurable_ofReal.comp hm).aestronglyMeasurable
      (a := a) (b := b) (C := K) (fun x _ => ?_) fun x hx => ?_
    · rw [norm_real]; exact norm_deriv_le_of_lipschitz h
    · have : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using hz y hy
      rw [this.deriv_eq, deriv_const, ofReal_zero]
  refine ⟨_, _, Prim.of_memLp hS (continuous_ofReal.comp h.continuous).continuousOn m1 m2
    fun x _ y _ _ => ?_⟩
  have ac : AbsolutelyContinuousOnInterval φ x y := h.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [intervalIntegral.integral_ofReal, ac.integral_deriv_eq_sub, ofReal_sub]
  rfl

/-- The distance to the complement of `(a, b)`, multiplied by `n` and cut off at `1`: a function
that is linear on three pieces of `[a, b]` and `0` outside. -/
def trapezoid (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ := min 1 (n * Metric.infDist x (Ioo a b)ᶜ)

theorem trapezoid_lipschitz (a b : ℝ) (n : ℕ) : LipschitzWith n (trapezoid a b n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := (Metric.lipschitz_infDist_pt (Ioo a b)ᶜ).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rw [Real.dist_eq]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, ← mul_sub, abs_mul, Nat.abs_cast]
  exact max_le (by positivity) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

theorem trapezoid_zero {a b : ℝ} (n : ℕ) {x : ℝ} (hx : x ∉ Ioo a b) : trapezoid a b n x = 0 := by
  rw [trapezoid, Metric.infDist_zero_of_mem hx, mul_zero]
  exact min_eq_right zero_le_one

theorem trapezoid_abs (a b : ℝ) (n : ℕ) (x : ℝ) : |trapezoid a b n x| ≤ 1 := by
  rw [trapezoid, abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))]
  exact min_le_left _ _

theorem trapezoid_tendsto {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun n => trapezoid a b n x) atTop (𝓝 1) := by
  have hpos : 0 < Metric.infDist x (Ioo a b)ᶜ :=
    (isOpen_Ioo.isClosed_compl.notMem_iff_infDist_pos ⟨a, fun h => lt_irrefl _ h.1⟩).1
      fun h => h hx
  refine tendsto_const_nhds.congr' ?_
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
  filter_upwards [h.eventually_ge_atTop 1] with n hn
  exact (min_eq_left hn).symm

theorem Icc_subset {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hS : OpenInterval S) : Icc a b ⊆ S :=
  hS.conn.out ha hb

/-- Step 2. `P` is densely defined: the trapezoids approximate the step functions. -/
theorem P_dense : Dense ((P hS).domain : Set (L2 S)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro h hh
  have hint : ∀ a ∈ S, ∀ b ∈ S, IntervalIntegrable h volume a b := fun a ha b hb =>
    intervalIntegrable hS (Lp.memLp h) (subset_closure ha) (subset_closure hb)
  have h0 := ae_zero hS hint fun a ha b hb hab => by
    have hsub : Ioo a b ⊆ S := Ioo_subset_Icc_self.trans (Icc_subset ha hb hS)
    have hi : IntegrableOn h (Ioo a b) := (hint a ha b hb).1.mono_set Ioo_subset_Ioc_self
    have hz : ∀ n, ∫ t in Ioo a b, (trapezoid a b n t : ℂ) * h t = 0 := by
      intro n
      obtain ⟨f, f', hf⟩ := prim_of_lipschitz hS (trapezoid_lipschitz a b n) (a := a) (b := b)
        fun x hx => trapezoid_zero n fun h => hx (Ioo_subset_Icc_self h)
      have hd : f ∈ (P hS).domain := (mem_op_domain hS).2 ⟨_, fun x hx => by
        rw [trapezoid_zero n fun h => frontier_disjoint hS hx (hsub h), ofReal_zero], _, hf⟩
      have h1 := hh f hd
      rw [L2.inner_def] at h1
      rw [← h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.isOpen.measurableSet hsub
        (f := fun t => (trapezoid a b n t : ℂ) * h t) fun x hx => by
          rw [trapezoid_zero n hx.2, ofReal_zero, zero_mul]]
      refine integral_congr_ae ?_
      filter_upwards [hf.ae] with t ht
      rw [ht, RCLike.inner_apply, conj_ofReal, mul_comm]
    have hl : Tendsto (fun n => ∫ t in Ioo a b, (trapezoid a b n t : ℂ) * h t) atTop
        (𝓝 (∫ t in Ioo a b, h t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => ‖h t‖) (fun n => ?_) hi.norm
        (fun n => ?_) ?_
      · exact (continuous_ofReal.comp
          (trapezoid_lipschitz a b n).continuous).aestronglyMeasurable.mul hi.1
      · refine Eventually.of_forall fun t => ?_
        rw [norm_mul, norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _) (trapezoid_abs a b n t)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have := ((continuous_ofReal.tendsto 1).comp (trapezoid_tendsto ht)).mul_const (h t)
        simpa using this
    simp only [hz] at hl
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact (tendsto_nhds_unique tendsto_const_nhds hl).symm
  exact Lp.ext (h0.trans (Lp.coeFn_zero _ _ _).symm)

/-- Step 2. `Q ⊆ P*`, by integration by parts. -/
theorem Q_le_adjoint : Q hS ≤ (P hS)† := by
  rw [← le_graph_iff]
  rintro ⟨g, h⟩ hg
  obtain ⟨G, g', hG, rfl⟩ := (mem_Q hS).1 hg
  refine (mem_graph_adjoint (P_dense hS)).2 fun f => ?_
  obtain ⟨F, hF0, f', hF, e⟩ := (mem_P hS).1 ((P hS).mem_graph f)
  rw [e, ← sub_eq_zero, step_one hS hF hG,
    boundary_zero hS fun x hx => by rw [hF0 x hx, _root_.map_zero, zero_mul], mul_zero]

include hS in
/-- A function that is constant almost everywhere on each bounded interval in `S` is constant
almost everywhere on `S`. -/
theorem ae_const {u : ℝ → ℂ}
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ C, ∀ᵐ t, t ∈ Ioo a b → u t = C) :
    ∃ C, ∀ᵐ t, t ∈ S → u t = C := by
  obtain ⟨c, hc⟩ := hS.nonempty
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.isOpen.mem_nhds hc)
  obtain ⟨a, ha, ha'⟩ := exists_between hlr.1
  obtain ⟨b, hb, hb'⟩ := exists_between hlr.2
  have haS : a ∈ S := hsub ⟨ha, ha'.trans hlr.2⟩
  have hbS : b ∈ S := hsub ⟨hlr.1.trans hb, hb'⟩
  have hab : a < b := ha'.trans hb
  obtain ⟨C, hC⟩ := h a haS b hbS hab
  refine ⟨C, ?_⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxS : x ∈ S := by
    by_contra hn
    exact hx fun h => absurd h hn
  obtain ⟨l', r', hlr', hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.isOpen.mem_nhds hxS)
  obtain ⟨a', h1, h2⟩ := exists_between hlr'.1
  obtain ⟨b', h3, h4⟩ := exists_between hlr'.2
  have ha'S : a' ∈ S := hsub' ⟨h1, h2.trans hlr'.2⟩
  have hb'S : b' ∈ S := hsub' ⟨hlr'.1.trans h3, h4⟩
  -- a larger interval that contains `(a, b)` and `(a', b')`
  have hmS : min a a' ∈ S := by rcases min_choice a a' with e | e <;> rw [e] <;> assumption
  have hMS : max b b' ∈ S := by rcases max_choice b b' with e | e <;> rw [e] <;> assumption
  obtain ⟨D, hD⟩ := h _ hmS _ hMS (((min_le_left _ _).trans_lt hab).trans_le (le_max_left _ _))
  have hCD : D = C := by
    by_contra hne
    have : volume (Ioo a b) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hC, hD] with t h1 h2 ht
      exact hne ((h2 ⟨(min_le_left _ _).trans_lt ht.1, ht.2.trans_le (le_max_left _ _)⟩).symm.trans
        (h1 ht))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  subst hCD
  refine ⟨_, inter_mem_nhdsWithin _ (Ioo_mem_nhds h2 h3), measure_mono_null ?_ (ae_iff.1 hD)⟩
  rintro t ⟨ht, hm⟩ hd
  exact ht fun _ => hd ⟨(min_le_right _ _).trans_lt hm.1, hm.2.trans_le (le_max_right _ _)⟩

include hS in
/-- Step 2, the main point. If `g ∈ D(P*)` and `h = P* g`, then on each `(a, b)` the function
`k + i g` with `k(x) = ∫ₐˣ h` is constant, since it is perpendicular to its difference from its
mean. -/
theorem const_on {g h : L2 S} (hgh : (g, h) ∈ (P hS)†.graph) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) :
    ∃ m : ℂ, ∀ᵐ t, t ∈ Ioo a b → (∫ s in a..t, h s) + I * g t = m := by
  have ha' := subset_closure ha
  have hsub : Icc a b ⊆ S := Icc_subset ha hb hS
  have hsub' : Ioc a b ⊆ S := Ioc_subset_Icc_self.trans hsub
  have hle : volume.restrict (Ioc a b) ≤ volume.restrict S := Measure.restrict_mono hsub' le_rfl
  have hih := intervalIntegrable hS (Lp.memLp h) ha' (subset_closure hb)
  let k : ℝ → ℂ := fun x => ∫ s in a..x, h s
  have hk : ContinuousOn k (Icc a b) :=
    (continuousOn_integral hS h ha').mono (hsub.trans subset_closure)
  let w : ℝ → ℂ := fun t => k t + I * g t
  have hw : MemLp w 2 (volume.restrict (Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
    refine MemLp.add ?_ (((Lp.memLp g).mono_measure hle).const_mul I)
    refine MemLp.of_bound ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Ioc_subset_Icc_self hx)
  -- the mean of `w`, and the difference `φ` of `w` from its mean
  let m : ℂ := (b - a : ℝ)⁻¹ • ∫ t in Ioc a b, w t
  let φ : ℝ → ℂ := (Ioc a b).indicator fun t => w t - m
  have hwm : MemLp (fun t => w t - m) 2 (volume.restrict (Ioc a b)) := hw.sub (memLp_const m)
  have hφ : MemLp φ 2 volume := (memLp_indicator_iff_restrict
    measurableSet_Ioc.nullMeasurableSet).2 hwm
  have hφi : Integrable φ := (integrable_indicator_iff measurableSet_Ioc).2
    (hwm.integrable one_le_two)
  have hmean : ∫ t in Ioc a b, φ t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun t => w t - m) fun t ht => indicator_of_mem ht _,
      integral_sub (hw.integrable one_le_two) (integrable_const m), integral_const]
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_pos.2 hab).le]
    rw [smul_inv_smul₀ hba, sub_self]
  -- the function `f(x) = ∫ₐˣ φ`, continued by zero, is in `W₀(S)`
  let F : ℝ → ℂ := fun x => ∫ t in a..x, φ t
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun x y => hφi.intervalIntegrable) a
  have hF0 : ∀ x ∉ Icc a b, F x = 0 := by
    intro x hx
    rcases lt_or_ge x a with h1 | h1
    · refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_ge h1.le] at ht
      exact indicator_of_notMem (fun h : t ∈ Ioc a b => not_lt.2 ht.2 h.1) _
    · have h2 : b < x := not_le.1 fun h => hx ⟨h1, h⟩
      change ∫ t in a..x, φ t = 0
      rw [← hmean, intervalIntegral.integral_of_le h1]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc_right h2.le) fun t ht => indicator_of_notMem ht.2 _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hFc.continuousOn
  have hFm : MemLp F 2 (volume.restrict S) :=
    memLp_of_bounded hFc.aestronglyMeasurable hC hF0
  have hφS : MemLp φ 2 (volume.restrict S) := hφ.restrict _
  have hprim := Prim.of_memLp hS hFc.continuousOn hFm hφS fun x _ y _ _ =>
    intervalIntegral.integral_interval_sub_left hφi.intervalIntegrable hφi.intervalIntegrable
  have hP := (mem_P hS).2 ⟨F, fun x hx => hF0 x fun h => frontier_disjoint hS hx (hsub h), _,
    hprim, rfl⟩
  obtain ⟨hd, e⟩ := Basics.mem_graph.1 hP
  have h1 := (mem_graph_adjoint (P_dense hS)).1 hgh ⟨_, hd⟩
  rw [e, inner_smul_left, _root_.map_neg, conj_I, neg_neg] at h1
  -- both sides are integrals over `(a, b)`
  have e1 : ⟪hφS.toLp φ, g⟫ = ∫ t in Ioc a b, conj (φ t) * g t := by
    rw [L2.inner_def, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.isOpen.measurableSet
      hsub' (f := fun t => conj (φ t) * g t) fun x hx => by
        rw [show φ x = 0 from indicator_of_notMem hx.2 _, _root_.map_zero, zero_mul]]
    refine integral_congr_ae ?_
    filter_upwards [hφS.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, mul_comm]
  have hFb : F b = 0 := by
    change ∫ t in a..b, φ t = 0
    rw [intervalIntegral.integral_of_le hab.le, hmean]
  have hFa : F a = 0 := intervalIntegral.integral_same
  have e2 : ⟪hFm.toLp F, h⟫ = ∫ t in Ioc a b, conj (F t) * h t := by
    have hz : ∀ x ∉ Ioc a b, F x = 0 := by
      intro x hx
      by_cases hxa : x = a
      · rw [hxa, hFa]
      · exact hF0 x fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm hxa), h.2⟩
    rw [L2.inner_def, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.isOpen.measurableSet
      hsub' (f := fun t => conj (F t) * h t) fun x hx => by
        rw [hz x hx.2, _root_.map_zero, zero_mul]]
    refine integral_congr_ae ?_
    filter_upwards [hFm.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, mul_comm]
  -- integration by parts on `[a, b]`
  have hφc : Integrable fun t => conj (φ t) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφi
  have hp := Interval.parts hab.le (F := fun t => conj (F t)) (f := fun t => conj (φ t))
    (G := k) (g := h) hφc.intervalIntegrable hih
    (fun x _ => by
      rw [hFa, _root_.map_zero, sub_zero, intervalIntegral.intervalIntegral_conj])
    (fun x _ => by
      rw [show k a = 0 from intervalIntegral.integral_same, sub_zero])
  rw [hFb, hFa, _root_.map_zero, zero_mul, zero_mul, sub_zero,
    intervalIntegral.integral_of_le hab.le] at hp
  have i1 : IntegrableOn (fun t => conj (φ t) * k t) (Ioc a b) :=
    (hφc.intervalIntegrable.mul_continuousOn (by rwa [uIcc_of_le hab.le])).1
  have i2 : IntegrableOn (fun t => conj (F t) * h t) (Ioc a b) :=
    (hih.continuousOn_mul (Complex.continuous_conj.comp hFc).continuousOn).1
  rw [integral_add i1 i2] at hp
  have i3 : IntegrableOn (fun t => conj (φ t) * g t) (Ioc a b) := by
    have := ((Lp.memLp g).mono_measure hle).integrable_mul (hφ.restrict (Ioc a b)).star
    exact this.congr (Eventually.of_forall fun t => mul_comm _ _)
  rw [e1, e2] at h1
  -- so `φ` is perpendicular to `w`, and to itself
  have h2 : ∫ t in Ioc a b, conj (φ t) * w t = 0 := by
    have : ∀ t, conj (φ t) * w t = conj (φ t) * k t + I * (conj (φ t) * g t) := fun t => by
      change conj (φ t) * (k t + I * g t) = _
      ring
    simp only [this]
    rw [integral_add i1 (i3.const_mul I), integral_const_mul]
    linear_combination hp + h1
  have h3 : ∫ t in Ioc a b, ((‖φ t‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hm0 : ∫ t in Ioc a b, conj (φ t) * m = 0 := by
      rw [integral_mul_const, integral_conj, hmean, _root_.map_zero, zero_mul]
    have i4 : IntegrableOn (fun t => conj (φ t) * w t) (Ioc a b) := by
      have := i1.add (i3.const_mul I)
      refine this.congr (Eventually.of_forall fun t => ?_)
      change conj (φ t) * k t + I * (conj (φ t) * g t) = conj (φ t) * (k t + I * g t)
      ring
    have h5 := integral_sub i4 (hφc.integrableOn.mul_const m)
    rw [h2, hm0, sub_zero] at h5
    rw [← h5]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    change _ = conj (φ t) * w t - conj (φ t) * m
    have : φ t = w t - m := indicator_of_mem ht _
    rw [← mul_sub, ← this, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  replace h3 := (integral_complex_ofReal (f := fun t => ‖φ t‖ ^ 2)).symm.trans h3
  rw [ofReal_eq_zero, integral_eq_zero_iff_of_nonneg
    (fun t => sq_nonneg _) (hφ.restrict _).norm.integrable_sq] at h3
  refine ⟨m, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h3] with t ht htm
  have hm := Ioo_subset_Ioc_self htm
  have h4 : φ t = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (ht hm))
  exact sub_eq_zero.1 ((indicator_of_mem hm fun t => w t - m).symm.trans h4)

/-- Step 2. `P* ⊆ Q`. -/
theorem adjoint_le_Q : (P hS)† ≤ Q hS := by
  rw [← le_graph_iff]
  rintro ⟨g, h⟩ hgh
  obtain ⟨c, hc⟩ := hS.nonempty
  have hc' := subset_closure hc
  have hi : ∀ x ∈ closure S, ∀ y ∈ closure S, IntervalIntegrable h volume x y :=
    fun x hx y hy => intervalIntegrable hS (Lp.memLp h) hx hy
  let k : ℝ → ℂ := fun x => ∫ s in c..x, h s
  -- `g = i k + C` almost everywhere on `S`
  obtain ⟨C, hC⟩ := ae_const hS (u := fun t => g t - I * k t) fun a ha b hb hab => by
    obtain ⟨m, hm⟩ := const_on hS hgh ha hb hab
    refine ⟨-I * m + I * ∫ s in a..c, h s, ?_⟩
    filter_upwards [hm] with t ht htm
    have htS := subset_closure (Icc_subset ha hb hS (Ioo_subset_Icc_self htm))
    have e : k t = (∫ s in a..t, h s) - ∫ s in a..c, h s :=
      (intervalIntegral.integral_interval_sub_left (hi a (subset_closure ha) t htS)
        (hi a (subset_closure ha) c hc')).symm
    rw [e, ← ht htm]
    linear_combination g t * I_mul_I
  refine (mem_Q hS).2 ⟨fun x => I * k x + C, I • h, ⟨?_, ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
  · exact (continuousOn_const.mul (continuousOn_integral hS h hc')).add continuousOn_const
  · refine (ae_restrict_iff' hS.isOpen.measurableSet).2 ?_
    filter_upwards [hC] with t ht htS
    linear_combination ht htS
  · rw [integral_congr hS (Lp.coeFn_smul I h) hx hy]
    change _ = ∫ t in x..y, I * h t
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_interval_sub_left (hi c hc' y hy) (hi c hc' x hx)]
    change I * k y + C - (I * k x + C) = I * (k y - k x)
    ring
  · rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

/-- Step 2. `P* = Q`. -/
theorem P_adjoint : (P hS)† = Q hS := le_antisymm (adjoint_le_Q hS) (Q_le_adjoint hS)

/-- Step 2. `P` is symmetric. -/
theorem P_symmetric : Symmetric (P hS) :=
  symmetric_iff.2 ⟨P_dense hS, (P_le_Q hS).trans (Q_le_adjoint hS)⟩

/-! ### Step 3. P is closed -/

/-- The function that is `1` at `e`, `0` at distance `δ` or more, and linear between. -/
def tent (e δ x : ℝ) : ℝ := max 0 (1 - |x - e| / δ)

theorem tent_lipschitz (e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (tent e δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hδ.le), Real.dist_eq, Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  rw [show 1 - |x - e| / δ - (1 - |y - e| / δ) = δ⁻¹ * (|y - e| - |x - e|) by
    field_simp; ring, abs_mul, abs_of_pos (inv_pos.2 hδ)]
  refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
    (inv_pos.2 hδ).le
  rw [sub_sub_sub_cancel_right, abs_sub_comm]

theorem tent_self (e δ : ℝ) : tent e δ e = 1 := by simp [tent]

theorem tent_zero {e δ x : ℝ} (hδ : 0 < δ) (h : δ ≤ |x - e|) : tent e δ x = 0 :=
  max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 h))

/-- Step 3. A function in `D(Q*)` is `0` at the endpoints: test it with a function that is `1` at
one endpoint and `0` near the other. -/
theorem adjoint_Q_le_P : (Q hS)† ≤ P hS := by
  have hPQ := P_le_Q hS
  have hQd : Dense ((Q hS).domain : Set (L2 S)) := (P_dense hS).mono hPQ.1
  rw [← le_graph_iff]
  rintro ⟨f, h⟩ hf
  have hfQ : (f, h) ∈ (Q hS).graph := by
    rw [← P_adjoint hS]
    exact le_graph_of_le (adjoint_anti (P_dense hS) hPQ) hf
  obtain ⟨F, f', hF, rfl⟩ := (mem_Q hS).1 hfQ
  refine (mem_P hS).2 ⟨F, fun e he => ?_, f', hF, rfl⟩
  obtain ⟨c, hc⟩ := hS.nonempty
  have hce : c ≠ e := fun h => frontier_disjoint hS he (h ▸ hc)
  have hδ : 0 < |c - e| := abs_pos.2 (sub_ne_zero.2 hce)
  obtain ⟨g, g', hG⟩ := prim_of_lipschitz hS (tent_lipschitz e hδ) (a := e - |c - e|)
    (b := e + |c - e|) fun x hx => tent_zero hδ (by
      by_contra hlt
      have := abs_lt.1 (not_le.1 hlt)
      exact hx ⟨by linarith [this.1], by linarith [this.2]⟩)
  obtain ⟨hd, e1⟩ := Basics.mem_graph.1 ((mem_Q hS).2 ⟨_, g', hG, rfl⟩)
  have h1 := (mem_graph_adjoint hQd).1 hf ⟨g, hd⟩
  rw [e1, ← sub_eq_zero, step_one hS hG hF] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left I_ne_zero
  simp only [conj_ofReal] at h2
  have hc1 : BddAbove S → c ≤ sSup S := fun hb => le_csSup hb hc
  have hc2 : BddBelow S → sInf S ≤ c := fun hb => csInf_le hb hc
  rcases frontier_cases hS he with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · have hl : leftValue S (fun t => (tent e |c - e| t : ℂ) * F t) = 0 := by
      unfold leftValue
      split_ifs with hb'
      · have h3 := hc1 hb
        have h4 := hc2 hb'
        rw [hs] at h3
        beta_reduce
        rw [tent_zero hδ, ofReal_zero, zero_mul]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rfl
    rw [hl, rightValue, ite_eq_left hb, hs, tent_self, ofReal_one, one_mul, sub_zero] at h2
    exact h2
  · have hr : rightValue S (fun t => (tent e |c - e| t : ℂ) * F t) = 0 := by
      unfold rightValue
      split_ifs with hb'
      · have h3 := hc2 hb
        have h4 := hc1 hb'
        rw [hs] at h3
        beta_reduce
        rw [tent_zero hδ, ofReal_zero, zero_mul]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rfl
    rw [hr, leftValue, ite_eq_left hb, hs, tent_self, ofReal_one, one_mul, zero_sub,
      neg_eq_zero] at h2
    exact h2

/-- Step 3. `P` is closed, since its closure is `P** = Q* ⊆ P`. -/
theorem P_isClosed : (P hS).IsClosed := by
  have hd := P_dense hS
  have hcl : (P hS).IsClosable := (Adjoint.dense_iff hd).1 (by
    rw [P_adjoint]; exact hd.mono (P_le_Q hS).1)
  have h := Adjoint.adjoint_adjoint hd hcl
  rw [P_adjoint] at h
  have e : P hS = (P hS).closure := le_antisymm (P hS).le_closure (h ▸ adjoint_Q_le_P hS)
  rw [e]
  exact Closed.closure_isClosed hcl

end Arche.Lessons.Unbounded.Derivative
