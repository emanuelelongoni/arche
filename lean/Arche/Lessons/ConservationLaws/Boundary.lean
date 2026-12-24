import Arche.Lessons.ConservationLaws.Shared

/-!
# Integration by parts at a curve

The second step of `ana.conservation.jump.proof`: in coordinates that move with the jump, each side leaves a
boundary term. It is stated for two functions `U`, `F` with `U_t + F_x = 0`, because the proof for the
entropies uses it with other functions than `u` and `f(u)`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws
noncomputable section

/-! ### Integration by parts over the half plane `y < 0` -/

/-- Integrate over `y ≤ -ε`. The first term is a derivative in `t` and contributes nothing, the second one
gives the values at `y = -ε`. Then `ε → 0`. -/
lemma flat {P Pt Q Qy : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (zP : ∀ p ∉ K, P p = 0) (zPt : ∀ p ∉ K, Pt p = 0) (zQ : ∀ p ∉ K, Q p = 0) (zQy : ∀ p ∉ K, Qy p = 0)
    (dP : ∀ y < 0, ∀ t, HasDerivAt (fun t => P (y, t)) (Pt (y, t)) t)
    (dQ : ∀ y < 0, ∀ t, HasDerivAt (fun y => Q (y, t)) (Qy (y, t)) y)
    (cPt : ContinuousOn Pt {p | p.1 < 0}) (cQy : ContinuousOn Qy {p | p.1 < 0})
    (cQ : ContinuousOn Q {p | p.1 ≤ 0}) {B : ℝ} (hB : ∀ p, p.1 < 0 → |Pt p + Qy p| ≤ B) :
    ∫ p in {p : ℝ × ℝ | p.1 < 0}, (Pt p + Qy p) = ∫ t, Q (0, t) := by
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have part : ∀ ε > 0, ∫ p in {p : ℝ × ℝ | p.1 ≤ -ε}, (Pt p + Qy p) = ∫ t, Q (-ε, t) := by
    intro ε hε
    have hcl : IsClosed {p : ℝ × ℝ | p.1 ≤ -ε} := isClosed_le continuous_fst continuous_const
    have hsub : {p : ℝ × ℝ | p.1 ≤ -ε} ⊆ {p | p.1 < 0} := fun p hp => by
      simp only [mem_ofPred_eq] at hp ⊢; linarith
    have i1 := integrableOn_of_zero (μ := volume) hcl hK (cPt.mono hsub) zPt
    have i2 := integrableOn_of_zero (μ := volume) hcl hK (cQy.mono hsub) zQy
    have es : {p : ℝ × ℝ | p.1 ≤ -ε} = Iic (-ε) ×ˢ univ := by ext; simp
    rw [integral_add i1 i2]
    rw [es] at i1 i2 ⊢
    rw [Measure.volume_eq_prod] at i1 i2 ⊢
    -- the derivative in `t`
    have e1 : ∫ p in Iic (-ε) ×ˢ (univ : Set ℝ), Pt p ∂(volume.prod volume) = 0 := by
      rw [setIntegral_prod _ i1]
      refine (setIntegral_congr_fun measurableSet_Iic fun y hy => ?_).trans (integral_zero _ _)
      have hy0 : y < 0 := lt_of_le_of_lt hy (by linarith)
      rw [Measure.restrict_univ]
      have c1 : Continuous fun t => Pt (y, t) := continuousOn_univ.mp
        (cPt.comp (by fun_prop) fun t _ => hy0)
      have c0 : Continuous fun t => P (y, t) :=
        continuous_iff_continuousAt.mpr fun t => (dP y hy0 t).continuousAt
      have z : ∀ {h : ℝ × ℝ → ℝ}, (∀ p ∉ K, h p = 0) → HasCompactSupport fun t => h (y, t) :=
        fun hz => HasCompactSupport.intro hK2 fun t ht => hz _ fun h => ht ⟨_, h, rfl⟩
      exact integral_eq_zero_of_hasDerivAt_of_integrable (dP y hy0)
        (c1.integrable_of_hasCompactSupport (z zPt)) (c0.integrable_of_hasCompactSupport (z zP))
    -- the derivative in `y`
    have e2 : ∫ p in Iic (-ε) ×ˢ (univ : Set ℝ), Qy p ∂(volume.prod volume) = ∫ t, Q (-ε, t) := by
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at i2
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [integral_prod_symm _ i2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have cy : ContinuousOn (fun y => Qy (y, t)) (Iic (-ε)) :=
        cQy.comp (by fun_prop) fun y hy => lt_of_le_of_lt (show y ≤ -ε from hy) (neg_neg_of_pos hε)
      have z : ∀ y ∉ Prod.fst '' K, (y, t) ∉ K := fun y hy h => hy ⟨_, h, rfl⟩
      have lim : Tendsto (fun y => Q (y, t)) atBot (𝓝 0) := by
        obtain ⟨m, hm⟩ := hK1.bddBelow
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot m] with y hy
        exact (zQ _ (z y fun h => (hm h).not_gt hy)).symm
      have := integral_Iic_of_hasDerivAt_of_tendsto' (a := -ε)
        (fun y hy => dQ y (lt_of_le_of_lt hy (by simpa using hε)) t)
        (integrableOn_of_zero isClosed_Iic hK1 cy fun y hy => zQy _ (z y hy)) lim
      simpa using this
    rw [e1, e2, zero_add]
  -- `ε → 0`, on the left side
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have εl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have open0 : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  have ig : IntegrableOn (fun p => Pt p + Qy p) {p : ℝ × ℝ | p.1 < 0} := by
    have mg := (cPt.add cQy).aestronglyMeasurable (μ := volume) open0.measurableSet
    have ib : IntegrableOn (K.indicator fun _ => B) {p : ℝ × ℝ | p.1 < 0} :=
      ((integrable_indicator_iff hK.measurableSet).mpr
        (integrableOn_const hK.measure_lt_top.ne)).integrableOn
    refine ib.mono' mg ((ae_restrict_iff' open0.measurableSet).mpr (Eventually.of_forall fun p hp => ?_))
    by_cases h : p ∈ K
    · rw [indicator_of_mem h]; exact hB p hp
    · rw [indicator_of_notMem h, zPt p h, zQy p h]; simp
  have un : ⋃ n, {p : ℝ × ℝ | p.1 ≤ -ε n} = {p | p.1 < 0} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩; linarith [ε0 n]
    · intro hp
      obtain ⟨n, hn⟩ := (εl.eventually (gt_mem_nhds (neg_pos.mpr hp))).exists
      exact ⟨n, by linarith⟩
  have L1 : Tendsto (fun n => ∫ p in {p : ℝ × ℝ | p.1 ≤ -ε n}, (Pt p + Qy p)) atTop
      (𝓝 (∫ p in {p : ℝ × ℝ | p.1 < 0}, (Pt p + Qy p))) := by
    rw [← un]
    refine tendsto_setIntegral_of_monotone
      (fun n => measurableSet_le measurable_fst measurable_const) (fun n m hnm p hp => ?_) (un ▸ ig)
    have : ε m ≤ ε n := Nat.one_div_le_one_div hnm
    simp only [mem_ofPred_eq] at hp ⊢
    linarith
  -- `ε → 0`, on the right side
  have L2 : Tendsto (fun n => ∫ t, Q (-ε n, t)) atTop (𝓝 (∫ t, Q (0, t))) := by
    obtain ⟨C, hC⟩ := (hK.inter_right (isClosed_le continuous_fst
      (continuous_const (y := (0:ℝ))))).exists_bound_of_continuousOn (cQ.mono inter_subset_right)
    have cn : ∀ y ≤ 0, Continuous fun t => Q (y, t) := fun y hy => continuousOn_univ.mp
      (cQ.comp (by fun_prop) fun t _ => hy)
    refine tendsto_integral_of_dominated_convergence ((Prod.snd '' K).indicator fun _ => |C|)
      (fun n => (cn _ (by linarith [ε0 n])).aestronglyMeasurable)
      ((integrable_indicator_iff hK2.measurableSet).mpr (integrableOn_const hK2.measure_lt_top.ne))
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · by_cases h : (-ε n, t) ∈ K
      · rw [indicator_of_mem (show t ∈ Prod.snd '' K from ⟨_, h, rfl⟩)]
        exact (hC _ ⟨h, by simpa using (ε0 n).le⟩).trans (le_abs_self C)
      · rw [zQ _ h, norm_zero]
        exact indicator_nonneg (fun _ _ => abs_nonneg C) t
    · have h0 : ContinuousWithinAt Q {p | p.1 ≤ 0} (0, t) := cQ _ (le_refl (0:ℝ))
      refine h0.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · have : Tendsto (fun n => (-ε n, t)) atTop (𝓝 (-0, t)) := εl.neg.prodMk_nhds tendsto_const_nhds
        simpa using this
      · simpa using (ε0 n).le
  exact tendsto_nhds_unique (L1.congr fun n => part _ (ε0 n)) L2

/-! ### Coordinates that move with the jump -/

section Curve
variable {I : Set ℝ} {s : ℝ → ℝ} {V : Set (ℝ × ℝ)} {U F φ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}

/-- `(y,t) ↦ (y+s(t),t)`. -/
def mv (s : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + s p.2, p.2)

/-- The part of `V` on the left side of the curve `x = s(t)`. -/
def leftOf (s : ℝ → ℝ) (V : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p ∈ V | p.1 < s p.2}

/-- The part of `V` on the right side of the curve `x = s(t)`. -/
def rightOf (s : ℝ → ℝ) (V : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p ∈ V | s p.2 < p.1}

lemma leftOf_subset : leftOf s V ⊆ V := fun _ hp => hp.1

lemma rightOf_subset : rightOf s V ⊆ V := fun _ hp => hp.1

lemma isOpen_leftOf (hs : ContinuousOn s I) (hV : IsOpen V) (hVI : ∀ p ∈ V, p.2 ∈ I) :
    IsOpen (leftOf s V) := by
  have : ContinuousOn (fun p : ℝ × ℝ => s p.2 - p.1) V :=
    (hs.comp continuousOn_snd hVI).sub continuousOn_fst
  convert this.isOpen_inter_preimage hV isOpen_Ioi (t := Ioi 0) using 1
  ext p; simp [leftOf]

lemma isOpen_rightOf (hs : ContinuousOn s I) (hV : IsOpen V) (hVI : ∀ p ∈ V, p.2 ∈ I) :
    IsOpen (rightOf s V) := by
  have : ContinuousOn (fun p : ℝ × ℝ => p.1 - s p.2) V :=
    continuousOn_fst.sub (hs.comp continuousOn_snd hVI)
  convert this.isOpen_inter_preimage hV isOpen_Ioi (t := Ioi 0) using 1
  ext p; simp [rightOf]

/-- `W(y,t) = U(y+s(t),t)` has `W_y = U_x` and `W_t = U_t + s' U_x`. -/
lemma mv_deriv {h : ℝ × ℝ → ℝ} {y t : ℝ} (hh : DifferentiableAt ℝ h (y + s t, t))
    (hs : DifferentiableAt ℝ s t) :
    HasDerivAt (fun y => h (mv s (y, t))) (dx h (mv s (y, t))) y ∧
    HasDerivAt (fun t => h (mv s (y, t))) (dt h (mv s (y, t)) + deriv s t * dx h (mv s (y, t))) t := by
  constructor
  · have g : HasDerivAt (fun y => (y + s t, t)) ((1:ℝ), (0:ℝ)) y :=
      ((hasDerivAt_id y).add_const _).prodMk (hasDerivAt_const y t)
    exact hh.hasFDerivAt.comp_hasDerivAt y g
  · have g : HasDerivAt (fun t => (y + s t, t)) (deriv s t, (1:ℝ)) t :=
      (hs.hasDerivAt.const_add y).prodMk (hasDerivAt_id t)
    have e : (deriv s t, (1:ℝ)) = (0, 1) + deriv s t • ((1:ℝ), (0:ℝ)) := by ext <;> simp
    have := HasFDerivAt.comp_hasDerivAt (f := fun t => (y + s t, t)) t hh.hasFDerivAt g
    rw [e, map_add, map_smul] at this
    exact this

/-- The substitution `x = y + s(t)` in the inner integral. -/
lemma integral_mv {g : ℝ × ℝ → ℝ} (hg : Integrable g) (hg' : Integrable fun p => g (mv s p)) :
    ∫ p, g (mv s p) = ∫ p, g p := by
  rw [Measure.volume_eq_prod] at hg hg' ⊢
  rw [integral_prod_symm _ hg, integral_prod_symm _ hg']
  exact integral_congr_ae (Eventually.of_forall fun t =>
    integral_add_right_eq_self (fun x => g (x, t)) (s t))

/-- `h(y+s(t),t)` for `y < 0`, continued by the values `c(t)` at `y = 0`. -/
def edge (s : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < 0 then h (mv s p) else c p.2

/-- The function with its limits as values on the curve is continuous up to the curve. -/
lemma edge_continuousOn (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    {h : ℝ × ℝ → ℝ} {c : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (leftOf s V))
    (hc : ∀ t, (s t, t) ∈ V → Tendsto h (𝓝[leftOf s V] (s t, t)) (𝓝 (c t))) :
    ContinuousOn (edge s h c) ({p | p.2 ∈ I ∧ mv s p ∈ V} ∩ {p | p.1 ≤ 0}) := by
  let W : Set (ℝ × ℝ) := {p | p.2 ∈ I ∧ mv s p ∈ V}
  have cm : ContinuousOn (mv s) {p | p.2 ∈ I} :=
    (continuousOn_fst.add (hs.continuousOn.comp continuousOn_snd fun p hp => hp)).prodMk continuousOn_snd
  have oW : IsOpen W := cm.isOpen_inter_preimage (hI.preimage continuous_snd) hV
  have cmW : ContinuousOn (mv s) W := cm.mono fun p hp => hp.1
  let A := W ∩ {p : ℝ × ℝ | p.1 < 0}
  have mL : ∀ p ∈ A, mv s p ∈ leftOf s V := fun p hp =>
    ⟨hp.1.2, by have : p.1 < 0 := hp.2; simp only [mv]; linarith⟩
  have clA : W ∩ {p | p.1 ≤ 0} ⊆ closure A := by
    intro p hp
    have : p ∈ closure {p : ℝ × ℝ | p.1 < 0} := by
      have := (isOpenMap_fst (X := ℝ) (Y := ℝ)).preimage_closure_eq_closure_preimage
        continuous_fst (Iio (0:ℝ))
      rw [closure_Iio] at this
      exact this ▸ hp.2
    exact oW.inter_closure ⟨hp.1, this⟩
  have lim : ∀ p ∈ W ∩ {p | p.1 ≤ 0}, Tendsto (fun p => h (mv s p)) (𝓝[A] p) (𝓝 (edge s h c p)) := by
    intro p hp
    have tm : Tendsto (mv s) (𝓝[A] p) (𝓝[leftOf s V] (mv s p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((cmW p hp.1).mono inter_subset_left).tendsto,
        eventually_nhdsWithin_of_forall mL⟩
    by_cases h0 : p.1 < 0
    · have : edge s h c p = h (mv s p) := ite_eq_left h0
      rw [this]
      exact (hh.continuousOn _ (mL p ⟨hp.1, h0⟩)).tendsto.comp tm
    · have e0 : p.1 = 0 := le_antisymm hp.2 (not_lt.mp h0)
      have em : mv s p = (s p.2, p.2) := by simp [mv, e0]
      have : edge s h c p = c p.2 := ite_eq_right h0
      rw [this]
      have hv := hp.1.2
      rw [em] at tm hv
      exact (hc p.2 hv).comp tm
  have := continuousOn_extendFrom clA fun p hp => ⟨_, lim p hp⟩
  exact this.congr fun p hp => (extendFrom_eq (clA hp) (lim p hp)).symm

/-- The limits at the curve are continuous. -/
lemma limit_continuousOn (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    {h : ℝ × ℝ → ℝ} {c : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (leftOf s V))
    (hc : ∀ t, (s t, t) ∈ V → Tendsto h (𝓝[leftOf s V] (s t, t)) (𝓝 (c t))) :
    ContinuousOn c {t | t ∈ I ∧ (s t, t) ∈ V} := by
  have := (edge_continuousOn hI hs hV hh hc).comp (f := fun t : ℝ => ((0:ℝ), t))
    (s := {t | t ∈ I ∧ (s t, t) ∈ V}) (by fun_prop)
    fun t ht => ⟨⟨ht.1, by simpa [mv] using ht.2⟩, le_refl (0:ℝ)⟩
  simpa [Function.comp_def, edge] using this

/-- Step 2 of `ana.conservation.jump.proof` in the form that is used there and for the entropies:
if `U_t + F_x = 0` on the left side of the curve and `U`, `F` have the limits `a`, `b` at the curve, then
`∫∫ (U φ_t + F φ_x) = ∫ (b - s' a) φ(s(t),t) dt`. -/
theorem left (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V) (hVI : ∀ p ∈ V, p.2 ∈ I)
    (hU : ContDiffOn ℝ 1 U (leftOf s V)) (hF : ContDiffOn ℝ 1 F (leftOf s V))
    (heq : ∀ p ∈ leftOf s V, dt U p + dx F p = 0)
    (ha : ∀ t, (s t, t) ∈ V → Tendsto U (𝓝[leftOf s V] (s t, t)) (𝓝 (a t)))
    (hb : ∀ t, (s t, t) ∈ V → Tendsto F (𝓝[leftOf s V] (s t, t)) (𝓝 (b t))) (hφ : Test V φ) :
    IntegrableOn (fun p => U p * dt φ p + F p * dx φ p) (leftOf s V) ∧
    IntegrableOn (fun t => (b t - deriv s t * a t) * φ (s t, t)) I ∧
    pair (leftOf s V) U F φ = ∫ t in I, (b t - deriv s t * a t) * φ (s t, t) := by
  have cs := hs.continuousOn
  have cs' : ContinuousOn (deriv s) I := hs.continuousOn_deriv_of_isOpen hI le_rfl
  have oL : IsOpen (leftOf s V) := isOpen_leftOf cs hV hVI
  -- the domain in the new coordinates
  let W : Set (ℝ × ℝ) := {p | p.2 ∈ I ∧ mv s p ∈ V}
  have cm : ContinuousOn (mv s) {p | p.2 ∈ I} :=
    (continuousOn_fst.add (cs.comp continuousOn_snd fun p hp => hp)).prodMk continuousOn_snd
  have oW : IsOpen W := cm.isOpen_inter_preimage (hI.preimage continuous_snd) hV
  have cmW : ContinuousOn (mv s) W := cm.mono fun p hp => hp.1
  let K : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1 - s p.2, p.2)) '' tsupport φ
  have hK : IsCompact K := by
    refine hφ.compact.isCompact.image_of_continuousOn ?_
    exact (continuousOn_fst.sub (cs.comp continuousOn_snd fun p hp => hVI p (hφ.sub hp))).prodMk
      continuousOn_snd
  have hKW : K ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hVI p (hφ.sub hp), by simpa [mv] using hφ.sub hp⟩
  have offK : ∀ p ∉ K, mv s p ∉ tsupport φ := fun p hp h => hp ⟨_, h, by simp [mv]⟩
  have z0 : ∀ p ∉ K, φ (mv s p) = 0 := fun p hp => image_eq_zero_of_notMem_tsupport (offK p hp)
  have zx : ∀ p ∉ K, dx φ (mv s p) = 0 := fun p hp => dx_zero (offK p hp)
  have zt : ∀ p ∉ K, dt φ (mv s p) = 0 := fun p hp => dt_zero (offK p hp)
  have open0 : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  have mL : ∀ p ∈ W ∩ {p | p.1 < 0}, mv s p ∈ leftOf s V := fun p hp =>
    ⟨hp.1.2, by have : p.1 < 0 := hp.2; simp only [mv]; linarith⟩
  let E := edge s
  have cU : ContinuousOn (E U a) (W ∩ {p | p.1 ≤ 0}) := edge_continuousOn hI hs hV hU ha
  have cF : ContinuousOn (E F b) (W ∩ {p | p.1 ≤ 0}) := edge_continuousOn hI hs hV hF hb
  have ds : ∀ t ∈ I, DifferentiableAt ℝ s t := fun t ht =>
    (hs.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds ht)
  have cφ := hφ.smooth.continuous
  have dφ : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have cs'W : ContinuousOn (fun p : ℝ × ℝ => deriv s p.2) W := cs'.comp continuousOn_snd fun p hp => hp.1
  -- `P = wΦ` and `Q = (f(w)-s'w)Φ` with their derivatives
  let P : ℝ × ℝ → ℝ := fun p => U (mv s p) * φ (mv s p)
  let Pt : ℝ × ℝ → ℝ := fun p => (dt U (mv s p) + deriv s p.2 * dx U (mv s p)) * φ (mv s p)
    + U (mv s p) * (dt φ (mv s p) + deriv s p.2 * dx φ (mv s p))
  let Q : ℝ × ℝ → ℝ := fun p => (E F b p - deriv s p.2 * E U a p) * φ (mv s p)
  let Qy : ℝ × ℝ → ℝ := fun p => (dx F (mv s p) - deriv s p.2 * dx U (mv s p)) * φ (mv s p)
    + (F (mv s p) - deriv s p.2 * U (mv s p)) * dx φ (mv s p)
  let g : ℝ × ℝ → ℝ := (leftOf s V).indicator fun p => U p * dt φ p + F p * dx φ p
  -- the identity `(wΦ)_t + ((f(w)-s'w)Φ)_y = u φ_t + f(u) φ_x`
  have sum : ∀ p, p.1 < 0 → Pt p + Qy p = g (mv s p) := by
    intro p hp
    by_cases hpK : p ∈ K
    · have hL := mL p ⟨hKW hpK, hp⟩
      simp only [g, indicator_of_mem hL]
      have := heq _ hL
      simp only [Pt, Qy]
      linear_combination φ (mv s p) * this
    · simp only [Pt, Qy, z0 p hpK, zx p hpK, zt p hpK, g]
      by_cases hL : mv s p ∈ leftOf s V
      · rw [indicator_of_mem hL, zx p hpK, zt p hpK]; ring
      · rw [indicator_of_notMem hL]; ring
  -- a bound
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, |g p| ≤ B := by
    have hK0 := hK.inter_right (isClosed_le continuous_fst (continuous_const (y := (0:ℝ))))
    obtain ⟨B, hB⟩ := hK0.exists_bound_of_continuousOn
      (f := fun p => E U a p * dt φ (mv s p) + E F b p * dx φ (mv s p))
      (((cU.mul (hφ.continuous_dt.comp_continuousOn (cmW.mono inter_subset_left))).add
        (cF.mul (hφ.continuous_dx.comp_continuousOn (cmW.mono inter_subset_left)))).mono
        (inter_subset_inter_left _ hKW))
    refine ⟨|B|, fun p => ?_⟩
    by_cases hL : p ∈ leftOf s V
    · simp only [g, indicator_of_mem hL]
      by_cases hp : p ∈ tsupport φ
      · have h0 : p.1 - s p.2 < 0 := sub_neg.mpr hL.2
        have := hB (p.1 - s p.2, p.2) ⟨⟨p, hp, rfl⟩, h0.le⟩
        have em : mv s (p.1 - s p.2, p.2) = p := by simp [mv]
        simp only [E, edge, ite_eq_left h0, em] at this
        exact this.trans (le_abs_self B)
      · simp [dx_zero hp, dt_zero hp]
    · simp only [g, indicator_of_notMem hL, abs_zero]; exact abs_nonneg B
  have cg : ContinuousOn (fun p => U p * dt φ p + F p * dx φ p) (leftOf s V) :=
    (hU.continuousOn.mul hφ.continuous_dt.continuousOn).add
      (hF.continuousOn.mul hφ.continuous_dx.continuousOn)
  have ig : Integrable g := by
    have ib : Integrable ((tsupport φ).indicator fun _ => B) :=
      (integrable_indicator_iff hφ.compact.isCompact.measurableSet).mpr
        (integrableOn_const hφ.compact.isCompact.measure_lt_top.ne)
    refine ib.mono' ((aestronglyMeasurable_indicator_iff oL.measurableSet).mpr
      (cg.aestronglyMeasurable oL.measurableSet)) (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [indicator_of_mem hp]; exact hB p
    · rw [indicator_of_notMem hp]
      by_cases hL : p ∈ leftOf s V
      · simp [g, indicator_of_mem hL, dx_zero hp, dt_zero hp]
      · simp [g, indicator_of_notMem hL]
  have cUm : ContinuousOn (fun p => U (mv s p)) (W ∩ {p | p.1 < 0}) :=
    hU.continuousOn.comp (cmW.mono inter_subset_left) mL
  have cFm : ContinuousOn (fun p => F (mv s p)) (W ∩ {p | p.1 < 0}) :=
    hF.continuousOn.comp (cmW.mono inter_subset_left) mL
  have cD : ∀ {h : ℝ × ℝ → ℝ}, ContinuousOn h (leftOf s V) →
      ContinuousOn (fun p => h (mv s p)) (W ∩ {p | p.1 < 0}) := fun hh =>
    hh.comp (cmW.mono inter_subset_left) mL
  have cC : ∀ {h : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}, Continuous h → ContinuousOn (fun p => h (mv s p)) (W ∩ S) :=
    fun hh => hh.comp_continuousOn (cmW.mono inter_subset_left)
  have cS : ∀ {S : Set (ℝ × ℝ)}, ContinuousOn (fun p : ℝ × ℝ => deriv s p.2) (W ∩ S) := cs'W.mono inter_subset_left
  have cPt : ContinuousOn Pt {p | p.1 < 0} := by
    refine glue oW hK.isClosed hKW ?_ fun p hp => by simp [Pt, z0 p hp, zx p hp, zt p hp]
    exact (((cD (continuousOn_dt oL hU)).add (cS.mul (cD (continuousOn_dx oL hU)))).mul (cC cφ)).add
      (cUm.mul ((cC hφ.continuous_dt).add (cS.mul (cC hφ.continuous_dx))))
  have cQy : ContinuousOn Qy {p | p.1 < 0} := by
    refine glue oW hK.isClosed hKW ?_ fun p hp => by simp [Qy, z0 p hp, zx p hp]
    exact (((cD (continuousOn_dx oL hF)).sub (cS.mul (cD (continuousOn_dx oL hU)))).mul (cC cφ)).add
      ((cFm.sub (cS.mul cUm)).mul (cC hφ.continuous_dx))
  have cQ : ContinuousOn Q {p | p.1 ≤ 0} := by
    refine glue oW hK.isClosed hKW ?_ fun p hp => by simp [Q, z0 p hp]
    exact (cF.sub (cS.mul cU)).mul (cC cφ)
  -- the derivatives
  have dU : ∀ {h : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 h (leftOf s V) → ∀ p ∈ leftOf s V, DifferentiableAt ℝ h p :=
    fun hh p hp => (hh.differentiableOn (by norm_num)).differentiableAt (oL.mem_nhds hp)
  have dP : ∀ y < 0, ∀ t, HasDerivAt (fun t => P (y, t)) (Pt (y, t)) t := by
    intro y hy t
    by_cases h : (y, t) ∈ K
    · have hW := hKW h
      have hL := mL _ ⟨hW, hy⟩
      exact ((mv_deriv (dU hU _ hL) (ds t hW.1)).2.mul (mv_deriv (dφ _) (ds t hW.1)).2)
    · have : (fun t => P (y, t)) =ᶠ[𝓝 t] fun _ => 0 := by
        have c : Continuous fun t : ℝ => (y, t) := by fun_prop
        filter_upwards [c.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds h)] with t' ht'
        simp [P, z0 _ ht']
      have e : Pt (y, t) = 0 := by simp [Pt, z0 _ h, zx _ h, zt _ h]
      rw [e]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq this
  have dQ : ∀ y < 0, ∀ t, HasDerivAt (fun y => Q (y, t)) (Qy (y, t)) y := by
    intro y hy t
    have near : (fun y => Q (y, t)) =ᶠ[𝓝 y]
        fun y => (F (mv s (y, t)) - deriv s t * U (mv s (y, t))) * φ (mv s (y, t)) := by
      filter_upwards [gt_mem_nhds hy] with y' hy'
      simp only [Q, E, edge, ite_eq_left hy']
    refine HasDerivAt.congr_of_eventuallyEq ?_ near
    by_cases h : (y, t) ∈ K
    · have hW := hKW h
      have hL := mL _ ⟨hW, hy⟩
      exact ((mv_deriv (dU hF _ hL) (ds t hW.1)).1.sub
        ((mv_deriv (dU hU _ hL) (ds t hW.1)).1.const_mul _)).mul (mv_deriv (dφ _) (ds t hW.1)).1
    · have : (fun y => (F (mv s (y, t)) - deriv s t * U (mv s (y, t))) * φ (mv s (y, t)))
          =ᶠ[𝓝 y] fun _ => 0 := by
        have c : Continuous fun y : ℝ => (y, t) := by fun_prop
        filter_upwards [c.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds h)] with t' ht'
        simp [z0 _ ht']
      have e : Qy (y, t) = 0 := by simp [Qy, z0 _ h, zx _ h]
      rw [e]
      exact (hasDerivAt_const y 0).congr_of_eventuallyEq this
  have main := flat hK (P := P) (Q := Q) (fun p hp => by simp [P, z0 p hp])
    (fun p hp => by simp [Pt, z0 p hp, zx p hp, zt p hp]) (fun p hp => by simp [Q, z0 p hp])
    (fun p hp => by simp [Qy, z0 p hp, zx p hp]) dP dQ cPt cQy cQ (B := B)
    (fun p hp => by rw [sum p hp]; exact hB _)
  -- back to the old coordinates
  have eg : (fun p => g (mv s p)) = {p : ℝ × ℝ | p.1 < 0}.indicator fun p => Pt p + Qy p := by
    funext p
    by_cases hp : p.1 < 0
    · rw [indicator_of_mem (by exact hp), sum p hp]
    · rw [indicator_of_notMem (by exact hp)]
      refine indicator_of_notMem (fun hL => hp ?_) _
      have := hL.2
      simp only [mv] at this
      linarith
  have ig' : Integrable fun p => g (mv s p) := by
    have ib : Integrable (K.indicator fun _ => B) :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
    refine ib.mono' (eg ▸ (aestronglyMeasurable_indicator_iff open0.measurableSet).mpr
      ((cPt.add cQy).aestronglyMeasurable open0.measurableSet)) (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]; exact hB _
    · rw [indicator_of_notMem hp]
      by_cases hL : mv s p ∈ leftOf s V
      · simp [g, indicator_of_mem hL, zx p hp, zt p hp]
      · simp [g, indicator_of_notMem hL]
  have eQ : (fun t => Q (0, t)) = I.indicator fun t => (b t - deriv s t * a t) * φ (s t, t) := by
    funext t
    by_cases ht : t ∈ I
    · simp [indicator_of_mem ht, Q, E, edge, mv]
    · have : φ (s t, t) = 0 := hφ.zero fun h => ht (hVI _ h)
      simp [indicator_of_notMem ht, Q, mv, this]
  have iQ : Integrable fun t => Q (0, t) :=
    (continuousOn_univ.mp (cQ.comp (by fun_prop) fun t _ => le_refl (0:ℝ))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hK.image continuous_snd) fun t ht => by
        have : ((0:ℝ), t) ∉ K := fun h => ht ⟨_, h, rfl⟩
        simp [Q, z0 _ this])
  refine ⟨(integrable_indicator_iff oL.measurableSet).mp ig,
    (integrable_indicator_iff hI.measurableSet).mp (eQ ▸ iQ), ?_⟩
  calc pair (leftOf s V) U F φ = ∫ p, g p := (integral_indicator oL.measurableSet).symm
    _ = ∫ p, g (mv s p) := (integral_mv ig ig').symm
    _ = ∫ p in {p : ℝ × ℝ | p.1 < 0}, (Pt p + Qy p) := by rw [eg, integral_indicator open0.measurableSet]
    _ = ∫ t, Q (0, t) := main
    _ = ∫ t in I, (b t - deriv s t * a t) * φ (s t, t) := by rw [eQ, integral_indicator hI.measurableSet]

/-- Near the curve `U` is bounded on compact sets. -/
lemma bounded_left (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V) (hVI : ∀ p ∈ V, p.2 ∈ I)
    (hU : ContDiffOn ℝ 1 U (leftOf s V))
    (ha : ∀ t, (s t, t) ∈ V → Tendsto U (𝓝[leftOf s V] (s t, t)) (𝓝 (a t))) {T : Set (ℝ × ℝ)}
    (hT : IsCompact T) (hTV : T ⊆ V) : ∃ B, ∀ p ∈ leftOf s V, p ∈ T → |U p| ≤ B := by
  let m : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - s p.2, p.2)
  have em : ∀ p, mv s (m p) = p := fun p => by simp [mv, m]
  have hK : IsCompact (m '' T) := hT.image_of_continuousOn
    ((continuousOn_fst.sub (hs.continuousOn.comp continuousOn_snd fun p hp => hVI p (hTV hp))).prodMk
      continuousOn_snd)
  obtain ⟨B, hB⟩ := (hK.inter_right (isClosed_le continuous_fst
    (continuous_const (y := (0:ℝ))))).exists_bound_of_continuousOn
    ((edge_continuousOn hI hs hV hU ha).mono (inter_subset_inter_left _ (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hVI p (hTV hp), by rw [em]; exact hTV hp⟩)))
  refine ⟨B, fun p hp hpT => ?_⟩
  have h0 : (m p).1 < 0 := sub_neg.mpr hp.2
  have := hB (m p) ⟨⟨p, hpT, rfl⟩, h0.le⟩
  rwa [edge, ite_eq_left h0, em] at this

/-- The curve meets a compact subset of `V` in a compact set of times. -/
lemma compact_times (hs : ContinuousOn s I) (hVI : ∀ p ∈ V, p.2 ∈ I) {T : Set (ℝ × ℝ)}
    (hT : IsCompact T) (hTV : T ⊆ V) : IsCompact {t | t ∈ I ∧ (s t, t) ∈ T} := by
  have hJ : IsCompact (Prod.snd '' T) := hT.image continuous_snd
  have hJI : Prod.snd '' T ⊆ I := by rintro _ ⟨p, hp, rfl⟩; exact hVI p (hTV hp)
  have := (((hs.mono hJI).prodMk continuousOn_id).preimage_isClosed_of_isClosed hJ.isClosed
    hT.isClosed)
  refine hJ.of_isClosed_subset this (fun t ht => ht.1) |> fun h => ?_
  convert h using 1
  ext t
  exact ⟨fun h => ⟨⟨_, h.2, rfl⟩, h.2⟩, fun h => ⟨hJI h.1, h.2⟩⟩

/-! ### The right side, by reflection -/

/-- `(x,t) ↦ (-x,t)`. -/
def refl : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℝ)

lemma refl_apply (p : ℝ × ℝ) : refl p = (-p.1, p.2) := rfl

lemma dx_refl (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : dx (fun p => h (refl p)) p = -dx h (refl p) := by
  have : fderiv ℝ (h ∘ refl) p = (fderiv ℝ h (refl p)).comp (refl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    refl.comp_right_fderiv
  have e : refl ((1:ℝ), (0:ℝ)) = -(1, 0) := by simp [refl_apply]
  change fderiv ℝ (h ∘ refl) p (1, 0) = _
  rw [this]
  change fderiv ℝ h (refl p) (refl (1, 0)) = _
  rw [e, map_neg, dx]

lemma dt_refl (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : dt (fun p => h (refl p)) p = dt h (refl p) := by
  have : fderiv ℝ (h ∘ refl) p = (fderiv ℝ h (refl p)).comp (refl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    refl.comp_right_fderiv
  have e : refl ((0:ℝ), (1:ℝ)) = (0, 1) := by simp [refl_apply]
  change fderiv ℝ (h ∘ refl) p (0, 1) = _
  rw [this]
  change fderiv ℝ h (refl p) (refl (0, 1)) = _
  rw [e, dt]

lemma refl_preserving : MeasurePreserving refl (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg volume).prod (.id volume)

lemma refl_mem {p : ℝ × ℝ} : refl p ∈ rightOf s V ↔ p ∈ leftOf (fun t => -s t) (refl ⁻¹' V) := by
  simp only [rightOf, leftOf, refl_apply, mem_ofPred_eq, mem_preimage, lt_neg]

/-- Limits from the right side become limits from the left side. -/
lemma refl_limit {h : ℝ × ℝ → ℝ} {c : ℝ → ℝ}
    (hc : ∀ t, (s t, t) ∈ V → Tendsto h (𝓝[rightOf s V] (s t, t)) (𝓝 (c t))) (t : ℝ)
    (ht : (-s t, t) ∈ refl ⁻¹' V) : Tendsto (fun p => h (refl p))
      (𝓝[leftOf (fun t => -s t) (refl ⁻¹' V)] (-s t, t)) (𝓝 (c t)) := by
  have mt : MapsTo refl (leftOf (fun t => -s t) (refl ⁻¹' V)) (rightOf s V) := fun p hp => refl_mem.mpr hp
  have e : refl (-s t, t) = (s t, t) := by simp [refl_apply]
  rw [mem_preimage, e] at ht
  refine (hc t ht).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall mt⟩)
  have := (refl.continuous.tendsto (-s t, t)).mono_left
    (nhdsWithin_le_nhds (s := leftOf (fun t => -s t) (refl ⁻¹' V)))
  rwa [e] at this

/-- The same on the right side of the curve, with the opposite sign. -/
theorem right (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V) (hVI : ∀ p ∈ V, p.2 ∈ I)
    (hU : ContDiffOn ℝ 1 U (rightOf s V)) (hF : ContDiffOn ℝ 1 F (rightOf s V))
    (heq : ∀ p ∈ rightOf s V, dt U p + dx F p = 0)
    (ha : ∀ t, (s t, t) ∈ V → Tendsto U (𝓝[rightOf s V] (s t, t)) (𝓝 (a t)))
    (hb : ∀ t, (s t, t) ∈ V → Tendsto F (𝓝[rightOf s V] (s t, t)) (𝓝 (b t))) (hφ : Test V φ) :
    IntegrableOn (fun p => U p * dt φ p + F p * dx φ p) (rightOf s V) ∧
    IntegrableOn (fun t => (b t - deriv s t * a t) * φ (s t, t)) I ∧
    pair (rightOf s V) U F φ = -∫ t in I, (b t - deriv s t * a t) * φ (s t, t) := by
  have pre : refl ⁻¹' (rightOf s V) = leftOf (fun t => -s t) (refl ⁻¹' V) := by
    ext p; exact refl_mem
  have mt : MapsTo refl (leftOf (fun t => -s t) (refl ⁻¹' V)) (rightOf s V) := fun p hp => refl_mem.mpr hp
  have sm : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n refl := refl.contDiff
  have hφ' : Test (refl ⁻¹' V) fun p => φ (refl p) :=
    ⟨hφ.smooth.comp sm, hφ.compact.comp_homeomorph refl.toHomeomorph, by
      have : tsupport (φ ∘ refl) = refl ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ refl.toHomeomorph
      exact this.subset.trans (preimage_mono hφ.sub)⟩
  obtain ⟨i1, i2, e⟩ := left (U := fun p => U (refl p)) (F := fun p => -F (refl p)) hI hs.neg
    (hV.preimage refl.continuous) (fun p hp => hVI (refl p) hp) (hU.comp sm.contDiffOn mt)
    (hF.comp sm.contDiffOn mt).neg
    (fun p hp => by
      have h1 : dx (fun p => -F (refl p)) p = -dx (fun p => F (refl p)) p := by
        simp only [dx]; rw [fderiv_fun_neg]; rfl
      rw [h1, dx_refl, dt_refl, neg_neg]
      exact heq _ (mt hp))
    (refl_limit ha) (fun t ht => (refl_limit hb t ht).neg) hφ'
  have ei : (fun p => U (refl p) * dt (fun p => φ (refl p)) p + -F (refl p) * dx (fun p => φ (refl p)) p)
      = (fun p => U p * dt φ p + F p * dx φ p) ∘ refl := by
    funext p; rw [dx_refl, dt_refl]; simp
  have eb : (fun t => (-b t - deriv (fun t => -s t) t * a t) * φ (refl (-s t, t)))
      = fun t => -((b t - deriv s t * a t) * φ (s t, t)) := by
    funext t; rw [deriv.fun_neg, refl_apply, neg_neg]; ring
  have emb : MeasurableEmbedding refl := refl.toHomeomorph.measurableEmbedding
  refine ⟨?_, ?_, ?_⟩
  · rw [ei, ← pre] at i1
    exact (refl_preserving.integrableOn_comp_preimage emb).mp i1
  · have := i2.neg
    simpa only [eb, Pi.neg_def, neg_neg] using this
  · rw [pair, ei, ← pre] at e
    simp only [Function.comp_def] at e
    rw [refl_preserving.setIntegral_preimage_emb emb
      (fun p => U p * dt φ p + F p * dx φ p)] at e
    rw [pair, e, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t => congrFun eb t)

/-! ### Both sides -/

/-- The curve has the measure `0`. -/
lemma curve_null (hI : IsOpen I) (hs : ContinuousOn s I) :
    volume {p : ℝ × ℝ | p.2 ∈ I ∧ p.1 = s p.2} = 0 := by
  have hm : Measurable (I.indicator s) := by
    classical
    rw [← piecewise_eq_indicator]
    exact hs.measurable_piecewise continuousOn_const hI.measurableSet
  have ms : MeasurableSet {p : ℝ × ℝ | p.1 = I.indicator s p.2} :=
    measurableSet_eq_fun measurable_fst (hm.comp measurable_snd)
  refine measure_mono_null (t := {p : ℝ × ℝ | p.1 = I.indicator s p.2})
    (fun p hp => by simp [indicator_of_mem hp.1, hp.2]) ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm ms]
  refine (lintegral_congr fun t => ?_).trans lintegral_zero
  have : (fun x : ℝ => (x, t)) ⁻¹' {p : ℝ × ℝ | p.1 = I.indicator s p.2} = {I.indicator s t} := by
    ext x; simp
  rw [this, Real.volume_singleton]

/-- Both sides together: what is left of `∫∫_V (U φ_t + F φ_x)` is the difference of the boundary terms. -/
theorem boundary {am ap bm bp : ℝ → ℝ} (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    (hVI : ∀ p ∈ V, p.2 ∈ I)
    (hU : ContDiffOn ℝ 1 U (leftOf s V)) (hF : ContDiffOn ℝ 1 F (leftOf s V))
    (hU' : ContDiffOn ℝ 1 U (rightOf s V)) (hF' : ContDiffOn ℝ 1 F (rightOf s V))
    (heq : ∀ p ∈ leftOf s V, dt U p + dx F p = 0) (heq' : ∀ p ∈ rightOf s V, dt U p + dx F p = 0)
    (ham : ∀ t, (s t, t) ∈ V → Tendsto U (𝓝[leftOf s V] (s t, t)) (𝓝 (am t)))
    (hbm : ∀ t, (s t, t) ∈ V → Tendsto F (𝓝[leftOf s V] (s t, t)) (𝓝 (bm t)))
    (hap : ∀ t, (s t, t) ∈ V → Tendsto U (𝓝[rightOf s V] (s t, t)) (𝓝 (ap t)))
    (hbp : ∀ t, (s t, t) ∈ V → Tendsto F (𝓝[rightOf s V] (s t, t)) (𝓝 (bp t))) (hφ : Test V φ) :
    IntegrableOn (fun p => U p * dt φ p + F p * dx φ p) V ∧
    pair V U F φ = ∫ t in I, ((bm t - deriv s t * am t) - (bp t - deriv s t * ap t)) * φ (s t, t) := by
  obtain ⟨i1, j1, e1⟩ := left hI hs hV hVI hU hF heq ham hbm hφ
  obtain ⟨i2, j2, e2⟩ := right hI hs hV hVI hU' hF' heq' hap hbp hφ
  have ae : (leftOf s V ∪ rightOf s V : Set (ℝ × ℝ)) =ᵐ[volume] V := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have sub : leftOf s V ∪ rightOf s V ⊆ V := union_subset (fun p hp => hp.1) fun p hp => hp.1
      rw [sdiff_eq_empty.mpr sub, measure_empty]
    refine measure_mono_null (fun p hp => ?_) (curve_null hI hs.continuousOn)
    refine ⟨hVI p hp.1, ?_⟩
    rcases lt_trichotomy p.1 (s p.2) with h | h | h
    · exact absurd (Or.inl ⟨hp.1, h⟩) hp.2
    · exact h
    · exact absurd (Or.inr ⟨hp.1, h⟩) hp.2
  have dis : Disjoint (leftOf s V) (rightOf s V) := disjoint_left.mpr fun p h h' => lt_asymm h.2 h'.2
  refine ⟨(i1.union i2).congr_set_ae ae.symm, ?_⟩
  rw [pair, ← setIntegral_congr_set ae,
    setIntegral_union dis (isOpen_rightOf hs.continuousOn hV hVI).measurableSet i1 i2]
  change pair _ U F φ + pair _ U F φ = _
  rw [e1, e2, ← sub_eq_add_neg, ← integral_sub j1 j2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

lemma bounded_right (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V) (hVI : ∀ p ∈ V, p.2 ∈ I)
    (hU : ContDiffOn ℝ 1 U (rightOf s V))
    (ha : ∀ t, (s t, t) ∈ V → Tendsto U (𝓝[rightOf s V] (s t, t)) (𝓝 (a t))) {T : Set (ℝ × ℝ)}
    (hT : IsCompact T) (hTV : T ⊆ V) : ∃ B, ∀ p ∈ rightOf s V, p ∈ T → |U p| ≤ B := by
  have mt : MapsTo refl (leftOf (fun t => -s t) (refl ⁻¹' V)) (rightOf s V) := fun p hp => refl_mem.mpr hp
  obtain ⟨B, hB⟩ := bounded_left (U := fun p => U (refl p)) (T := refl ⁻¹' T) hI hs.neg
    (hV.preimage refl.continuous) (fun p hp => hVI (refl p) hp)
    (hU.comp refl.contDiff.contDiffOn mt) (refl_limit ha)
    (refl.toHomeomorph.isCompact_preimage.mpr hT) (preimage_mono hTV)
  have rr : ∀ p, refl (refl p) = p := fun p => by simp [refl_apply]
  refine ⟨B, fun p hp hpT => ?_⟩
  have := hB (refl p) (refl_mem.mp (by rwa [rr])) (by rwa [mem_preimage, rr])
  rwa [rr] at this

/-- The limits on the right side are continuous too. -/
lemma limit_continuousOn' (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    {h : ℝ × ℝ → ℝ} {c : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (rightOf s V))
    (hc : ∀ t, (s t, t) ∈ V → Tendsto h (𝓝[rightOf s V] (s t, t)) (𝓝 (c t))) :
    ContinuousOn c {t | t ∈ I ∧ (s t, t) ∈ V} := by
  have mt : MapsTo refl (leftOf (fun t => -s t) (refl ⁻¹' V)) (rightOf s V) := fun p hp => refl_mem.mpr hp
  have := limit_continuousOn (h := fun p => h (refl p)) (c := c) hI hs.neg
    (hV.preimage refl.continuous) (hh.comp refl.contDiff.contDiffOn mt) (refl_limit hc)
  simpa [refl_apply] using this

/-- At every point of an open set there is a test function that is positive there and nowhere negative. -/
lemma bump (hV : IsOpen V) {p : ℝ × ℝ} (hp : p ∈ V) : ∃ φ, Test V φ ∧ (∀ z, 0 ≤ φ z) ∧ 0 < φ p := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hV p hp
  let f : ContDiffBump p := ⟨r/4, r/2, by positivity, by linarith⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, ?_⟩, fun z => f.nonneg, f.pos_of_mem_ball (by
    rw [Metric.mem_ball, dist_self]; exact half_pos hr)⟩
  rw [f.tsupport_eq]
  exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hB

/-- A continuous function on the curve with `∫ b(t) φ(s(t),t) dt ≥ 0` for all `φ ≥ 0` is nowhere negative. -/
lemma nonneg_on_curve {c : ℝ → ℝ} (hI : IsOpen I) (hs : ContinuousOn s I) (hV : IsOpen V)
    (hcu : ∀ t ∈ I, (s t, t) ∈ V) (hc : ContinuousOn c I)
    (h : ∀ φ, Test V φ → (∀ p, 0 ≤ φ p) → 0 ≤ ∫ t in I, c t * φ (s t, t)) : ∀ t ∈ I, 0 ≤ c t := by
  intro t₀ ht₀
  by_contra! hneg
  have near : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ c t < 0 := (hI.eventually_mem ht₀).and
    ((hc.continuousAt (hI.mem_nhds ht₀)).eventually (gt_mem_nhds hneg))
  obtain ⟨r, hr, hJ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  have hJ' : ∀ t ∈ Metric.closedBall t₀ r, t ∈ I ∧ c t < 0 := fun t ht => hJ ht
  obtain ⟨φ, hφ, h0, hpos⟩ := bump (hV.inter (Metric.isOpen_ball.preimage continuous_snd))
    (p := (s t₀, t₀)) ⟨hcu t₀ ht₀, show t₀ ∈ Metric.ball t₀ r from Metric.mem_ball_self hr⟩
  have z : ∀ t ∉ Metric.closedBall t₀ r, φ (s t, t) = 0 := fun t ht =>
    hφ.zero fun h => ht (Metric.ball_subset_closedBall h.2)
  have sub : Metric.closedBall t₀ r ⊆ I := fun t ht => (hJ' t ht).1
  let g : ℝ → ℝ := fun t => -(c t * φ (s t, t))
  have cg : ContinuousOn g I :=
    (hc.mul (hφ.smooth.continuous.comp_continuousOn (hs.prodMk continuousOn_id))).neg
  have ig : IntegrableOn g I :=
    ((cg.mono sub).integrableOn_compact (isCompact_closedBall t₀ r)).of_forall_sdiff_eq_zero
      hI.measurableSet fun t ht => by simp [g, z t ht.2]
  have g0 : 0 ≤ g := fun t => by
    by_cases ht : t ∈ Metric.closedBall t₀ r
    · have := mul_nonneg (neg_nonneg.mpr (hJ' t ht).2.le) (h0 (s t, t))
      simp only [g, Pi.zero_apply]; linarith
    · simp [g, z t ht]
  have : 0 < ∫ t in I, g t := by
    refine (integral_pos_iff_support_of_nonneg g0 ig).mpr ?_
    have cφ : ContinuousAt (fun t => φ (s t, t)) t₀ := by
      have := (hs.continuousAt (hI.mem_nhds ht₀)).prodMk (continuousAt_id (x := t₀))
      exact hφ.smooth.continuous.continuousAt.comp this
    obtain ⟨O, hO, oO, tO⟩ := eventually_nhds_iff.mp (near.and (cφ.eventually (lt_mem_nhds hpos)))
    refine (oO.measure_pos volume ⟨t₀, tO⟩).trans_le ?_
    rw [Measure.restrict_apply' hI.measurableSet]
    refine measure_mono fun t ht => ⟨?_, (hO t ht).1.1⟩
    exact neg_ne_zero.mpr (mul_ne_zero (hO t ht).1.2.ne (hO t ht).2.ne')
  have h' := h φ (hφ.mono inter_subset_left) h0
  simp only [g, integral_neg] at this
  linarith

end Curve

end
end Arche.Lessons.ConservationLaws
