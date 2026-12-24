import Mathlib
import Arche.Lessons.Potential.MaximumPrinciple
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Arche.Lessons.Potential.Smoothing
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Subharmonic
  Arche.Lessons.Potential.MaximumPrinciple
variable {n : ℕ} {U : Set (E n)} {v : E n → EReal}

/-- A smooth density that depends only on `|x|`, does not increase with it, and is `0` for
`|x| ≥ ε`. The last field says both that the value depends on the norm only and that it
does not increase. For `ε = 1` these are the hypotheses on `φ` in the atom. -/
structure Ker (φ : E n → ℝ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  off : ∀ x, ε ≤ ‖x‖ → φ x = 0
  one : ∫ x, φ x = 1
  radial : ∀ x y, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x

/-- `φ_ε(x) = ε^{-n} φ(x/ε)`. -/
def scaled (φ : E n → ℝ) (ε : ℝ) (x : E n) : ℝ := (ε^n)⁻¹ * φ (ε⁻¹ • x)

/-- `v_ε(x)`. The function `v` is `> -∞` almost everywhere by part (a), so its real part may stand
in the integral. -/
def mollify (φ : E n → ℝ) (v : E n → EReal) (ε : ℝ) (x : E n) : ℝ :=
  ∫ y in ball x ε, (v y).toReal * scaled φ ε (x - y)

/-- `U_ε`. -/
def inner (U : Set (E n)) (ε : ℝ) : Set (E n) := {x | closedBall x ε ⊆ U}

lemma scaledKer {φ : E n → ℝ} (h : Ker φ 1) {ε : ℝ} (p : 0 < ε) : Ker (scaled φ ε) ε where
  smooth := contDiff_const.mul (h.smooth.comp (by fun_prop))
  nonneg x := mul_nonneg (by positivity) (h.nonneg _)
  off x hx := by
    refine mul_eq_zero_of_right _ (h.off _ ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p,inv_mul_eq_div,le_div_iff₀ p]
    simpa using hx
  one := by
    unfold scaled
    rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg _ _ p.le,h.one,
      finrank_euclideanSpace_fin]
    simp [p.ne']
  radial x y hxy := by
    refine mul_le_mul_of_nonneg_left (h.radial _ _ ?_) (by positivity)
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)

lemma Ker.compact {φ : E n → ℝ} {ε : ℝ} (h : Ker φ ε) : HasCompactSupport φ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
  intro x hx
  by_contra hn
  exact hx (h.off x (by simpa using (not_le.mp fun l => hn (by simpa using l)).le))

lemma Ker.integrable {φ : E n → ℝ} {ε : ℝ} (h : Ker φ ε) : Integrable φ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

lemma Ker.even {φ : E n → ℝ} {ε : ℝ} (h : Ker φ ε) (x : E n) : φ (-x) = φ x :=
  le_antisymm (h.radial _ _ (by simp)) (h.radial _ _ (by simp))

/-- Averages of a globally integrable function with a density. -/
def conv (ψ V : E n → ℝ) (x : E n) : ℝ := ∫ z, ψ z * V (x - z)

lemma prodInt {b V : E n → ℝ} (ib : Integrable b) (iV : Integrable V) {a : E n → ℝ}
    (ma : AEStronglyMeasurable a volume) {A : ℝ} (ha : ∀ z, ‖a z‖ ≤ A) (x : E n) :
    Integrable (fun p : E n × E n => a p.1 * (b p.2 * V (x - p.1 - p.2)))
      ((volume : Measure (E n)).prod volume) := by
  have c := ib.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) iV
  have mp := (Measure.measurePreserving_sub_left (volume : Measure (E n)) x).prod
    (MeasurePreserving.id (volume : Measure (E n)))
  have d := mp.integrable_comp_of_integrable c
  exact d.bdd_mul (c := A) ma.comp_fst (ae_of_all _ fun p => ha p.1)

/-- Exchange of the two integrals. -/
lemma swap {a b V : E n → ℝ} (ib : Integrable b) (iV : Integrable V)
    (ma : AEStronglyMeasurable a volume) {A : ℝ} (ha : ∀ z, ‖a z‖ ≤ A) (x : E n) :
    conv a (conv b V) x = conv b (conv a V) x := by
  have i := prodInt ib iV ma ha x
  have q := integral_integral_swap (f := fun z w => a z * (b w * V (x - z - w))) i
  unfold conv
  simp_rw [← integral_const_mul]
  refine q.trans (integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun z => ?_)))
  dsimp only
  rw [show x - w - z = x - z - w by abel]
  ring

lemma Ker.bound {φ : E n → ℝ} {ε : ℝ} (h : Ker φ ε) (z : E n) : ‖φ z‖ ≤ φ 0 := by
  rw [Real.norm_of_nonneg (h.nonneg z)]
  exact h.radial _ _ (by simp)

lemma mulInt {ψ V : E n → ℝ} {ε : ℝ} (h : Ker ψ ε) (iV : Integrable V) (x : E n) :
    Integrable fun z => ψ z * V (x - z) :=
  (iV.comp_sub_left x).bdd_mul (c := ψ 0) h.smooth.continuous.aestronglyMeasurable
    (ae_of_all _ h.bound)

lemma convSmooth {ψ V : E n → ℝ} {ε : ℝ} (h : Ker ψ ε) (iV : Integrable V) :
    ContDiff ℝ ∞ (conv ψ V) :=
  h.compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) h.smooth iV.locallyIntegrable

/-- An upper bound of the function near the point bounds the smoothed function. -/
lemma convLe {ψ V : E n → ℝ} {ε c : ℝ} (h : Ker ψ ε) {x : E n}
    (i : Integrable fun z => ψ z * V (x - z)) (hc : ∀ᵐ z, ‖z‖ < ε → V (x - z) ≤ c) :
    conv ψ V x ≤ c := by
  have q : ∫ z, ψ z * c = c := by rw [integral_mul_const,h.one,one_mul]
  rw [← q]
  refine integral_mono_ae i (h.integrable.mul_const c) (hc.mono fun z hz => ?_)
  by_cases l : ‖z‖ < ε
  · exact mul_le_mul_of_nonneg_left (hz l) (h.nonneg z)
  simp [h.off z (not_lt.mp l)]

/-! ### Step 1 -/

lemma avgInt (hn : 2 ≤ n) (hv : Sub U v) {x : E n} {r : ℝ} (hr : 0 < r) (s : closedBall x r ⊆ U)
    (nb0 : v x ≠ ⊥) : IntegrableOn (fun y => (v y).toReal) (ball x r) ∧
      (∀ᵐ y ∂volume.restrict (ball x r), v y ≠ ⊥) ∧
      (v x).toReal ≤ ∫ y, (v y).toReal ∂nb x r := by
  have xm : x ∈ closedBall x r := mem_closedBall_self hr.le
  let _ := nbProb x hr
  have usc := hv.2.1.mono s
  obtain ⟨M,hM⟩ := upperBound (isCompact_closedBall x r) usc fun y hy => hv.1 y (s hy)
  have hm : AEMeasurable v (volume.restrict (ball x r)) :=
    uscMeas measurableSet_ball (usc.mono ball_subset_closedBall)
  have d := partDball hn hv hr s
  obtain ⟨i,a,q⟩ := of_ne_bot (μ := nb x r) (hm.smul_measure _) (ae_nb ((ae_restrict_mem
    measurableSet_ball).mono fun y hy => hM y (ball_subset_closedBall hy)))
    (fun z => nb0 (le_bot_iff.mp (z ▸ d)))
  have c0 : (volume (ball x r))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne
  refine ⟨(integrable_smul_measure c0 (ENNReal.inv_ne_top.mpr
    (measure_ball_pos volume _ hr).ne')).mp i,(Measure.absolutelyContinuous_smul c0).ae_le a,?_⟩
  change v x ≤ eint (nb x r) v at d
  rw [q,← EReal.coe_toReal (hv.1 x (s xm)) nb0] at d
  exact_mod_cast d

/-- ana.potential.smoothing.proof, step 1. The points with an integrable neighbourhood form an open
and closed part of `U`. -/
theorem integrability (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hv : Sub U v)
    (ne : ∃ x ∈ U, v x ≠ ⊥) : ∀ K ⊆ U, IsCompact K →
      IntegrableOn (fun y => (v y).toReal) K ∧ ∀ᵐ y ∂volume.restrict K, v y ≠ ⊥ := by
  let P := fun T : Set (E n) => IntegrableOn (fun y => (v y).toReal) T ∧
    ∀ᵐ y ∂volume.restrict T, v y ≠ ⊥
  let W := {x | x ∈ U ∧ ∃ r > 0, P (ball x r)}
  have Pm {S T : Set (E n)} (h : P T) (s : S ⊆ T) : P S :=
    ⟨h.1.mono_set s,ae_restrict_of_ae_restrict_of_subset s h.2⟩
  have oW : IsOpen W := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx,r,pr,h⟩
    obtain ⟨δ,pδ,s⟩ := Metric.isOpen_iff.mp op x hx
    refine ⟨min δ (r/2),lt_min pδ (half_pos pr),fun y hy => ⟨s (ball_subset_ball (min_le_left _ _) hy),
      r/2,half_pos pr,Pm h (ball_subset_ball' ?_)⟩⟩
    have := (mem_ball.mp hy).trans_le (min_le_right _ _)
    linarith
  have fin (y : E n) (r : ℝ) (pr : 0 < r) (s : closedBall y r ⊆ U) (h : v y ≠ ⊥) : P (ball y r) :=
    let q := avgInt hn hv pr s h
    ⟨q.1,q.2.1⟩
  have sub : U ⊆ W := by
    refine con.isPreconnected.subset_of_closure_inter_subset oW ?_ ?_
    · obtain ⟨x,hx,h⟩ := ne
      obtain ⟨r,pr,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
      exact ⟨x,hx,hx,r,pr,fin x r pr s h⟩
    rintro x ⟨cx,hx⟩
    by_contra hn'
    obtain ⟨t,pt,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
    let r := t/3
    have pr : 0 < r := by positivity
    -- All values near `x` are `-∞`.
    have bot (y) (hy : y ∈ ball x r) : v y = ⊥ := by
      by_contra h
      have hy' := mem_ball.mp hy
      have q := fin y (2*r) (by positivity) ((closedBall_subset_closedBall' (by
        unfold r at *; linarith)).trans s) h
      exact hn' ⟨hx,r,pr,Pm q (ball_subset_ball' (by rw [dist_comm]; linarith))⟩
    obtain ⟨y,⟨_,δ,pδ,h⟩,hy⟩ := Metric.mem_closure_iff.mp cx r pr
    rw [dist_comm] at hy
    have o := (isOpen_ball (x := x) (ε := r)).inter (isOpen_ball (x := y) (ε := δ))
    have pos := o.measure_pos volume ⟨y,mem_ball.mpr hy,mem_ball_self pδ⟩
    have z := h.2
    rw [ae_restrict_iff' measurableSet_ball,ae_iff] at z
    exact pos.ne' (measure_mono_null (fun z hz => by simpa using ⟨hz.2,bot z hz.1⟩) z)
  intro K sK kK
  refine kK.induction_on (p := P) ⟨integrableOn_empty,by simp⟩ (fun _ _ s h => Pm h s)
    (fun S T a b => ⟨a.1.union b.1,?_⟩) fun x hx => ?_
  · rw [ae_restrict_union_iff]
    exact ⟨a.2,b.2⟩
  obtain ⟨_,r,pr,h⟩ := sub (sK hx)
  exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pr),h⟩

/-! ### Step 2 -/

/-- The average over a ball as an integral around the origin. -/
lemma nbShift (V : E n → ℝ) (y : E n) (r : ℝ) :
    ∫ u, V u ∂nb y r = conv ((ball 0 r).indicator fun _ => (volume.real (ball y r))⁻¹) V y := by
  rw [nbInt,← integral_const_mul,← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self _ volume y]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have t : y - z ∈ ball y r ↔ z ∈ ball (0 : E n) r := by simp [dist_eq_norm]
  dsimp only
  by_cases h : z ∈ ball (0 : E n) r
  · rw [indicator_of_mem h,indicator_of_mem (t.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt t.mp h),zero_mul]

lemma volEq [Nonempty (Fin n)] (x y : E n) (r : ℝ) :
    volume.real (ball x r) = volume.real (ball y r) := by
  rw [measureReal_def,measureReal_def,Measure.addHaar_ball_center,Measure.addHaar_ball_center volume y]

/-- The real part of `v` on a compact set, continued by `0`. -/
def cut (K : Set (E n)) (v : E n → EReal) : E n → ℝ := K.indicator fun y => (v y).toReal

/-- Near `x` the function `v_ε` is an average of an integrable function on the whole space. -/
lemma mollifyEq {φ : E n → ℝ} (h : Ker φ 1) {ε : ℝ} (p : 0 < ε) {K : Set (E n)} {x : E n}
    (s : closedBall x ε ⊆ K) : mollify φ v ε x = conv (scaled φ ε) (cut K v) x := by
  unfold mollify conv
  rw [← integral_indicator measurableSet_ball,← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases l : ‖z‖ < ε
  · have m : x - z ∈ ball x ε := by simpa [dist_eq_norm] using l
    simp [indicator_of_mem m,cut,indicator_of_mem (s (ball_subset_closedBall m)),mul_comm]
  · have m : x - z ∉ ball x ε := by simpa [dist_eq_norm] using l
    simp [indicator_of_notMem m,(scaledKer h p).off z (not_lt.mp l)]

/-- `V` is the real part of `v` on a compact set `K ⊆ U`. -/
structure Cut (U K : Set (E n)) (v : E n → EReal) : Prop where
  int : Integrable (cut K v)
  sub : K ⊆ U
  bot : ∀ᵐ y, y ∈ K → v y ≠ ⊥

lemma Cut.avg {K : Set (E n)} (hn : 2 ≤ n) (hv : Sub U v) (hK : Cut U K v) {y : E n} {r : ℝ}
    (hr : 0 < r) (s : closedBall y r ⊆ K) (h : v y ≠ ⊥) : cut K v y ≤ ∫ u, cut K v u ∂nb y r := by
  have a := (avgInt hn hv hr (s.trans hK.sub) h).2.2
  rw [cut,indicator_of_mem (s (mem_closedBall_self hr.le))]
  refine a.trans_eq (integral_congr_ae (ae_nb ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)))
  exact (indicator_of_mem (s (ball_subset_closedBall hz)) fun y => (v y).toReal).symm

/-- ana.potential.smoothing.proof, step 2. The averages of the smoothed function: exchange the
integrals and use the averages of `v`. -/
lemma convMean {K : Set (E n)} (hn : 2 ≤ n) (hv : Sub U v) (hK : Cut U K v) {ψ : E n → ℝ} {ε : ℝ}
    (h : Ker ψ ε) {x : E n} {r : ℝ} (hr : 0 < r) (s : closedBall x (r+ε) ⊆ K) :
    conv ψ (cut K v) x ≤ ∫ u, conv ψ (cut K v) u ∂nb x r := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let c := (volume.real (ball x r))⁻¹
  let b : E n → ℝ := (ball 0 r).indicator fun _ => c
  have ib : Integrable b := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hb (z) : ‖b z‖ ≤ ‖c‖ := norm_indicator_le_norm_self _ _
  have e : ∫ u, conv ψ (cut K v) u ∂nb x r = conv ψ (conv b (cut K v)) x := by
    rw [nbShift]
    exact swap h.integrable hK.int ib.aestronglyMeasurable hb x
  rw [e]
  have i2 : Integrable fun z => ψ z * conv b (cut K v) (x - z) := by
    have q := (prodInt ib hK.int h.smooth.continuous.aestronglyMeasurable h.bound x).integral_prod_left
    exact q.congr (ae_of_all _ fun z => integral_const_mul (ψ z) fun w => b w * cut K v (x - z - w))
  refine integral_mono_ae (mulInt h hK.int x) i2 ?_
  have nb0 := ((Measure.measurePreserving_sub_left (volume : Measure (E n)) x).quasiMeasurePreserving).ae hK.bot
  filter_upwards [nb0] with z hz
  by_cases l : ‖z‖ < ε
  · have inc : closedBall (x - z) r ⊆ K := (closedBall_subset_closedBall' (by
      rw [dist_eq_norm]; simpa using l.le)).trans s
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg z)
    have a := hK.avg hn hv hr inc (hz (inc (mem_closedBall_self hr.le)))
    rw [nbShift,volEq (x - z) x] at a
    exact a
  simp [h.off z (not_lt.mp l)]

lemma cutOf (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hv : Sub U v)
    (ne : ∃ x ∈ U, v x ≠ ⊥) {K : Set (E n)} (kK : IsCompact K) (s : K ⊆ U) : Cut U K v := by
  obtain ⟨a,b⟩ := integrability hn op con hv ne K s kK
  exact ⟨(integrable_indicator_iff kK.measurableSet).mpr a,s,(ae_restrict_iff' kK.measurableSet).mp b⟩

/-- A little more room around a closed ball in `U`. -/
lemma room (op : IsOpen U) {x : E n} {ε : ℝ} (p : 0 < ε) (s : closedBall x ε ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall x (ε+δ) ⊆ U := by
  obtain ⟨δ,hδ,sub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op s
  rw [cthickening_closedBall hδ.le p.le,add_comm] at sub
  exact ⟨δ,hδ,sub⟩

/-- ana.potential.smoothing.proof, step 2, part (b). -/
theorem smooth (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hv : Sub U v)
    (ne : ∃ x ∈ U, v x ≠ ⊥) {φ : E n → ℝ} (h : Ker φ 1) {ε : ℝ} (p : 0 < ε) :
    IsOpen (inner U ε) ∧ ContDiffOn ℝ ∞ (mollify φ v ε) (inner U ε) ∧
    Sub (inner U ε) (fun x => (mollify φ v ε x : EReal)) := by
  have loc (x) (hx : x ∈ inner U ε) : ∃ δ : ℝ, 0 < δ ∧ closedBall x (ε+δ) ⊆ U := room op p hx
  have o : IsOpen (inner U ε) := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ,pδ,s⟩ := loc x hx
    exact ⟨δ,pδ,fun y hy => (closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])).trans s⟩
  have ev {x : E n} {δ : ℝ} {y : E n} (hy : dist y x ≤ δ) :
      mollify φ v ε y = conv (scaled φ ε) (cut (closedBall x (ε+δ)) v) y :=
    mollifyEq h p (closedBall_subset_closedBall' (by linarith))
  have cd : ContDiffOn ℝ ∞ (mollify φ v ε) (inner U ε) := by
    intro x hx
    obtain ⟨δ,pδ,s⟩ := loc x hx
    have hK := cutOf hn op con hv ne (isCompact_closedBall x (ε+δ)) s
    refine ((convSmooth (scaledKer h p) hK.int).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ball_mem_nhds x pδ] with y hy using ev (mem_ball.mp hy).le
  refine ⟨o,cd,(subReal cd.continuousOn).mpr fun x hx => ?_⟩
  obtain ⟨δ,pδ,s⟩ := loc x hx
  have hK := cutOf hn op con hv ne (isCompact_closedBall x (ε+δ)) s
  refine ⟨δ,pδ,fun y hy => (closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])).trans s,
    fun r pr hr => ?_⟩
  rw [ev (y := x) (x := x) (by simpa using pδ.le)]
  refine (convMean hn hv hK (scaledKer h p) pr (closedBall_subset_closedBall (by linarith))).trans_eq ?_
  exact integral_congr_ae (ae_nb ((ae_restrict_mem measurableSet_ball).mono fun y hy =>
    (ev ((mem_ball.mp hy).le.trans hr.le)).symm))

/-! ### Step 3 -/

/-- The set where a radial decreasing density is larger than `s` is a ball up to a null set. -/
lemma level [Nonempty (Fin n)] {ψ : E n → ℝ} {ε : ℝ} (h : Ker ψ ε) {s : ℝ} (hs : 0 < s) :
    {z | s < ψ z} =ᵐ[volume] (∅ : Set (E n)) ∨
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧ {z | s < ψ z} =ᵐ[volume] ball (0 : E n) ρ := by
  let T := {z | s < ψ z}
  have small (z) (hz : z ∈ T) : ‖z‖ < ε := by
    by_contra l
    have : s < ψ z := hz
    rw [h.off z (not_lt.mp l)] at this
    exact hs.not_gt this
  rcases T.eq_empty_or_nonempty with e|⟨z0,h0⟩
  · exact Or.inl (Eq.eventuallyEqSet e)
  let A := norm '' T
  have bA : BddAbove A := ⟨ε,by rintro _ ⟨z,hz,rfl⟩; exact (small z hz).le⟩
  let ρ := sSup A
  have up : T ⊆ closedBall 0 ρ := fun z hz => by simpa using le_csSup bA ⟨z,hz,rfl⟩
  have lo : ball 0 ρ ⊆ T := by
    intro z hz
    obtain ⟨_,⟨y,hy,rfl⟩,l⟩ := exists_lt_of_lt_csSup (s := A) ⟨_,z0,h0,rfl⟩ (by simpa using hz : ‖z‖ < ρ)
    exact lt_of_lt_of_le hy (h.radial z y l.le)
  have ρε : ρ ≤ ε := csSup_le ⟨_,z0,h0,rfl⟩ (by rintro _ ⟨z,hz,rfl⟩; exact (small z hz).le)
  have cb : closedBall (0 : E n) ρ =ᵐ[volume] ball 0 ρ := by
    have q : ∀ᵐ y : E n, ‖y‖ ≠ ρ := by
      rw [ae_iff]
      simpa [sphere] using Measure.addHaar_sphere (volume : Measure (E n)) 0 ρ
    refine Filter.eventuallyEqSet_iff.mpr (q.mono fun y hy => ?_)
    simp [le_iff_lt_or_eq,hy]
  have eq : T =ᵐ[volume] ball (0 : E n) ρ := by
    refine Filter.eventuallyEqSet_iff.mpr ((Filter.eventuallyEqSet_iff.mp cb).mono fun y hy => ?_)
    exact ⟨fun m => hy.mp (up m),fun m => lo m⟩
  rcases le_or_gt ρ 0 with z|z
  · rw [ball_eq_empty.mpr z] at eq
    exact Or.inl eq
  exact Or.inr ⟨ρ,z,ρε,eq⟩

/-- ana.potential.smoothing.proof, step 3. The density is a mixture of the constant densities on
the balls `{ψ > s}`. -/
lemma above {K : Set (E n)} (hn : 2 ≤ n) (hv : Sub U v) (hK : Cut U K v) {ψ : E n → ℝ} {ε : ℝ}
    (h : Ker ψ ε) {x : E n} (s : closedBall x ε ⊆ K) (hx : v x ≠ ⊥) :
    cut K v x ≤ conv ψ (cut K v) x := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let V := cut K v
  let G : E n → ℝ := (ball 0 ε).indicator fun z => V (x - z) - V x
  have iG : Integrable G := (integrable_indicator_iff measurableSet_ball).mpr
    ((hK.int.comp_sub_left x).integrableOn.sub (integrableOn_const measure_ball_lt_top.ne))
  let A := {p : E n × ℝ | 0 < p.2 ∧ p.2 < ψ p.1}
  have cψ := h.smooth.continuous
  have mA : MeasurableSet A := by
    have a : IsOpen {p : E n × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have b : IsOpen {p : E n × ℝ | p.2 < ψ p.1} := isOpen_lt continuous_snd (cψ.comp continuous_fst)
    exact (a.inter b).measurableSet
  let H : E n × ℝ → ℝ := A.indicator fun p => G p.1
  have iH : Integrable H ((volume : Measure (E n)).prod (volume : Measure ℝ)) := by
    have i1 : Integrable ((Ioo 0 (ψ 0)).indicator fun _ : ℝ => (1:ℝ)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
    refine ((iG.mul_prod i1).indicator mA).congr (ae_of_all _ fun p => ?_)
    by_cases m : p ∈ A
    · have : p.2 ∈ Ioo 0 (ψ 0) := ⟨m.1,m.2.trans_le (h.radial _ _ (by simp))⟩
      simp [H,indicator_of_mem m,indicator_of_mem this]
    simp [H,indicator_of_notMem m]
  have one (z) : ∫ t, H (z,t) = ψ z * G z := by
    have e : (fun t => H (z,t)) = (Ioo 0 (ψ z)).indicator fun _ => G z := by
      ext t
      simp [H,A,indicator]
    rw [e,integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioo_of_le (h.nonneg z),sub_zero]
  have two (t : ℝ) : 0 ≤ ∫ z, H (z,t) := by
    by_cases ht : 0 < t
    · have e : (fun z => H (z,t)) = {z | t < ψ z}.indicator G := by
        ext z
        simp [H,A,indicator,ht]
      rw [e,integral_indicator (isOpen_lt continuous_const cψ).measurableSet]
      rcases level h ht with q|⟨ρ,pρ,le,q⟩
      · rw [setIntegral_congr_set q]
        simp
      rw [setIntegral_congr_set q,setIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (ball_subset_ball le hz) _),
        integral_sub (hK.int.comp_sub_left x).integrableOn (integrableOn_const measure_ball_lt_top.ne)]
      have a := hK.avg hn hv pρ ((closedBall_subset_closedBall le).trans s) hx
      have vp : 0 < volume.real (ball (0 : E n) ρ) :=
        ENNReal.toReal_pos (measure_ball_pos volume _ pρ).ne' measure_ball_lt_top.ne
      have e2 : ∫ u, cut K v u ∂nb x ρ =
          (volume.real (ball (0 : E n) ρ))⁻¹ * ∫ z in ball (0 : E n) ρ, V (x - z) := by
        rw [nbShift,volEq x 0,conv,← integral_const_mul,← integral_indicator measurableSet_ball]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases m : z ∈ ball (0 : E n) ρ
        · simp only [indicator_of_mem m]; rfl
        · simp only [indicator_of_notMem m,zero_mul]
      rw [e2,← div_eq_inv_mul,le_div_iff₀ vp] at a
      simp only [setIntegral_const,smul_eq_mul,V] at *
      linarith
    have e : (fun z => H (z,t)) = fun _ => 0 := by
      ext z
      simp [H,A,ht]
    simp [e]
  have tot : 0 ≤ ∫ z, ψ z * G z := by
    simp_rw [← one]
    rw [integral_integral_swap (f := fun z t => H (z,t)) iH]
    exact integral_nonneg two
  have e : ∫ z, ψ z * G z = conv ψ V x - V x := by
    have a : ∫ z, ψ z * V x = V x := by rw [integral_mul_const,h.one,one_mul]
    rw [conv]
    conv_rhs => rw [← a]
    rw [← integral_sub (mulInt h hK.int x) (h.integrable.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases l : ‖z‖ < ε
    · simp [G,l,mul_sub,V]
    simp [h.off z (not_lt.mp l)]
  rw [e] at tot
  exact sub_nonneg.mp tot

/-! ### Step 4 -/

/-- Step 4 for a smooth function with nonnegative Laplace operator, in polar coordinates. -/
lemma smoothMono (hn : 2 ≤ n) {φ : E n → ℝ} (h : Ker φ 1) {w : E n → ℝ} (cw : ContDiff ℝ 2 w)
    {x : E n} {R δ ε : ℝ} (lap : ∀ y ∈ ball x R, 0 ≤ ∑ i, D (D w i) i y) (pδ : 0 < δ)
    (le : δ ≤ ε) (lt : ε < R) : conv (scaled φ δ) w x ≤ conv (scaled φ ε) w x := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let W := fun y => w (x + y)
  have cW : ContDiff ℝ 2 W := cw.comp (by fun_prop)
  have mono := surfaceMono cW (R := R) fun y hy => by
    rw [lapShift]
    exact lap _ (by simpa using hy)
  have cφ := h.smooth.continuous
  let e0 : E n := e ⟨0,by omega⟩
  have ne0 : ‖e0‖ = 1 := by simp [e0,e]
  -- Polar coordinates for one value of the parameter.
  have pol (t : ℝ) (pt : 0 < t) : conv (scaled φ t) w x =
      ∫ s in (0:ℝ)..1, s^(n-1) * (φ (s • e0) * surface W (t*s)) := by
    have a : conv (scaled φ t) w x = ∫ z, φ z * W (t • z) := by
      have q := Measure.integral_comp_smul_of_nonneg (volume : Measure (E n))
        (fun z => scaled φ t z * w (x + z)) t (hR := pt.le)
      rw [finrank_euclideanSpace_fin] at q
      have b : conv (scaled φ t) w x = ∫ z, scaled φ t z * w (x + z) := by
        rw [conv,← integral_neg_eq_self]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp [(scaledKer h pt).even z]
      have r : ∫ z, scaled φ t (t • z) * w (x + t • z) = (t^n)⁻¹ * ∫ z, φ z * W (t • z) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp [scaled,inv_smul_smul₀ pt.ne',W,mul_assoc]
      rw [r,smul_eq_mul] at q
      rw [b]
      exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n pt.ne')) q).symm
    have c : Continuous fun z => φ z * W (t • z) := by
      have := cW.continuous
      fun_prop
    rw [a,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1)
      (fun z hz => by rw [h.off z (by simpa using hz),zero_mul]),polar _ c one_pos]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    congr 1
    unfold surface
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have r : φ (s • θ.val) = φ (s • e0) := by
      have nθ : ‖θ.val‖ = 1 := by simp
      exact le_antisymm (h.radial _ _ (by simp [norm_smul,ne0]))
        (h.radial _ _ (by simp [norm_smul,ne0]))
    simp only [r,smul_smul]
  have cs := surfaceContinuous W cW.continuous
  rw [pol δ pδ,pol ε (pδ.trans_le le)]
  refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  have pε := pδ.trans_le le
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (h.nonneg _)) (pow_nonneg hs.1 _)
  exact mono ⟨mul_nonneg pδ.le hs.1,by nlinarith [hs.2]⟩ ⟨mul_nonneg pε.le hs.1,by nlinarith [hs.2]⟩
    (mul_le_mul_of_nonneg_right le hs.1)

/-- The same with a lower bound. -/
lemma geConv {ψ V : E n → ℝ} {ε c : ℝ} (h : Ker ψ ε) {x : E n}
    (i : Integrable fun z => ψ z * V (x - z)) (hc : ∀ᵐ z, ‖z‖ < ε → c ≤ V (x - z)) :
    c ≤ conv ψ V x := by
  have q : ∫ z, ψ z * c = c := by rw [integral_mul_const,h.one,one_mul]
  rw [← q]
  refine integral_mono_ae (h.integrable.mul_const c) i (hc.mono fun z hz => ?_)
  by_cases l : ‖z‖ < ε
  · exact mul_le_mul_of_nonneg_left (hz l) (h.nonneg z)
  simp [h.off z (not_lt.mp l)]

lemma convNear {ψ : E n → ℝ} {η c : ℝ} (k : Ker ψ η) {F : E n → ℝ} (cF : Continuous F) (x : E n)
    (near : ∀ z : E n, ‖z‖ < η → |F (x - z) - F x| ≤ c) : |conv ψ F x - F x| ≤ c := by
  have i : Integrable fun z => ψ z * F (x - z) :=
    (k.smooth.continuous.mul (cF.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right k.compact)
  have a : conv ψ F x ≤ F x + c := convLe k i (ae_of_all _ fun z hz => by
    linarith [(abs_le.mp (near z hz)).2])
  have b : F x - c ≤ conv ψ F x := geConv k i (ae_of_all _ fun z hz => by
    linarith [(abs_le.mp (near z hz)).1])
  rw [abs_le]
  constructor <;> linarith

/-- Smoothing a continuous function gives it back in the limit. -/
lemma convTendsto {φ : E n → ℝ} (h : Ker φ 1) {F : E n → ℝ} (cF : Continuous F) (x : E n) :
    Tendsto (fun η => conv (scaled φ η) F x) (𝓝[>] 0) (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro c pc
  obtain ⟨δ,pδ,hδ⟩ := Metric.continuous_iff.mp cF x (c/2) (half_pos pc)
  filter_upwards [Ioo_mem_nhdsGT pδ] with η hη
  rw [Real.dist_eq]
  refine (convNear (c := c/2) (scaledKer h hη.1) cF x fun z hz => ?_).trans_lt (half_lt_self pc)
  have q : dist (x - z) x < δ := by
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
    exact hz.trans hη.2
  have := hδ (x - z) q
  rw [Real.dist_eq] at this
  exact this.le

/-- ana.potential.smoothing.proof, step 4. Smooth twice, exchange the two smoothings, and let the
second parameter tend to `0`. -/
lemma monotone (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hv : Sub U v)
    (ne : ∃ x ∈ U, v x ≠ ⊥) {φ : E n → ℝ} (h : Ker φ 1) {δ ε : ℝ} (pδ : 0 < δ) (le : δ ≤ ε)
    {x : E n} (hx : x ∈ inner U ε) : mollify φ v δ x ≤ mollify φ v ε x := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have pε := pδ.trans_le le
  obtain ⟨a,pa,s⟩ := room op pε hx
  let K := closedBall x (ε+a)
  have hK : Cut U K v := cutOf hn op con hv ne (isCompact_closedBall _ _) s
  rw [mollifyEq h pδ (closedBall_subset_closedBall (by linarith) : closedBall x δ ⊆ K),
    mollifyEq h pε (closedBall_subset_closedBall (by linarith) : closedBall x ε ⊆ K)]
  have kδ := scaledKer h pδ
  have kε := scaledKer h pε
  refine le_of_tendsto_of_tendsto (convTendsto h (convSmooth kδ hK.int).continuous x)
    (convTendsto h (convSmooth kε hK.int).continuous x) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < a/2 by linarith)] with η hη
  have kη := scaledKer h hη.1
  rw [swap kδ.integrable hK.int kη.smooth.continuous.aestronglyMeasurable kη.bound,
    swap kε.integrable hK.int kη.smooth.continuous.aestronglyMeasurable kη.bound]
  have cw := convSmooth kη hK.int
  have cw2 : ContDiff ℝ 2 (conv (scaled φ η) (cut K v)) := cw.of_le (WithTop.coe_le_coe.mpr le_top)
  refine smoothMono hn h cw2 (R := ε + a/2) ((partE isOpen_ball cw2.contDiffOn).mp
    ((subReal cw.continuous.continuousOn).mpr fun y hy => ?_)) pδ le (by linarith)
  obtain ⟨ρ,pρ,sρ⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
  refine ⟨min ρ (a/2 - η),lt_min pρ (by linarith [hη.2]),
    (closedBall_subset_closedBall (min_le_left _ _)).trans sρ,fun r pr hr => ?_⟩
  refine convMean hn hv hK kη pr (closedBall_subset_closedBall' ?_)
  have := hr.trans_le (min_le_right _ _)
  linarith [mem_ball.mp hy]

/-- ana.potential.smoothing.proof, steps 3 to 5, part (c). -/
theorem limit (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hv : Sub U v)
    (ne : ∃ x ∈ U, v x ≠ ⊥) {φ : E n → ℝ} (h : Ker φ 1) {x : E n} (hx : x ∈ U) :
    (∀ ε, 0 < ε → x ∈ inner U ε → v x ≤ mollify φ v ε x) ∧
    Tendsto (fun ε => (mollify φ v ε x : EReal)) (𝓝[>] 0) (𝓝 (v x)) := by
  have low (ε) (pε : 0 < ε) (m : x ∈ inner U ε) : v x ≤ mollify φ v ε x := by
    by_cases b : v x = ⊥
    · exact b ▸ bot_le
    have hK := cutOf hn op con hv ne (isCompact_closedBall x ε) m
    have q := above hn hv hK (scaledKer h pε) Subset.rfl b
    rw [mollifyEq h pε (Subset.rfl : closedBall x ε ⊆ closedBall x ε),
      ← EReal.coe_toReal (hv.1 x hx) b]
    rw [cut,indicator_of_mem (mem_closedBall_self pε.le)] at q
    exact_mod_cast q
  obtain ⟨r,pr,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  refine ⟨low,tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT pr] with ε hε
    exact ha.trans_le (low ε hε.1 ((closedBall_subset_closedBall hε.2.le).trans s))
  obtain ⟨c,c1,c2⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  have q := hv.2.1 x hx c c1
  rw [op.nhdsWithin_eq hx] at q
  obtain ⟨ρ,pρ,hρ⟩ := Metric.eventually_nhds_iff_ball.mp q
  filter_upwards [Ioo_mem_nhdsGT (lt_min pr pρ)] with ε hε
  have m : closedBall x ε ⊆ U :=
    (closedBall_subset_closedBall (hε.2.trans_le (min_le_left _ _)).le).trans s
  have hK := cutOf hn op con hv ne (isCompact_closedBall x ε) m
  have k := scaledKer h hε.1
  refine lt_of_le_of_lt ?_ c2
  rw [mollifyEq h hε.1 (Subset.rfl : closedBall x ε ⊆ closedBall x ε),EReal.coe_le_coe_iff]
  have nb0 := ((Measure.measurePreserving_sub_left (volume : Measure (E n)) x).quasiMeasurePreserving).ae hK.bot
  refine convLe k (mulInt k hK.int x) (nb0.mono fun z hz l => ?_)
  have mz : x - z ∈ closedBall x ε := by simpa [dist_eq_norm] using l.le
  have b := hz mz
  have lt := hρ (x - z) (by simpa [dist_eq_norm] using l.trans (hε.2.trans_le (min_le_right _ _)))
  rw [cut,indicator_of_mem mz,← EReal.coe_le_coe_iff,EReal.coe_toReal (hv.1 _ (m mz)) b]
  exact le_of_lt lt

/-- ana.potential.smoothing.proof. Integrability on compact sets, smoothness and subharmonicity of
`v_ε` in `U_ε`, and the decreasing limit. -/
theorem smoothing (hn : 2 ≤ n) {φ : E n → ℝ} (h : Ker φ 1) (op : IsOpen U) (con : IsConnected U)
    (hv : Sub U v) (ne : ∃ x ∈ U, v x ≠ ⊥) :
    (∀ K ⊆ U, IsCompact K → IntegrableOn (fun y => (v y).toReal) K ∧
      ∀ᵐ y ∂volume.restrict K, v y ≠ ⊥) ∧
    (∀ᵐ y, y ∈ U → v y ≠ ⊥) ∧
    (∀ ε, 0 < ε → IsOpen (inner U ε) ∧ ContDiffOn ℝ ∞ (mollify φ v ε) (inner U ε) ∧
      Sub (inner U ε) (fun x => (mollify φ v ε x : EReal))) ∧
    ∀ x ∈ U, (∀ δ ε, 0 < δ → δ < ε → x ∈ inner U ε →
        v x ≤ mollify φ v δ x ∧ mollify φ v δ x ≤ mollify φ v ε x) ∧
      Tendsto (fun ε => (mollify φ v ε x : EReal)) (𝓝[>] 0) (𝓝 (v x)) := by
  have a := integrability hn op con hv ne
  refine ⟨a,?_,fun ε p => smooth hn op con hv ne h p,fun x hx => ?_⟩
  · rw [ae_iff]
    refine measure_null_of_locally_null _ fun y hy => ?_
    have my : y ∈ U ∧ v y = ⊥ := by simpa using hy
    obtain ⟨r,pr,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds my.1)
    refine ⟨closedBall y r ∩ {z | v z = ⊥},?_,?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y pr),self_mem_nhdsWithin]
        with z hz hz'
      exact ⟨hz,(show z ∈ U ∧ v z = ⊥ by simpa using hz').2⟩
    have q := (a _ s (isCompact_closedBall y r)).2
    rw [ae_restrict_iff' measurableSet_closedBall,ae_iff] at q
    exact measure_mono_null (fun z hz => by simpa using hz) q
  obtain ⟨l,t⟩ := limit hn op con hv ne h hx
  exact ⟨fun δ ε pδ lt m => ⟨l δ pδ ((closedBall_subset_closedBall lt.le).trans m),
    monotone hn op con hv ne h pδ lt.le m⟩,t⟩

end Arche.Lessons.Potential.Smoothing
