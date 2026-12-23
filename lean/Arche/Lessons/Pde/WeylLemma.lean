import Mathlib
import Arche.Lessons.Pde.Shared

open MeasureTheory Metric Set Filter
open scoped Topology Convolution
noncomputable section
namespace Arche.Lessons.Pde.WeylLemma
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.Shared

/-- ana.pde.weyl-lemma.proof, Step 3. Work with the measure restricted to
the averaging ball. Keeping the mass explicit gives the estimate even before
normalization. In the application C is max ρ divided by ε to the dimension. -/
theorem errorBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u k : X → ℝ} (hu : Integrable u μ)
    (hk : Integrable k μ) {C : ℝ} (bound : ∀ᵐ z ∂μ, ‖k z‖ ≤ C) (a : ℝ) :
    |(∫ z, u z * k z ∂μ) - a * (∫ z, k z ∂μ)| ≤ C * ∫ z, |u z - a| ∂μ := by
  have prod := hu.mul_bdd hk.aestronglyMeasurable bound
  rw [← integral_const_mul, ← integral_sub prod (hk.const_mul a), ← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hu.sub (integrable_const a)).abs.const_mul C)
  filter_upwards [bound] with z hz
  change ‖u z * k z - a * k z‖ ≤ C * |u z - a|
  rw [← sub_mul,norm_mul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

variable {n : ℕ} {U : Set (E n)} {u g : E n → ℝ} {ε δ : ℝ} {x : E n}

/-- Test functions: smooth, with compact support inside `U`. -/
def Test (U : Set (E n)) (φ : E n → ℝ) :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- The hypothesis of Weyl's lemma. -/
def Weak (U : Set (E n)) (u : E n → ℝ) :=
  ∀ φ, Test U φ → ∫ z in U, u z * ∑ i, D (D φ i) i z = 0

/-- The mass of the unnormalized kernel. -/
def mass (n : ℕ) (ε : ℝ) := ∫ z : E n, bump ε z

/-- The average `u_ε`, with `ρ_ε = bump ε / mass n ε`. -/
def avg (ε : ℝ) (u : E n → ℝ) (x : E n) := (∫ z, u z * bump ε (x-z)) / mass n ε

/-- The part of `u` on the closed ball around `x`. It is integrable. -/
def cut (u : E n → ℝ) (x : E n) (r : ℝ) := (closedBall x r).indicator u

/-! ### The kernel -/

lemma bumpEven (ε : ℝ) (z : E n) : bump ε (-z) = bump ε z := by simp [bump]

lemma bumpSupport (h : 0 < ε) : tsupport (bump (n := n) ε) ⊆ closedBall 0 ε :=
  closure_minimal (fun z hz => ball_subset_closedBall
    (Classical.byContradiction fun a => hz (bumpOff h z a))) isClosed_closedBall

lemma bumpCompact (h : 0 < ε) : HasCompactSupport (bump (n := n) ε) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bumpSupport h)

lemma bumpLe (ε : ℝ) (z : E n) : ‖bump ε z‖ ≤ 1 := by
  unfold bump
  rw [Real.norm_eq_abs,abs_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp h).le))

lemma massPos (h : 0 < ε) : 0 < mass n ε :=
  integral_pos_of_integrable_nonneg_ne_zero (bumpSmooth ε).continuous
    ((bumpSmooth ε).continuous.integrable_of_hasCompactSupport (bumpCompact h))
    (fun _ => expNegInvGlue.nonneg _) (x := 0)
    (expNegInvGlue.pos_of_pos (by simp : 0 < 1 - ‖ε⁻¹ • (0 : E n)‖^2)).ne'

lemma massScale (h : 0 < ε) : mass n ε = ε^n * mass n 1 := by
  have s := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E n))
    (fun z => bump 1 z) h.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at s
  unfold mass
  rw [← s]
  simp [bump]

/-! ### Convolutions -/

/-- Convolution of real functions. -/
abbrev conv (f k : E n → ℝ) := convolution f k (ContinuousLinearMap.mul ℝ ℝ) volume

lemma avgConv (ε : ℝ) (g : E n → ℝ) (x : E n) : avg ε g x = conv g (bump ε) x / mass n ε := rfl

/-- Differentiation under the integral. -/
lemma dConv (lg : LocallyIntegrable g) {k : E n → ℝ} (hk : HasCompactSupport k)
    (ck : ContDiff ℝ 1 k) (i : Fin n) : D (conv g k) i = conv g (D k i) := by
  funext x
  unfold D
  rw [(hk.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) lg ck x).fderiv]
  exact convolution_precompR_apply _ lg (hk.fderiv ℝ) (ck.continuous_fderiv one_ne_zero) _ _

lemma dCompact {k : E n → ℝ} (hk : HasCompactSupport k) (i : Fin n) :
    HasCompactSupport (D k i) := hk.fderiv_apply ℝ _

lemma dSm {k : E n → ℝ} (ck : ContDiff ℝ (↑(⊤ : ℕ∞)) k) (i : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (D k i) :=
  (ck.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma lapConv (lg : LocallyIntegrable g) {k : E n → ℝ} (hk : HasCompactSupport k)
    (ck : ContDiff ℝ (↑(⊤ : ℕ∞)) k) (x : E n) :
    ∑ i, D (D (conv g k) i) i x = ∫ z, g z * ∑ i, D (D k i) i (x-z) := by
  have s (i : Fin n) := dSm ck i
  simp_rw [dConv lg hk (ck.of_le (by simp)),
    fun i => dConv lg (dCompact hk i) ((s i).of_le (by simp)) i,Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => ?_]
  · rfl
  exact (dCompact (dCompact hk i) i).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) lg
    (dSm (s i) i).continuous x

/-! ### Step 1 -/

lemma cutInt (int : ∀ K ⊆ U, IsCompact K → IntegrableOn u K) {r : ℝ}
    (sub : closedBall x r ⊆ U) : Integrable (cut u x r) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr (int _ sub (isCompact_closedBall _ _))

/-- The average only sees the values on the closed ball. -/
lemma avgCut (h : 0 < ε) {y : E n} {r : ℝ} (sub : closedBall y ε ⊆ closedBall x r) :
    avg ε (cut u x r) y = avg ε u y := by
  unfold avg
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ closedBall x r
  · simp only [cut,indicator_of_mem hz]
  have a : y-z ∉ ball 0 ε := fun a => hz (sub (ball_subset_closedBall
    (mem_ball.mpr (by simpa [dist_eq_norm,norm_sub_rev] using a))))
  simp only [bumpOff h _ a,mul_zero]

/-- The set `U_ε`. -/
def inner (U : Set (E n)) (ε : ℝ) := {x | closedBall x ε ⊆ U}

lemma innerNear (op : IsOpen U) (h : 0 < ε) (hx : x ∈ inner U ε) :
    ∃ η > 0, closedBall x (ε+η) ⊆ U := by
  obtain ⟨η,pη,sub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op hx
  rw [cthickening_closedBall pη.le h.le,add_comm] at sub
  exact ⟨η,pη,sub⟩

lemma ballIn {y : E n} {r s : ℝ} (h : dist y x ≤ s) : closedBall y r ⊆ closedBall x (r+s) :=
  closedBall_subset_closedBall' (by linarith)

lemma innerOpen (op : IsOpen U) (h : 0 < ε) : IsOpen (inner U ε) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨η,pη,sub⟩ := innerNear op h hx
  filter_upwards [ball_mem_nhds x pη] with y hy
  exact (ballIn (le_of_lt hy)).trans sub

/-- ana.pde.weyl-lemma.proof, Step 1. The reflected and shifted kernel is a test function. -/
lemma kernelTest (h : 0 < ε) (hx : x ∈ inner U ε) :
    Test U (fun z => bump ε (x + (-1:ℝ) • z)) := by
  have sup : tsupport (fun z => bump ε (x + (-1:ℝ) • z)) ⊆ closedBall x ε := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have a : x + (-1:ℝ) • z ∈ ball 0 ε := Classical.byContradiction fun a => hz (bumpOff h _ a)
    apply ball_subset_closedBall
    simpa [dist_eq_norm,norm_sub_rev,← sub_eq_add_neg] using a
  exact ⟨(bumpSmooth ε).comp (by fun_prop),(isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) sup,sup.trans hx⟩

/-- ana.pde.weyl-lemma.proof, Step 1. The averages are harmonic in `U_ε`. -/
theorem avgHarm (op : IsOpen U) (int : ∀ K ⊆ U, IsCompact K → IntegrableOn u K)
    (weak : Weak U u) (h : 0 < ε) : Harm (inner U ε) (avg ε u) := by
  apply harmLocal
  intro x hx
  obtain ⟨η,pη,sub⟩ := innerNear op h hx
  let g := cut u x (ε+η)
  have lg : LocallyIntegrable g := (cutInt int sub).locallyIntegrable
  have sm : ContDiff ℝ (↑(⊤ : ℕ∞)) (conv g (bump ε)) :=
    (bumpCompact h).contDiff_convolution_right _ lg (bumpSmooth ε)
  have eq : avg ε u =ᶠ[𝓝 x] fun y => (mass n ε)⁻¹ * conv g (bump ε) y := by
    filter_upwards [ball_mem_nhds x pη] with y hy
    rw [← avgCut h (ballIn (le_of_lt hy)),avgConv,div_eq_inv_mul]
  refine ⟨_,eq,contDiffAt_const.mul (sm.of_le (by simp)).contDiffAt,?_⟩
  simp_rw [dConst,← Finset.mul_sum]
  rw [lapConv lg (bumpCompact h) (bumpSmooth ε)]
  refine mul_eq_zero_of_right _ (Eq.trans ?_ (weak _ (kernelTest h hx)))
  rw [← integral_indicator op.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  have lap (i : Fin n) : D (D (fun z => bump ε (x + (-1:ℝ) • z)) i) i z =
      D (D (bump ε) i) i (x-z) := by
    rw [ddAffine]
    simp [sub_eq_add_neg]
  by_cases hz : z ∈ closedBall x (ε+η)
  · rw [indicator_of_mem (sub hz)]
    simp only [g,cut,indicator_of_mem hz,lap]
  have off (i : Fin n) : D (D (bump (n := n) ε) i) i (x-z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro a
    have b := bumpSupport h ((tsupport_fderiv_apply_subset ℝ _).trans
      (tsupport_fderiv_apply_subset ℝ _) a)
    apply hz
    have b' : dist z x ≤ ε := by simpa [dist_eq_norm,norm_sub_rev] using b
    exact mem_closedBall.mpr (b'.trans (by linarith))
  by_cases hU : z ∈ U
  · simp only [indicator_of_mem hU,lap,off,Finset.sum_const_zero,mul_zero]
  simp [indicator_of_notMem hU,g,cut,indicator_of_notMem hz]

/-! ### Step 2 -/

variable [Nonempty (Fin n)]

/-- Averaging a second time does not change the value. -/
lemma again (op : IsOpen U) (int : ∀ K ⊆ U, IsCompact K → IntegrableOn u K)
    (weak : Weak U u) (h : 0 < ε) (k : 0 < δ) (hx : x ∈ inner U (ε+δ)) :
    conv (conv (cut u x (ε+δ)) (bump ε)) (bump δ) x =
      avg ε u x * mass n ε * mass n δ := by
  let g := cut u x (ε+δ)
  have eq {y : E n} (hy : y ∈ closedBall x δ) : conv g (bump ε) y = avg ε u y * mass n ε := by
    rw [← avgCut h (ballIn (mem_closedBall.mp hy)),avgConv,div_mul_cancel₀ _ (massPos h).ne']
  have cont : Continuous (conv g (bump ε)) :=
    (bumpCompact h).continuous_convolution_right _ (cutInt int hx).locallyIntegrable
      (bumpSmooth ε).continuous
  have harm := avgHarm op int weak h
  have sub : closedBall x δ ⊆ inner U ε := fun y hy => (ballIn (mem_closedBall.mp hy)).trans hx
  change conv (conv g (bump ε)) (bump δ) x = _
  refine (smoothMean cont k fun t pt st => ?_).trans
    (by rw [eq (mem_closedBall_self k.le)]; rfl)
  have i := closedBall_subset_closedBall (x := x) st.le
  rw [setIntegral_congr_fun measurableSet_ball fun y hy => eq (i (ball_subset_closedBall hy)),
    integral_mul_const,(means (innerOpen op h) harm pt (i.trans sub)).1,
    eq (mem_closedBall_self k.le)]
  ring

omit [Nonempty (Fin n)] in
/-- Fubini's theorem and the evenness of the kernel exchange the two radii. -/
lemma exchange (ig : Integrable g) (h : 0 < ε) (k : 0 < δ) (x : E n) :
    conv (conv g (bump ε)) (bump δ) x = conv (conv g (bump δ)) (bump ε) x := by
  have lg := ig.locallyIntegrable
  have assoc {ε δ : ℝ} (h : 0 < ε) (k : 0 < δ) :
      conv (conv g (bump ε)) (bump δ) x = conv g (conv (bump ε) (bump δ)) x := by
    have cn (ε : ℝ) : Continuous (fun z : E n => ‖bump ε z‖) := (bumpSmooth ε).continuous.norm
    apply convolution_assoc _ _ _ _ (fun a b c => mul_assoc a b c)
      lg.aestronglyMeasurable (bumpSmooth ε).continuous.aestronglyMeasurable
      (bumpSmooth δ).continuous.aestronglyMeasurable
    · exact Eventually.of_forall ((bumpCompact h).convolutionExists_right _ lg
        (bumpSmooth ε).continuous)
    · exact Eventually.of_forall ((bumpCompact k).norm.convolutionExists_right _
        (cn ε).locallyIntegrable (cn δ))
    · exact ((bumpCompact h).norm.convolution _ (bumpCompact k).norm).convolutionExists_right _
        ig.norm.locallyIntegrable ((bumpCompact k).norm.continuous_convolution_right _
          (cn ε).locallyIntegrable (cn δ)) x
  rw [assoc h k,assoc k h]
  congr 1
  exact convolution_symm _ (by ext; simp)

/-- ana.pde.weyl-lemma.proof, Step 2. The averages do not depend on the radius. -/
theorem same (op : IsOpen U) (int : ∀ K ⊆ U, IsCompact K → IntegrableOn u K)
    (weak : Weak U u) (h : 0 < ε) (k : 0 < δ) (hx : x ∈ inner U (ε+δ)) :
    avg ε u x = avg δ u x := by
  have a := again op int weak h k hx
  have b := again op int weak k h (by rwa [add_comm])
  rw [exchange (cutInt int hx) h k,add_comm ε δ,b] at a
  apply mul_right_cancel₀ (mul_pos (massPos (n := n) h) (massPos (n := n) k)).ne'
  linarith

/-! ### Step 3 -/

omit [Nonempty (Fin n)] in
/-- The Lebesgue points of an integrable function. -/
lemma limitAt (lg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun ε => avg ε g x) (𝓝[>] 0) (𝓝 (g x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume lg 1] with x hx
  have l := hx (l := 𝓝[>] (0:ℝ)) (fun _ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_closedBall_self (by simpa using le_of_lt ht))
  let c := volume.real (closedBall (0:E n) 1) / mass n 1
  have l' := l.const_mul c
  rw [mul_zero] at l'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l'
  filter_upwards [self_mem_nhdsWithin] with ε pe
  have h : 0 < ε := pe
  let μ := volume.restrict (closedBall x ε)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using measure_closedBall_lt_top⟩
  have full (f : E n → ℝ) : ∫ z, f z * bump ε (x-z) = ∫ z, f z * bump ε (x-z) ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [bumpOff h _ fun a => hz (ball_subset_closedBall
      (mem_ball.mpr (by simpa [dist_eq_norm,norm_sub_rev] using a))),mul_zero]
  have ck : Continuous (fun z : E n => bump ε (x-z)) :=
    (bumpSmooth ε).continuous.comp (by fun_prop)
  have one : ∫ z, bump ε (x-z) ∂μ = mass n ε := by
    have a := full (fun _ => 1)
    simp only [one_mul] at a
    rw [← a]
    exact integral_sub_left_eq_self (bump ε) volume x
  have b := errorBound (μ := μ) (lg.integrableOn_isCompact (isCompact_closedBall x ε))
    (ck.continuousOn.integrableOn_compact (isCompact_closedBall x ε))
    (Eventually.of_forall fun z => bumpLe ε (x-z)) (g x)
  rw [one,← full,one_mul] at b
  have m := massPos (n := n) h
  have vol : volume.real (closedBall x ε) = ε^n * volume.real (closedBall (0:E n) 1) := by
    simpa using Measure.addHaar_real_closedBall' (volume : Measure (E n)) x h.le
  have pv : 0 < volume.real (closedBall (0:E n) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne
  have e1 : avg ε g x - g x = ((∫ z, g z * bump ε (x-z)) - g x * mass n ε) / mass n ε := by
    unfold avg
    field_simp
  rw [e1,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg m.le,div_le_iff₀ m]
  refine b.trans (le_of_eq ?_)
  rw [setAverage_eq,id,vol,massScale h,smul_eq_mul]
  have p1 := (massPos (n := n) one_pos).ne'
  have pe := (pow_pos h n).ne'
  simp only [c,Real.norm_eq_abs]
  field_simp
  rfl

open Classical in
/-- The common value of the averages with small radii. -/
def limit (U : Set (E n)) (u : E n → ℝ) (x : E n) :=
  if h : ∃ ε > 0, x ∈ inner U (2*ε) then avg h.choose u x else 0

lemma limitEq (op : IsOpen U) (int : ∀ K ⊆ U, IsCompact K → IntegrableOn u K)
    (weak : Weak U u) (h : 0 < ε) (hx : x ∈ inner U (2*ε)) : limit U u x = avg ε u x := by
  have ex : ∃ ε > 0, x ∈ inner U (2*ε) := ⟨ε,h,hx⟩
  rw [limit,dite_eq_left ex]
  obtain ⟨p,q⟩ := ex.choose_spec
  apply same op int weak p h
  rcases le_total ex.choose ε with a|a
  · exact (closedBall_subset_closedBall (by linarith)).trans hx
  exact (closedBall_subset_closedBall (by linarith)).trans q

omit [Nonempty (Fin n)] in
/-- ana.pde.weyl-lemma.proof. Weyl's lemma for a function that is integrable over
each compact subset of `U`. -/
theorem weyl (hn : 1 ≤ n) (op : IsOpen U)
    (int : ∀ K ⊆ U, IsCompact K → IntegrableOn u K)
    (weak : ∀ φ : E n → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, u z * ∑ i, D (D φ i) i z = 0) :
    ∃ h : E n → ℝ, Harm U h ∧ ∀ᵐ x ∂volume.restrict U, u x = h x := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have weak : Weak U u := fun φ t => weak φ t.1 t.2.1 t.2.2
  have room (x) (hx : x ∈ U) : ∃ ε > 0, x ∈ inner U (2*ε) := by
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
    exact ⟨r/2,half_pos hr,by rwa [show 2*(r/2) = r by ring]⟩
  refine ⟨limit U u,harmLocal fun x hx => ?_,?_⟩
  · obtain ⟨ε,h,hε⟩ := room x hx
    have l : inner U (2*ε) ⊆ inner U ε := fun _ a =>
      (closedBall_subset_closedBall (by linarith)).trans a
    refine ⟨avg ε u,?_,avgHarm op int weak h x (l hε)⟩
    filter_upwards [(innerOpen op (by positivity)).mem_nhds hε] with y hy
    exact limitEq op int weak h hy
  rw [ae_restrict_iff' op.measurableSet,ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  have xU : x ∈ U := by
    by_contra a
    exact hx fun b => (a b).elim
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds xU)
  have ae := limitAt (cutInt int sub).locallyIntegrable
  refine ⟨_,inter_mem_nhdsWithin _ (ball_mem_nhds x hr),measure_mono_null ?_ (ae_iff.mp ae)⟩
  intro y ⟨hy,hb⟩ lim
  apply hy
  intro yU
  have cy : cut u x r y = u y := indicator_of_mem (ball_subset_closedBall hb) u
  rw [cy] at lim
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  obtain ⟨ε,h,hε⟩ := room y yU
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr (mem_ball.mp hb)))] with t pt st rt
  have rt : t < r - dist y x := rt
  have st : t < ε := st
  rw [avgCut pt (closedBall_subset_closedBall' (by linarith))]
  exact limitEq op int weak pt ((closedBall_subset_closedBall (by linarith)).trans hε)

end Arche.Lessons.Pde.WeylLemma
