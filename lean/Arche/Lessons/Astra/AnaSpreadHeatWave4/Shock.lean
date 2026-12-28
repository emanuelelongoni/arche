import Arche.Lessons.ConservationLaws.Pulse
open Set Filter Topology MeasureTheory Arche.Lessons.ConservationLaws

namespace Arche.Lessons.Astra.AnaSpreadHeatWave4.Shock
noncomputable section

def line (t : ℝ) := (1+t)/2
def U (p : ℝ × ℝ) : ℝ := if p.1 < line p.2 then 1 else 0
def slope (p : ℝ × ℝ) : ℝ := (1-p.1)/(1-p.2)
def V (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 then (if p.1 ≤ p.2 then 1 else if p.1 < 1 then slope p else 0) else U p
def f (x : ℝ) := U (x,0)
def g (x : ℝ) := V (x,0)

def A : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < 1 ∧ p.1 < 1}
def B : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < 1 ∧ p.2 < p.1}

def Valid (u : ℝ × ℝ → ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  ∀ k φ, Test O φ → (∀ p, 0 ≤ φ p) →
    0 ≤ pair Upper (fun p => |u p - k|) (fun p => q burgers (u p) k) φ

def Trace (u : ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop :=
  ∃ N : Set ℝ, volume N = 0 ∧ ∀ R > 0,
    Tendsto (fun t => ∫ x in -R..R, |u (x, t) - u₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0)
private lemma clamp_formula (x t : ℝ) (ht : t < 1) :
    V (x,t) = min 1 (max 0 ((1-x)/(1-t))) := by
  simp only [V, slope, ite_eq_left ht]
  have hp : 0 < 1-t := by linarith
  split_ifs with h k
  · exact (min_eq_left (le_max_of_le_right ((one_le_div hp).mpr (by linarith)))).symm
  · rw [max_eq_right (div_nonneg (by linarith) hp.le),
      min_eq_right ((div_le_one hp).mpr (by linarith))]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le),
      min_eq_right zero_le_one]

lemma contPlane : ContinuousOn V {p | p.2 < 1} := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => min 1 (max 0 ((1-p.1)/(1-p.2)))) {p | p.2 < 1} := by
    fun_prop (disch := intro p hp; exact sub_ne_zero.mpr (ne_of_gt hp))
  exact hc.congr fun p hp => clamp_formula _ _ hp

lemma contV {t : ℝ} (ht : t < 1) : Continuous fun x => V (x,t) :=
  contPlane.comp_continuous (by fun_prop : Continuous fun x => (x,t)) (fun _ => ht)

lemma measU : Measurable U := by
  unfold U line
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    measurable_const measurable_const

lemma measV : Measurable V := by
  unfold V
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measU
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const ?_
  unfold slope
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    (by fun_prop) measurable_const

lemma boundU (p : ℝ × ℝ) : U p ∈ Icc (0:ℝ) 1 := by
  unfold U; split <;> simp

lemma boundV (p : ℝ × ℝ) : V p ∈ Icc (0:ℝ) 1 := by
  by_cases ht : p.2 < 1
  · rw [show V p = _ from clamp_formula p.1 p.2 ht]
    exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  simp only [V, ite_eq_right ht]
  exact boundU p

lemma traceU : Trace U f := by
  apply initial_mean (B := 1) (c := 1/2)
  · intro t ht x
    unfold f U
    split_ifs <;> norm_num
  intro t ht
  refine ⟨Icc (line 0) (line t), measurableSet_Icc, ?_, ?_⟩
  · rw [Real.volume_Icc, show line t - line 0 = 1/2*t by unfold line; ring]
  intro x hx
  simp only [mem_Icc, line] at hx
  change (if x < (1+t)/2 then (1 : ℝ) else 0) = (if x < (1+0)/2 then 1 else 0)
  split_ifs <;> first | rfl | exfalso; apply hx; constructor <;> linarith

lemma traceV : Trace V g := by
  refine ⟨∅,measure_empty,fun R _ => ?_⟩
  rw [sdiff_empty]
  have lim : Tendsto (fun t => ∫ x in -R..R, |V (x,t) - g x|) (𝓝[>] 0)
      (𝓝 (∫ _x in -R..R, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 : ℝ)) (Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ?_) intervalIntegrable_const ?_
    · have m (s : ℝ) : Measurable fun x => V (x,s) :=
        measV.comp (by fun_prop : Measurable fun x : ℝ => (x,s))
      simpa only [Real.norm_eq_abs, Pi.sub_apply, g] using ((m t).sub (m 0)).norm.aestronglyMeasurable (μ := volume.restrict (uIoc (-R) R))
    · filter_upwards with x _
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have h := boundV (x,t)
      have k := boundV (x,0)
      unfold g
      constructor <;> linarith [h.1,h.2,k.1,k.2]
    · filter_upwards with x _
      have hc : ContinuousAt V (x,0) := contPlane.continuousAt
        ((isOpen_lt continuous_snd continuous_const).mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
      have z : Tendsto (fun t : ℝ => V (x,t)) (𝓝[>] 0) (𝓝 (g x)) :=
        hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
      simpa using (z.sub (tendsto_const_nhds (x := g x))).abs
  simpa using lim

private def flipXT (p : ℝ × ℝ) : ℝ × ℝ := ((1,1) : ℝ × ℝ) - p

private lemma reflected {g : ℝ × ℝ → ℝ} (hg : Piece g g Upper)
    {p : ℝ × ℝ} (hp : p.2 < 1) :
    ContDiffAt ℝ 1 (g ∘ flipXT) p ∧
    dt (g ∘ flipXT) p + dx (fun q => burgers (g (flipXT q))) p = 0 := by
  have h : flipXT p ∈ Upper := sub_pos.mpr hp
  have sm := hg.smooth _ h
  refine ⟨sm.comp p (show ContDiffAt ℝ 1 flipXT p by unfold flipXT; fun_prop), ?_⟩
  have d : HasFDerivAt flipXT (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).const_sub (1,1)
  have d₁ := (sm.differentiableAt one_ne_zero).hasFDerivAt.comp p d
  have d₂ := (((burgers_smooth.contDiffAt.comp (flipXT p) sm).differentiableAt
    one_ne_zero).hasFDerivAt.comp p d)
  change dt (g ∘ flipXT) p + dx ((burgers ∘ g) ∘ flipXT) p = 0
  rw [dt, dx, d₁.fderiv, d₂.fderiv]
  simpa [dt, dx, ContinuousLinearMap.comp_apply, Function.comp_def, add_comm]
    using congrArg Neg.neg (hg.pde _ h)

private lemma side {g u : ℝ × ℝ → ℝ} (hg : Piece g g Upper)
    {W : Set (ℝ × ℝ)} (hw : IsOpen W) (ht : ∀ p ∈ W, p.2 < 1)
    (he : ∀ p ∈ W, u p = g (flipXT p)) :
    ContDiffOn ℝ 1 u W ∧
    (∀ p : ℝ × ℝ, p.2 < 1 → Tendsto u (𝓝[W] p) (𝓝 (g (flipXT p)))) ∧
    (∀ p ∈ W, dt u p + dx (fun q => burgers (u q)) p = 0) := by
  refine ⟨(show ContDiffOn ℝ 1 (g ∘ flipXT) W from fun p hp =>
    (reflected hg (ht p hp)).1.contDiffWithinAt).congr (fun p hp => he p hp), ?_, ?_⟩
  · intro p hp
    have hh : Tendsto (g ∘ flipXT) (𝓝[W] p) (𝓝 (g (flipXT p))) :=
      (reflected hg hp).1.continuousAt.mono_left nhdsWithin_le_nhds
    exact hh.congr' (eventually_nhdsWithin_of_forall fun z hz => (he z hz).symm)
  · intro p hp
    have eq : u =ᶠ[𝓝 p] g ∘ flipXT := by filter_upwards [hw.mem_nhds hp] with z hz using he z hz
    have eq' : (fun q => burgers (u q)) =ᶠ[𝓝 p] fun q => burgers (g (flipXT q)) :=
      eq.fun_comp burgers
    rw [dt, dx, eq.fderiv_eq, eq'.fderiv_eq]
    exact (reflected hg (ht p hp)).2

private lemma seam {W : Set (ℝ × ℝ)} {s : ℝ → ℝ} {l r : ℝ × ℝ → ℝ}
    (hw : IsOpen W) (ht : ∀ p ∈ W, p.2 ∈ Ioo (0:ℝ) 1)
    (hs : ContDiffOn ℝ 1 s (Ioo 0 1)) (hc : ∀ t ∈ Ioo (0:ℝ) 1, (s t,t) ∈ W)
    (hl : Piece l l Upper) (hr : Piece r r Upper)
    (el : ∀ p ∈ leftOf s W, V p = l (flipXT p))
    (er : ∀ p ∈ rightOf s W, V p = r (flipXT p))
    (join : ∀ t ∈ Ioo (0:ℝ) 1, r (flipXT (s t,t)) = l (flipXT (s t,t))) :
    Valid V W := by
  obtain ⟨cl, ll, pl⟩ := side hl (isOpen_leftOf hs.continuousOn hw ht)
    (fun p hp => (ht p hp.1).2) el
  obtain ⟨cr, lr, pr⟩ := side hr (isOpen_rightOf hs.continuousOn hw ht)
    (fun p hp => (ht p hp.1).2) er
  intro k φ hφ h0
  have hu : W ⊆ Upper := fun p hp => (ht p hp).1
  rw [pair_restrict isOpen_Upper.measurableSet hu hφ]
  refine ((EntropyJump.entropy_jump (um := fun t => l (flipXT (s t,t)))
    (up := fun t => r (flipXT (s t,t))) burgers_smooth isOpen_Ioo hs hw ht hc cl cr
    (fun t h => ll _ h.2) (fun t h => lr _ h.2) ?_ ?_).2 Pulse.burgers_convex).mpr
    (fun t h => (join t h).le) k φ hφ h0
  · exact fun p hp => hp.elim (pl p) (pr p)
  · intro t h
    simp only [join t h, sub_self, mul_zero]

private lemma fanPiece : Piece fan fan Upper := Piece.fan isOpen_Upper le_rfl (fun _ _ => rfl)

private lemma constPiece (c : ℝ) : Piece (fun _ => c) (fun _ => c) Upper :=
  Piece.const isOpen_Upper le_rfl (fun _ _ => rfl)

lemma earlyA : Valid V A := by
  have ha : IsOpen A := isOpen_Upper.inter ((isOpen_lt continuous_snd continuous_const).inter
    (isOpen_lt continuous_fst continuous_const))
  refine seam (s := fun t => t) ha (fun p h => ⟨h.1, h.2.1⟩) contDiffOn_id
    (fun t h => ⟨h.1, h.2, h.2⟩) (constPiece 1) fanPiece ?_ ?_ ?_
  · intro p h
    have hx : p.1 < p.2 := h.2
    simp [V, h.1.2.1, hx.le]
  · intro p h
    have hx : p.2 < p.1 := h.2
    rw [V, ite_eq_left h.1.2.1, ite_eq_right hx.not_ge, ite_eq_left h.1.2.2]
    rfl
  · intro t h
    exact div_self (sub_ne_zero.mpr h.2.ne')

lemma earlyB : Valid V B := by
  have hb : IsOpen B := isOpen_Upper.inter ((isOpen_lt continuous_snd continuous_const).inter
    (isOpen_lt continuous_snd continuous_fst))
  refine seam (s := fun _ => 1) hb (fun p h => ⟨h.1, h.2.1⟩) contDiffOn_const
    (fun t h => ⟨h.1, h.2, h.2⟩) fanPiece (constPiece 0) ?_ ?_ ?_
  · intro p h
    have hx : p.1 < 1 := h.2
    rw [V, ite_eq_left h.1.2.1, ite_eq_right h.1.2.2.not_ge, ite_eq_left hx]
    rfl
  · intro p h
    have hx : 1 < p.1 := h.2
    simp [V, h.1.2.1, h.1.2.2.not_ge, hx.not_gt]
  · intro t h
    change 0 = (1-1:ℝ)/(1-t)
    simp


/-- One downward jump or two equal constant pieces. -/
lemma constants {u : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} {I : Set ℝ} {s : ℝ → ℝ} {a b : ℝ}
    (hO : IsOpen O) (hU : O ⊆ Upper) (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I)
    (hOI : ∀ p ∈ O, p.2 ∈ I) (hcu : ∀ t ∈ I, (s t,t) ∈ O)
    (hl : ∀ p ∈ leftOf s O, u p = a) (hr : ∀ p ∈ rightOf s O, u p = b)
    (speed : ∀ t ∈ I, deriv s t * (b-a) = burgers b - burgers a) (down : b ≤ a) :
    Valid u O := by
  intro k φ hφ h0
  have L := Piece.const (isOpen_leftOf hs.continuousOn hO hOI) (leftOf_subset.trans hU) hl
  have R := Piece.const (isOpen_rightOf hs.continuousOn hO hOI) (rightOf_subset.trans hU) hr
  rw [pair_restrict isOpen_Upper.measurableSet hU hφ]
  exact ((EntropyJump.entropy_jump (um := fun _ => a) (up := fun _ => b)
    burgers_smooth hI hs hO hOI hcu L.contDiffOn R.contDiffOn
    (fun t ht => L.limit (hU (hcu t ht)) rfl) (fun t ht => R.limit (hU (hcu t ht)) rfl)
    (fun p h => h.elim (L.equation p) (R.equation p)) speed).2
    Pulse.burgers_convex).mpr (fun _ _ => down) k φ hφ h0

lemma moves (t : ℝ) : HasDerivAt line (1/2) t := by
  exact ((hasDerivAt_id' t).const_add 1).div_const 2

lemma validU : Valid U Upper := by
  refine constants (s := line) (a := 1) (b := 0) (I := Ioi 0)
    isOpen_Upper Subset.rfl isOpen_Ioi (by unfold line; fun_prop)
    (fun _ h => h) (fun _ h => h) (fun _ h => ite_eq_left h.2)
    (fun _ h => ite_eq_right (not_lt.mpr h.2.le)) ?_ zero_le_one
  intro t _
  rw [(moves t).deriv]
  norm_num [burgers]

def D : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 < p.2 ∧ p.1 < 1}
def E : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 < p.1 ∧ line p.2 < p.1}
def C : Set (ℝ × ℝ) := {p | 1 < p.2}
def regions : Fin 5 → Set (ℝ × ℝ) := ![A,B,C,D,E]

lemma openRegions (i : Fin 5) : IsOpen (regions i) := by
  have a : IsOpen {p : ℝ × ℝ | p.2 < 1} := isOpen_lt continuous_snd continuous_const
  have b : IsOpen {p : ℝ × ℝ | p.1 < 1} := isOpen_lt continuous_fst continuous_const
  fin_cases i
  exacts [isOpen_Upper.inter (a.inter b), isOpen_Upper.inter (a.inter Pulse.o_diag'),
    isOpen_lt continuous_const continuous_snd, isOpen_Upper.inter (Pulse.o_diag.inter b),
    isOpen_Upper.inter ((isOpen_lt (continuous_const (y := (1:ℝ))) continuous_fst).inter
      (isOpen_lt (show Continuous (fun p : ℝ × ℝ => line p.2) by unfold line; fun_prop) continuous_fst))]

lemma coverRegions : Upper \ {((1:ℝ),(1:ℝ))} ⊆ ⋃ i, regions i := by
  rintro ⟨x,t⟩ ⟨ht,hne⟩
  have ht : 0 < t := ht
  refine mem_iUnion.mpr ?_
  rcases lt_trichotomy t 1 with h|h|h
  · by_cases hx : x < 1
    · exact ⟨0,ht,h,hx⟩
    · exact ⟨1,ht,h,show t < x by linarith⟩
  · subst t
    rcases lt_trichotomy x 1 with hx|hx|hx
    · exact ⟨3,ht,hx,hx⟩
    · exact absurd (by rw [hx]; rfl) hne
    · exact ⟨4,ht,hx,show line 1 < x by unfold line; linarith⟩
  · exact ⟨2,h⟩

lemma lateC : Valid V C := by
  intro k φ hφ h0
  have hc : C ⊆ Upper := fun p h => zero_lt_one.trans (show 1 < p.2 from h)
  have ho : IsOpen C := openRegions 2
  rw [pair_restrict isOpen_Upper.measurableSet hc hφ]
  have h := validU k φ (hφ.mono hc) h0
  rw [pair_restrict isOpen_Upper.measurableSet hc hφ] at h
  refine h.trans_eq ?_
  apply setIntegral_congr_fun ho.measurableSet
  intro p hp
  simp only [show V p = U p from ite_eq_right (not_lt.mpr (show 1 < p.2 from hp).le)]

lemma constD : Valid V D := by
  have h (p) (hp : p ∈ D) : V p = 1 := by
    have a := hp.2.1
    have b := hp.2.2
    unfold V U line
    split_ifs <;> first | rfl | linarith
  refine constants (s := fun _ => 0) (a := 1) (b := 1) (I := Ioi 0)
    (openRegions 3) (fun _ h => h.1) isOpen_Ioi contDiffOn_const
    (fun _ h => h.1) (fun _ h => ⟨h,h,zero_lt_one⟩) (fun p hp => h p hp.1)
    (fun p hp => h p hp.1) (by simp) le_rfl

lemma constE : Valid V E := by
  have h (p) (hp : p ∈ E) : V p = 0 := by
    have a := hp.2.1
    have b := hp.2.2
    unfold line at b
    unfold V U line
    split_ifs <;> first | rfl | linarith
  refine constants (s := fun t => 2+t) (a := 0) (b := 0) (I := Ioi 0)
    (openRegions 4) (fun _ h => h.1) isOpen_Ioi (by fun_prop)
    (fun _ h => h.1) ?_ (fun p hp => h p hp.1)
    (fun p hp => h p hp.1) (by simp) le_rfl
  intro t ht
  have ht : 0 < t := ht
  exact ⟨ht,show 1 < 2+t by linarith,show line t < 2+t by unfold line; linarith⟩

lemma absV (p : ℝ × ℝ) : |V p| ≤ 1 := by rw [abs_of_nonneg (boundV p).1]; exact (boundV p).2
/-- The distance to `k` and its flux are bounded. -/
lemma wave_bound (k : ℝ) : ∃ C, (∀ p ∈ Upper, |(|V p - k|)| ≤ C) ∧
    ∀ p ∈ Upper, |q burgers (V p) k| ≤ C := by
  have c : Continuous fun a => q burgers a k :=
    (q_continuous burgers_smooth.continuous).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max (1 + |k|) C, fun p _ => ?_, fun p _ => (hC (V p) (boundV p)).trans (le_max_right _ _)⟩
  rw [abs_abs]
  exact ((abs_sub _ _).trans (add_le_add (absV p) le_rfl)).trans (le_max_left _ _)

lemma wave_flux_measurable (k : ℝ) : Measurable fun p => q burgers (V p) k := by
  have c : Continuous fun a => q burgers a k :=
    (q_continuous burgers_smooth.continuous).comp (continuous_id.prodMk continuous_const)
  exact c.measurable.comp measV

/-- The distance to `k` and its flux pair with the test functions. -/
lemma wave_pairs (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test univ φ) :
    IntegrableOn (fun p => |V p - k| * dt φ p + q burgers (V p) k * dx φ p) Upper := by
  obtain ⟨C, bU, bF⟩ := wave_bound k
  obtain ⟨i1, i2⟩ := pair_integrable isOpen_Upper.measurableSet
    (measV.sub_const k).norm.aestronglyMeasurable (wave_flux_measurable k).aestronglyMeasurable bU bF hφ
  exact i1.add i2


lemma localV (i : Fin 5) : Valid V (regions i) := by
  fin_cases i
  exacts [earlyA,earlyB,lateC,constD,constE]

/-- A test function whose support does not contain `(1,1)` is a finite sum of functions, each of which belongs
to one of the five sets. -/
lemma wave_away (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test (Upper \ {((1:ℝ), (1:ℝ))}) φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |V p - k|) (fun p => q burgers (V p) k) φ := by
  rw [pair_restrict isOpen_Upper.measurableSet sdiff_subset hφ]
  refine local_global openRegions coverRegions (fun φ hφ => (wave_pairs k hφ).mono_set sdiff_subset)
    (fun i φ hφ h0 => ?_) hφ h0
  rw [← pair_restrict isOpen_Upper.measurableSet sdiff_subset (hφ.mono inter_subset_right)]
  exact localV i k _ (hφ.mono inter_subset_left) h0

/-- The inequality for all test functions. -/
theorem wave_ineq (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test Upper φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |V p - k|) (fun p => q burgers (V p) k) φ := by
  obtain ⟨C, bU, bF⟩ := wave_bound k
  exact Pulse.remove_point (measV.sub_const k).norm (wave_flux_measurable k) bU bF ((1:ℝ), (1:ℝ))
    (fun φ hφ h0 => wave_away k hφ h0) hφ h0


lemma absU (p : ℝ × ℝ) : |U p| ≤ 1 := by rw [abs_of_nonneg (boundU p).1]; exact (boundU p).2

lemma uniqueSol {u : ℝ × ℝ → ℝ} (meas : Measurable u)
    (bd : ∀ p, |u p| ≤ 1) (hv : Valid u Upper) (ht : Trace u (fun x => u (x,0))) :
    IsEntropySolution burgers (fun x => u (x,0)) u ∧
      ∀ w, IsEntropySolution burgers (fun x => u (x,0)) w → w =ᵐ[volume.restrict Upper] u := by
  have h : IsEntropySolution burgers (fun x => u (x,0)) u :=
    ⟨meas, ⟨1,fun p _ => bd p⟩, hv, ht⟩
  exact ⟨h, fun _ hw => Kruzhkov.unique burgers_smooth
    (meas.comp (by fun_prop : Measurable fun x : ℝ => (x,(0:ℝ)))) ⟨1,fun x => bd (x,0)⟩ hw h⟩

def Arrives (u : ℝ × ℝ → ℝ) (a y T : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → t < T → u (y+t*a,t) = a) ∧ y+T*a = line T

lemma firstPath (y : ℝ) : Arrives U (f y) y |2*y-1| := by
  unfold Arrives f U line
  simp only
  split_ifs with hy
  · rw [abs_of_neg (by linarith : 2*y-1 < 0)]
    refine ⟨fun t _ ht => ite_eq_left (by linarith), by ring⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2*y-1)]
    refine ⟨fun t _ ht => ite_eq_right (by linarith), by ring⟩

lemma rampPath {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) (_ht : 0 ≤ t) (h : t < 1) :
    V (y+t*(1-y),t) = 1-y := by
  rw [clamp_formula _ _ h]
  have eq : (1-(y+t*(1-y)))/(1-t) = 1-y := by
    apply (div_eq_iff (by linarith : 1-t ≠ 0)).mpr
    ring
  rw [eq, max_eq_right (by linarith [hy.2]), min_eq_right (by linarith [hy.1])]

lemma secondPath (y : ℝ) : Arrives V (g y) y (max 1 |2*y-1|) := by
  rcases lt_or_ge y 0 with h|h
  · have gy : g y = 1 := by simp [g,V,h.le]
    rw [gy, abs_of_neg (by linarith : 2*y-1 < 0), max_eq_right (by linarith)]
    unfold Arrives V U line
    refine ⟨fun t ht hs => ?_, by ring⟩
    simp only
    split_ifs <;> first | rfl | linarith
  rcases le_or_gt y 1 with k|k
  · have gy : g y = 1-y := by simpa [g] using rampPath (y := y) ⟨h,k⟩ 0 le_rfl zero_lt_one
    rw [gy, max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    exact ⟨rampPath ⟨h,k⟩, by unfold line; ring⟩
  · have gy : g y = 0 := by simp [g,V,not_le.mpr (by linarith : 0 < y),k.not_gt]
    rw [gy, abs_of_pos (by linarith : 0 < 2*y-1), max_eq_right (by linarith)]
    unfold Arrives V U line
    refine ⟨fun t ht hs => ?_, by ring⟩
    simp only
    split_ifs <;> first | rfl | linarith

/-- Choose the right-hand value on the jump for both representatives.
Uniqueness concerns space-time almost-everywhere equality. -/
theorem certificate :
    IsEntropySolution burgers f U ∧
    (∀ w, IsEntropySolution burgers f w → w =ᵐ[volume.restrict Upper] U) ∧
    IsEntropySolution burgers g V ∧
    (∀ w, IsEntropySolution burgers g w → w =ᵐ[volume.restrict Upper] V) ∧
    ContinuousOn V {p | p.2 < 1} ∧
    (∀ x, x ≤ 0 → g x = 1) ∧ (∀ x ∈ Icc (0:ℝ) 1, g x = 1-x) ∧
    (∀ x, 1 ≤ x → g x = 0) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 → ∃ x, U (x,t) ≠ V (x,t)) ∧
    (∀ t : ℝ, 1 ≤ t → 1+(t-1)/2 = line t ∧ ∀ x, x ≠ line t → U (x,t) = V (x,t)) ∧
    (∀ t, HasDerivAt line (1/2) t) ∧
    (∀ y, Arrives U (f y) y |2*y-1|) ∧
    (∀ y, Arrives V (g y) y (max 1 |2*y-1|)) ∧
    (∀ y ∈ Ioo (0:ℝ) 1, Arrives V (1-y) y 1) ∧
    (∀ t s : ℝ, t < s → line t + (s-t)*0 < line s ∧ line s < line t + (s-t)*1) := by
  obtain ⟨hu, hu'⟩ := uniqueSol measU absU validU traceU
  obtain ⟨hv, hv'⟩ := uniqueSol measV absV (fun k _ => wave_ineq k) traceV
  refine ⟨hu,hu',hv,hv',contPlane,?_,?_,?_,?_,?_,moves,firstPath,secondPath,?_,?_⟩
  · intro x hx
    simp [g,V,hx]
  · intro x hx
    simpa [g] using rampPath hx 0 le_rfl zero_lt_one
  · intro x hx
    simp [g,V,not_le.mpr (show 0 < x by linarith),hx.not_gt]
  · intro t ht ht'
    refine ⟨1/4+t*(1-1/4), ?_⟩
    rw [rampPath (by constructor <;> norm_num) t ht ht', U]
    split <;> norm_num
  · intro t ht
    refine ⟨by unfold line; ring, fun x _ => ?_⟩
    simp [V,ht.not_gt]
  · intro y hy
    exact ⟨rampPath ⟨hy.1.le,hy.2.le⟩,by unfold line; ring⟩
  · intro t s h
    unfold line
    constructor <;> linarith

end
end Arche.Lessons.Astra.AnaSpreadHeatWave4.Shock
