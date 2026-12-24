import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.GlobalSolution

/-! Definitions of `ana.plane-flows.flow` and the lemmas stated there. The field is a function
`f : E → E` of which only the values on the open set `U` matter. -/

open Set Filter Topology Metric
open scoped NNReal ContDiff
namespace Arche.Lessons.PlaneFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` is a solution of `x' = f(x)` on `I` with values in `U`. At an end point of `I` that
belongs to `I` the derivative is one-sided. -/
def IsSol (f : E → E) (U : Set E) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, x t ∈ U ∧ HasDerivWithinAt x (f (x t)) I t

/-- An equilibrium in `U`. -/
def Equilibrium (f : E → E) (U : Set E) (p : E) : Prop := p ∈ U ∧ f p = 0

/-- `P` is the period of `x`: the smallest positive period. -/
def IsPeriod (x : ℝ → E) (P : ℝ) : Prop :=
  0 < P ∧ (∀ t, x (t + P) = x t) ∧ ∀ Q, 0 < Q → (∀ t, x (t + Q) = x t) → P ≤ Q

/-- `γ` is a closed orbit: the image of a solution on the line that is periodic and not
constant. -/
def ClosedOrbit (f : E → E) (U γ : Set E) : Prop :=
  ∃ x : ℝ → E, IsSol f U x univ ∧ (∃ P, 0 < P ∧ ∀ t, x (t + P) = x t) ∧
    (∃ s t, x s ≠ x t) ∧ γ = range x

/-- The limit set of a function, which is used on `[0, ∞)`. -/
def omega (x : ℝ → E) : Set E :=
  {y | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun k => x (τ k)) atTop (𝓝 y)}

/-- The solution through each point of `M` exists for all real times and stays in `M`. -/
def Invariant (f : E → E) (U M : Set E) : Prop :=
  M ⊆ U ∧ ∀ y ∈ M, ∃ x, IsSol f U x univ ∧ x 0 = y ∧ ∀ t, x t ∈ M

/-- The same for the times `t ≥ 0`. -/
def PosInvariant (f : E → E) (U M : Set E) : Prop :=
  M ⊆ U ∧ ∀ y ∈ M, ∃ x, IsSol f U x (Ici 0) ∧ x 0 = y ∧ ∀ t, 0 ≤ t → x t ∈ M

/-- Stability of an equilibrium. By `IsSol.eqOn` the solution is the only one. -/
def Stable (f : E → E) (U : Set E) (p : E) : Prop :=
  Equilibrium f U p ∧ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ U, ‖y - p‖ < δ →
    ∃ x, IsSol f U x (Ici 0) ∧ x 0 = y ∧ ∀ t, 0 ≤ t → ‖x t - p‖ < ε

/-- Asymptotic stability. -/
def AsympStable (f : E → E) (U : Set E) (p : E) : Prop :=
  Stable f U p ∧ ∃ δ > 0, ∀ x, IsSol f U x (Ici 0) → ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p)

variable {f : E → E} {U : Set E} {x z : ℝ → E} {I J : Set ℝ}

lemma IsSol.mono (h : IsSol f U x I) (hJ : J ⊆ I) : IsSol f U x J :=
  fun t ht => ⟨(h t (hJ ht)).1, (h t (hJ ht)).2.mono hJ⟩

lemma IsSol.mono_set {V : Set E} (h : IsSol f U x I) (hV : ∀ t ∈ I, x t ∈ V) :
    IsSol f V x I := fun t ht => ⟨hV t ht, (h t ht).2⟩

lemma IsSol.continuousOn (h : IsSol f U x I) : ContinuousOn x I :=
  fun t ht => (h t ht).2.continuousWithinAt

lemma IsSol.hasDerivAt (h : IsSol f U x I) {t : ℝ} (ht : I ∈ 𝓝 t) :
    HasDerivAt x (f (x t)) t := (h t (mem_of_mem_nhds ht)).2.hasDerivAt ht

lemma isSol_univ : IsSol f U x univ ↔ ∀ t, x t ∈ U ∧ HasDerivAt x (f (x t)) t := by
  simp [IsSol]

/-- A solution shifted in time is a solution. -/
lemma IsSol.shift (h : IsSol f U x I) (c : ℝ) (hJ : ∀ t ∈ J, t + c ∈ I) :
    IsSol f U (fun t => x (t + c)) J := by
  intro t ht
  refine ⟨(h _ (hJ t ht)).1, ?_⟩
  have := (h _ (hJ t ht)).2.scomp t
    ((hasDerivAt_id t).add_const c).hasDerivWithinAt (s := J) hJ
  simpa [Function.comp_def] using this

/-- A solution run backwards solves the equation of `-f`. -/
lemma IsSol.reverse (h : IsSol f U x I) (hJ : ∀ t ∈ J, -t ∈ I) :
    IsSol (fun y => -f y) U (fun t => x (-t)) J := by
  intro t ht
  refine ⟨(h _ (hJ t ht)).1, ?_⟩
  have := (h _ (hJ t ht)).2.scomp t (hasDerivAt_neg t).hasDerivWithinAt (s := J) hJ
  simpa [Function.comp_def] using this

/-- Uniqueness. -/
theorem IsSol.eqOn (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x I)
    (hz : IsSol f U z I) (hI : IsPreconnected I) {s : ℝ} (hs : s ∈ I) (e : x s = z s) :
    EqOn x z I :=
  IsIntegralCurveOn.eqOn_of_contDiffAt (v := f) (fun t ht => (hx t ht).2)
    (fun t ht => (hz t ht).2) hI
    (fun t ht => hf.contDiffAt (hU.mem_nhds (hx t ht).1)) hs e

/-- A field on the whole space that is equal to `f` near a compact set `K`, with its flow
`φ t y`, which is defined for all times. -/
structure Model (f : E → E) (U K : Set E) where
  /-- the new field -/
  g : E → E
  /-- the neighbourhood of `K` on which it agrees with `f` -/
  V : Set E
  /-- its flow -/
  φ : ℝ → E → E
  isOpen : IsOpen V
  sub : K ⊆ V
  subU : V ⊆ U
  eq : EqOn g f V
  smooth : ContDiff ℝ 1 g
  compact : HasCompactSupport g
  cont : Continuous fun p : ℝ × E => φ p.1 p.2
  zero : ∀ y, φ 0 y = y
  add : ∀ s t y, φ (s + t) y = φ t (φ s y)
  deriv : ∀ y t, HasDerivAt (fun t => φ t y) (g (φ t y)) t

variable [FiniteDimensional ℝ E]

/-- `f` can be cut off outside a neighbourhood of a compact set. -/
lemma cutoff (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ (g : E → E) (V : Set E), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn g f V ∧
      ContDiff ℝ 1 g ∧ HasCompactSupport g := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, cχ, -, sχ, oχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ/2) (E := K))
    (cthickening_subset_thickening' hδ (by linarith) K)
  have ts : tsupport (fun y => χ y • f y) ⊆ cthickening δ K := by
    refine closure_minimal ?_ isClosed_cthickening
    intro y hy
    have : y ∈ Function.support χ := fun h => hy (by simp [h])
    rw [sχ] at this
    exact thickening_subset_cthickening _ _ this
  refine ⟨fun y => χ y • f y, thickening (δ/2) K, isOpen_thickening,
    self_subset_thickening (by linarith) K,
    ((thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) K)).trans hδU,
    ?_, ?_, ?_⟩
  · intro y hy
    simp [(oχ y).1 (thickening_subset_cthickening _ _ hy)]
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ cthickening δ K
    · exact cχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hδU hy)))
    · have : (fun y => χ y • f y) =ᶠ[𝓝 y] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hy (ts h)
      exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hK.cthickening.of_isClosed_subset (isClosed_tsupport _) ts

theorem exists_model (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) : Nonempty (Model f U K) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨g, V, hV, hKV, hVU, e, cg, sg⟩ := cutoff hU hf hK hKU
  obtain ⟨L, hL⟩ := cg.lipschitzWith_of_hasCompactSupport sg (by simp)
  exact ⟨⟨g, V, fun t y => ODE.globalSolution g hL y t, hV, hKV, hVU, e, cg, sg,
    ODE.continuous_globalSolution g hL, ODE.globalSolution_zero g hL,
    fun s t y => ODE.globalSolution_add g hL y s t, fun y t => ODE.hasDerivAt_globalSolution g hL y t⟩⟩

omit [FiniteDimensional ℝ E]
namespace Model
variable {K : Set E} (M : Model f U K)
include M

/-- As long as the flow of the new field is in `V`, it solves the equation of `f`. -/
lemma isSol {y : E} (h : ∀ t ∈ I, M.φ t y ∈ M.V) : IsSol f U (fun t => M.φ t y) I :=
  fun t ht => ⟨M.subU (h t ht), by
    simpa only [M.eq (h t ht)] using (M.deriv y t).hasDerivWithinAt⟩

/-- A solution of `x' = f(x)` in `V` follows the flow of the new field. -/
lemma follows (hx : IsSol f U x I) (hI : IsPreconnected I) (hV : ∀ t ∈ I, x t ∈ M.V) {s : ℝ}
    (hs : s ∈ I) {t : ℝ} (ht : t ∈ I) : x t = M.φ (t - s) (x s) := by
  have a : IsSol M.g univ x I := fun t ht => ⟨trivial, by
    simpa only [M.eq (hV t ht)] using (hx t ht).2⟩
  have b : IsSol M.g univ (fun t => M.φ (t - s) (x s)) I := by
    have : IsSol M.g univ (fun t => M.φ t (x s)) univ :=
      fun t _ => ⟨trivial, (M.deriv (x s) t).hasDerivWithinAt⟩
    exact this.shift (-s) (fun _ _ => trivial)
  exact a.eqOn isOpen_univ M.smooth.contDiffOn b hI hs (by simp [M.zero]) ht

lemma cont_time (y : E) : Continuous fun t => M.φ t y :=
  M.cont.comp (by fun_prop : Continuous fun t : ℝ => (t, y))

lemma cont_point (t : ℝ) : Continuous (M.φ t) :=
  M.cont.comp (by fun_prop : Continuous fun y : E => (t, y))

/-- If the flow line of `y` stays in `K` as long as it solves `x' = f(x)`, it stays in `K`. -/
lemma stays (hK : IsClosed K) {y : E} (hy : y ∈ K)
    (h : ∀ T, 0 ≤ T → IsSol f U (fun t => M.φ t y) (Icc 0 T) → ∀ t ∈ Icc 0 T, M.φ t y ∈ K) :
    ∀ t, 0 ≤ t → M.φ t y ∈ K := by
  by_contra! hc
  let B := {t | 0 ≤ t ∧ M.φ t y ∉ K}
  have hB : B.Nonempty := hc
  have bB : BddBelow B := ⟨0, fun t ht => ht.1⟩
  have h0 : 0 ≤ sInf B := le_csInf hB fun t ht => ht.1
  have before (t) (ht : 0 ≤ t) (hl : t < sInf B) : M.φ t y ∈ K := by
    by_contra hn
    exact absurd (csInf_le bB ⟨ht, hn⟩) (not_le.2 hl)
  have at_ : M.φ (sInf B) y ∈ K := by
    rcases h0.eq_or_lt with e | e
    · rw [← e, M.zero]; exact hy
    · refine hK.mem_of_tendsto ((M.cont_time y).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (sInf B)))) ?_
      filter_upwards [Ioo_mem_nhdsLT e] with t ht using before t ht.1.le ht.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (M.isOpen.preimage (M.cont_time y)) (sInf B)
    (M.sub at_)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hB (by linarith : sInf B < sInf B + δ)
  have : ∀ u ∈ Icc 0 t, M.φ u y ∈ M.V := by
    intro u hu
    rcases lt_or_ge u (sInf B) with hl | hl
    · exact M.sub (before u hu.1 hl)
    · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
  exact ht.2 (h t ht.1 (M.isSol this) t ⟨ht.1, le_rfl⟩)

/-- The model with the time reversed. -/
def neg : Model (fun y => -f y) U K where
  g := fun y => -M.g y
  V := M.V
  φ := fun t y => M.φ (-t) y
  isOpen := M.isOpen
  sub := M.sub
  subU := M.subU
  eq := fun y hy => by simp [M.eq hy]
  smooth := M.smooth.neg
  compact := M.compact.neg
  cont := M.cont.comp (by fun_prop : Continuous fun p : ℝ × E => (-p.1, p.2))
  zero := by simp [M.zero]
  add := fun s t y => by rw [neg_add, M.add]
  deriv := fun y t => by
    simpa [Function.comp_def] using (M.deriv y (-t)).scomp t (hasDerivAt_neg t)

end Model

variable [FiniteDimensional ℝ E]

/-- A solution that stays in a compact set `K ⊆ U` as long as it exists for `t ≥ 0` exists for all
`t ≥ 0`. -/
theorem exists_forward (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {y : E} (hy : y ∈ K)
    (h : ∀ T, 0 ≤ T → ∀ x, IsSol f U x (Icc 0 T) → x 0 = y → ∀ t ∈ Icc 0 T, x t ∈ K) :
    ∃ x, IsSol f U x (Ici 0) ∧ x 0 = y ∧ ∀ t, 0 ≤ t → x t ∈ K := by
  obtain ⟨M⟩ := exists_model hU hf hK hKU
  have := M.stays hK.isClosed hy fun T hT hs => h T hT _ hs (M.zero y)
  exact ⟨fun t => M.φ t y, M.isSol fun t ht => M.sub (this t ht), M.zero y, this⟩

/-- The same for all real times. -/
theorem exists_global (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {y : E} (hy : y ∈ K)
    (h : ∀ T, 0 ≤ T → ∀ x, IsSol f U x (Icc 0 T) → x 0 = y → ∀ t ∈ Icc 0 T, x t ∈ K)
    (h' : ∀ T, 0 ≤ T → ∀ x, IsSol f U x (Icc (-T) 0) → x 0 = y → ∀ t ∈ Icc (-T) 0, x t ∈ K) :
    ∃ x, IsSol f U x univ ∧ x 0 = y ∧ ∀ t, x t ∈ K := by
  obtain ⟨M⟩ := exists_model hU hf hK hKU
  have a := M.stays hK.isClosed hy fun T hT hs => h T hT _ hs (M.zero y)
  have b := M.neg.stays hK.isClosed hy fun T hT hs t ht => by
    have r := hs.reverse (J := Icc (-T) 0) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have := h' T hT _ (by simpa only [neg_neg] using r) (by simp [Model.neg, M.zero]) (-t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using this
  have c (t : ℝ) : M.φ t y ∈ K := by
    rcases le_total 0 t with ht | ht
    · exact a t ht
    · simpa [Model.neg] using b (-t) (by linarith)
  exact ⟨fun t => M.φ t y, M.isSol fun t _ => M.sub (c t), M.zero y, c⟩

/-- Continuity in the start: near the start of a solution on a compact interval all solutions
exist on this interval, and they stay close. -/
theorem IsSol.nearby (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {a b : ℝ}
    (hx : IsSol f U x (Icc a b)) (h0 : (0:ℝ) ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w, dist w (x 0) < δ →
      ∃ z, IsSol f U z (Icc a b) ∧ z 0 = w ∧ ∀ t ∈ Icc a b, dist (z t) (x t) < ε := by
  have hK : IsCompact (x '' Icc a b) := isCompact_Icc.image_of_continuousOn hx.continuousOn
  obtain ⟨M⟩ := exists_model hU hf hK (by rintro _ ⟨t, ht, rfl⟩; exact (hx t ht).1)
  have xe (t) (ht : t ∈ Icc a b) : x t = M.φ t (x 0) := by
    simpa using M.follows hx isPreconnected_Icc (fun t ht => M.sub (mem_image_of_mem x ht)) h0 ht
  have key : ∀ᶠ w in 𝓝 (x 0), ∀ t ∈ Icc a b,
      M.φ t w ∈ M.V ∧ dist (M.φ t w) (M.φ t (x 0)) < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have c1 : Continuous fun p : E × ℝ => M.φ p.2 p.1 :=
      M.cont.comp (by fun_prop : Continuous fun p : E × ℝ => (p.2, p.1))
    have c2 : Continuous fun p : E × ℝ => M.φ p.2 (x 0) := (M.cont_time _).comp continuous_snd
    have o1 := M.isOpen.preimage c1
    have o2 := isOpen_lt (c1.dist c2) (continuous_const (y := ε))
    exact (o1.inter o2).mem_nhds ⟨by
      change M.φ t (x 0) ∈ M.V
      rw [← xe t ht]; exact M.sub (mem_image_of_mem x ht), by simpa using hε⟩
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨δ, hδ, fun w hw => ⟨fun t => M.φ t w, M.isSol fun t ht => (h hw t ht).1, M.zero w,
    fun t ht => by rw [xe t ht]; exact (h hw t ht).2⟩⟩

/-- There is a solution through each point of `U` for a short time. -/
theorem exists_local (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y : E} (hy : y ∈ U) :
    ∃ h > 0, ∃ x, IsSol f U x (Icc (-h) h) ∧ x 0 = y := by
  obtain ⟨M⟩ := exists_model hU hf isCompact_singleton (singleton_subset_iff.2 hy)
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (M.isOpen.preimage (M.cont_time y)) 0
    (by simpa [M.zero] using M.sub rfl)
  refine ⟨δ/2, by linarith, _, M.isSol fun t ht => h ?_, M.zero y⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

omit [FiniteDimensional ℝ E] in
/-- A solution that takes the same value at `s` and at `s + p` repeats itself after the time `p`. -/
theorem IsSol.repeats (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x I)
    (hI : I.OrdConnected) {s p : ℝ} (hs : s ∈ I) (hsp : s + p ∈ I) (e : x (s + p) = x s) {t : ℝ}
    (ht : t ∈ I) (htp : t + p ∈ I) : x (t + p) = x t := by
  have c : ({t | t ∈ I ∧ t + p ∈ I} : Set ℝ).OrdConnected :=
    ⟨fun a ha b hb u hu => ⟨hI.out ha.1 hb.1 hu, hI.out ha.2 hb.2
      ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩⟩
  exact (hx.shift (J := {t | t ∈ I ∧ t + p ∈ I}) p fun t ht => ht.2).eqOn hU hf
    (hx.mono fun t ht => ht.1) c.isPreconnected ⟨hs, hsp⟩ e ⟨ht, htp⟩

/-- A solution that takes the same value at two times `s < t` is part of a periodic solution on
the line. -/
theorem IsSol.periodic (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x I)
    (hI : I.OrdConnected) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) (e : x s = x t) :
    ∃ z, IsSol f U z univ ∧ (∀ u, z (u + (t - s)) = z u) ∧ EqOn z x I ∧ range z = x '' Icc s t := by
  have sub : Icc s t ⊆ I := hI.out hs ht
  have hx' := hx.mono sub
  obtain ⟨M⟩ := exists_model hU hf (isCompact_Icc.image_of_continuousOn hx'.continuousOn)
    (by rintro _ ⟨u, hu, rfl⟩; exact (hx' u hu).1)
  have fo (u) (hu : u ∈ Icc s t) : x u = M.φ (u - s) (x s) :=
    M.follows hx' isPreconnected_Icc (fun u hu => M.sub (mem_image_of_mem x hu))
      ⟨le_rfl, hst.le⟩ hu
  let z := fun u => M.φ (u - s) (x s)
  have per (u) : z (u + (t - s)) = z u := by
    change M.φ (u + (t-s) - s) (x s) = M.φ (u - s) (x s)
    rw [show u + (t-s) - s = (t - s) + (u - s) by ring, M.add, ← fo t ⟨hst.le, le_rfl⟩, ← e]
  have im (u) : z u ∈ x '' Icc s t := by
    obtain ⟨v, hv, ev⟩ := Function.Periodic.exists_mem_Ico (f := z) per (by linarith) u s
    have hv' : v ∈ Icc s t := ⟨hv.1, by linarith [hv.2]⟩
    exact ⟨v, hv', by rw [ev]; exact fo v hv'⟩
  have hz : IsSol f U z univ :=
    (M.isSol (y := x s) (I := univ) fun u _ => by
      have := M.sub (im (u + s)); simpa [z] using this).shift (-s) (fun _ _ => trivial)
  refine ⟨z, hz, per, (hz.mono (subset_univ I)).eqOn hU hf hx hI.isPreconnected hs
    (fo s ⟨le_rfl, hst.le⟩).symm, Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact im u) ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, (fo u hu).symm⟩

omit [FiniteDimensional ℝ E] in
/-- A solution that is not constant is nowhere at an equilibrium. -/
lemma IsSol.ne_zero (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x I)
    (hI : I.OrdConnected) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (h : x s ≠ x t) {u : ℝ}
    (hu : u ∈ I) : f (x u) ≠ 0 := by
  intro h0
  have c : IsSol f U (fun _ => x u) I := fun v _ => ⟨(hx u hu).1, by
    rw [h0]; exact hasDerivWithinAt_const _ _ _⟩
  have e := hx.eqOn hU hf c hI.isPreconnected hu rfl
  exact h ((e hs).trans (e ht).symm)

omit [FiniteDimensional ℝ E] in
/-- A periodic solution that is not constant has a smallest period `P`, it is injective on
`[0, P)`, and two times with the same value differ by a multiple of `P`. -/
theorem IsSol.period (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x univ)
    (per : ∃ P, 0 < P ∧ ∀ t, x (t + P) = x t) (nc : ∃ s t, x s ≠ x t) :
    ∃ P, IsPeriod x P ∧ InjOn x (Ico 0 P) ∧ (∀ s t, x s = x t → ∃ n : ℤ, t - s = n * P) ∧
      range x = x '' Icc 0 P := by
  let Q := {P : ℝ | 0 < P ∧ ∀ t, x (t + P) = x t}
  have rep {s t : ℝ} (e : x s = x t) (u : ℝ) : x (u + (t - s)) = x u :=
    hx.repeats hU hf ordConnected_univ (s := s) (t := u) trivial trivial
      (by rw [add_sub_cancel]; exact e.symm) trivial trivial
  obtain ⟨a, b, hab⟩ := nc
  have v0 := hx.ne_zero hU hf ordConnected_univ (mem_univ a) (mem_univ b) hab (mem_univ 0)
  have ev := (hx.hasDerivAt (t := 0) univ_mem).eventually_ne (c := x 0) v0
  obtain ⟨δ, hδ, hne⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ev)
  have low : ∀ P ∈ Q, δ ≤ P := by
    intro P hP
    by_contra! hl
    exact hne (y := P) (by simpa [abs_of_pos hP.1] using hl) hP.1.ne' (by simpa using hP.2 0)
  have hQ : Q.Nonempty := per
  have bQ : BddBelow Q := ⟨δ, low⟩
  have mem : sInf Q ∈ Q := by
    refine ⟨hδ.trans_le (le_csInf hQ low), ?_⟩
    have cl : IsClosed {P : ℝ | ∀ t, x (t + P) = x t} := by
      have cx : Continuous x := continuousOn_univ.1 hx.continuousOn
      rw [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const
    exact closure_minimal (fun P (hP : P ∈ Q) => hP.2) cl (csInf_mem_closure hQ bQ)
  have least {R : ℝ} (h0 : 0 ≤ R) (hR : R < sInf Q) (h : ∀ t, x (t + R) = x t) : R = 0 := by
    by_contra hn
    exact absurd (csInf_le bQ ⟨lt_of_le_of_ne h0 (Ne.symm hn), h⟩) (not_le.2 hR)
  refine ⟨sInf Q, ⟨mem.1, mem.2, fun R h0 hR => csInf_le bQ ⟨h0, hR⟩⟩, ?_, ?_, ?_⟩
  · intro s hs t ht e
    rcases le_total s t with h | h
    · linarith [least (R := t - s) (by linarith) (by linarith [hs.1, ht.2]) (rep e)]
    · linarith [least (R := s - t) (by linarith) (by linarith [ht.1, hs.2]) (rep e.symm)]
  · intro s t e
    refine ⟨⌊(t - s) / sInf Q⌋, ?_⟩
    have p : Function.Periodic x (t - s - ⌊(t - s) / sInf Q⌋ * sInf Q) := by
      have a : Function.Periodic x (t - s) := rep e
      have b : Function.Periodic x (sInf Q) := mem.2
      exact a.sub_period (b.int_mul _)
    have h1 := Int.floor_le ((t - s) / sInf Q)
    have h2 := Int.lt_floor_add_one ((t - s) / sInf Q)
    rw [le_div_iff₀ mem.1] at h1
    rw [div_lt_iff₀ mem.1] at h2
    linarith [least (by linarith) (by linarith) p]
  · refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := x) mem.2 mem.1 t
    exact ⟨u, Ico_subset_Icc_self hu, e.symm⟩

/-- A solution on an interval that takes the same value at two times and is not constant has a
closed orbit. -/
theorem IsSol.closedOrbit (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x I)
    (hI : I.OrdConnected) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) (e : x s = x t)
    (h0 : f (x s) ≠ 0) : ClosedOrbit f U (x '' I) := by
  obtain ⟨z, hz, per, ez, rz⟩ := hx.periodic hU hf hI hs ht hst e
  refine ⟨z, hz, ⟨t - s, by linarith, per⟩, ?_, ?_⟩
  · by_contra! hc
    have : z = fun _ => z s := funext fun u => hc u s
    have d := hz.hasDerivAt (t := s) univ_mem
    rw [this] at d
    exact h0 (by rw [← ez hs]; exact d.unique (hasDerivAt_const _ _))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, ez hu⟩
    · rw [rz]
      exact image_mono (hI.out hs ht)

end Arche.Lessons.PlaneFlows
