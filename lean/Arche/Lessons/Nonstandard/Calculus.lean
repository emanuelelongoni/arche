import Arche.Lessons.Nonstandard.Shared
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.Calculus
noncomputable section

variable {U : Ultrafilter ℕ}

/-! ### The steps for sequences of points

A point of the extension of a metric space is a sequence of points, up to a set of indices that
does not matter. `ℝ` and `ℝᵈ` are treated at the same time. -/

section Metric
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `[aₙ] ≈ [bₙ]`. -/
def Close (U : Ultrafilter ℕ) (a b : ℕ → X) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n in (U : Filter ℕ), dist (a n) (b n) ≤ r

/-- The idea: points `yₙ` with `d(yₙ, zₙ) ≤ 1/(n+1)` are one point `[yₙ] ≈ [zₙ]`. -/
lemma close_of_le (hU : Free U) {y z : ℕ → X} (h : ∀ n, dist (y n) (z n) ≤ 1 / ((n : ℝ) + 1)) :
    Close U y z := fun r hr => by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr
  exact (this.filter_mono hU.le_atTop).mono fun n hn => (h n).trans hn.le

/-- Step 1, limits. -/
theorem limit_iff (hU : Free U) (a : ℕ → X) (l : X) : Tendsto a atTop (𝓝 l) ↔
    ∀ k : ℕ → ℕ, ¬ IsFin (mk (fun n => (k n : ℝ)) : Hyper U) →
      Close U (fun n => a (k n)) fun _ => l := by
  constructor
  · -- `d(aₙ, l) ≤ r` for `n ≥ m`, in particular for infinite `n`
    intro h k hk r hr
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp h r hr
    exact (mk_lt.mp (lt_of_infinite (mk_nat k) hk m)).mono fun n hn =>
      (hm _ (Nat.cast_lt.mp hn).le).le
  · -- otherwise there are `r > 0` and `n₁ < n₂ < ⋯` with `d(aₙ, l) ≥ r` for these `n`
    intro h
    by_contra hc
    rw [Metric.tendsto_atTop] at hc
    push Not at hc
    obtain ⟨r, hr, hr'⟩ := hc
    obtain ⟨k, hk, hkr⟩ := extraction_of_frequently_atTop
      (P := fun n => r ≤ dist (a n) l) (frequently_atTop.mpr hr')
    have inf : ¬ IsFin (mk (fun n => (k n : ℝ)) : Hyper U) :=
      not_isFin_of_tendsto hU (tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop)
    obtain ⟨n, hn⟩ := (h k inf (r / 2) (half_pos hr)).exists
    linarith [hkr n]

/-- Step 2, one direction: the condition with `r` and `δ` is transferred for each `r`. -/
lemma close_of_condition {f : X → Y} {y z : ℕ → X}
    (h : ∀ r > 0, ∃ δ > 0, ∀ᶠ n in (U : Filter ℕ), dist (y n) (z n) < δ →
      dist (f (y n)) (f (z n)) < r) (hyz : Close U y z) :
    Close U (fun n => f (y n)) fun n => f (z n) := fun r hr => by
  obtain ⟨δ, hδ, h⟩ := h r hr
  exact (h.and (hyz (δ / 2) (half_pos hδ))).mono fun n hn =>
    (hn.1 (hn.2.trans_lt (half_lt_self hδ))).le

/-- Step 2, uniform continuity. -/
theorem uniform_iff (hU : Free U) (f : X → Y) (A : Set X) : UniformContinuousOn f A ↔
    ∀ y z : ℕ → X, (∀ᶠ n in (U : Filter ℕ), y n ∈ A) → (∀ᶠ n in (U : Filter ℕ), z n ∈ A) →
      Close U y z → Close U (fun n => f (y n)) fun n => f (z n) := by
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · intro h y z hy hz
    refine close_of_condition fun r hr => ?_
    obtain ⟨δ, hδ, h⟩ := h r hr
    exact ⟨δ, hδ, (hy.and hz).mono fun n hn => h _ hn.1 _ hn.2⟩
  · intro h
    by_contra! hc
    obtain ⟨r, hr, hc⟩ := hc
    choose y hy z hz hyz hf using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨n, hn⟩ := (h y z (.of_forall hy) (.of_forall hz)
      (close_of_le hU fun n => (hyz n).le) (r / 2) (half_pos hr)).exists
    linarith [hf n]

/-- Step 2, continuity at `x`: `z = x` everywhere. -/
theorem continuous_iff (hU : Free U) (f : X → Y) (A : Set X) (x : X) :
    ContinuousWithinAt f A x ↔
      ∀ y : ℕ → X, (∀ᶠ n in (U : Filter ℕ), y n ∈ A) → Close U y (fun _ => x) →
        Close U (fun n => f (y n)) fun _ => f x := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro h y hy
    refine close_of_condition fun r hr => ?_
    obtain ⟨δ, hδ, h⟩ := h r hr
    exact ⟨δ, hδ, hy.mono fun n hn => h hn⟩
  · intro h
    by_contra! hc
    obtain ⟨r, hr, hc⟩ := hc
    choose y hy hyx hf using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨n, hn⟩ := (h y (.of_forall hy)
      (close_of_le hU fun n => (hyx n).le) (r / 2) (half_pos hr)).exists
    linarith [hf n]
end Metric

/-- Step 3, compact sets. `s` is the standard part of the point `[yₙ]`. -/
theorem compact_iff {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (hU : Free U) (K : Set E) :
    IsCompact K ↔ ∀ y : ℕ → E, (∀ᶠ n in (U : Filter ℕ), y n ∈ K) →
      (∃ r : ℝ, ∀ᶠ n in (U : Filter ℕ), ‖y n‖ ≤ r) ∧ ∀ s, Close U y (fun _ => s) → s ∈ K := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · rintro ⟨hc, hb⟩ y hy
    obtain ⟨r, hr⟩ := hb.exists_norm_le
    refine ⟨⟨r, hy.mono fun n hn => hr _ hn⟩, fun s hs => ?_⟩
    -- if `s ∉ K`, there is `r > 0` with `d(y, s) ≥ r` for all `y ∈ K`
    by_contra hK
    obtain ⟨r, hr, hK⟩ := Metric.isOpen_iff.mp hc.isOpen_compl s hK
    obtain ⟨n, h1, h2⟩ := (hy.and (hs (r / 2) (half_pos hr))).exists
    exact hK (Metric.mem_ball.mpr (h2.trans_lt (half_lt_self hr))) h1
  · intro h
    constructor
    · -- `xₙ ∈ K` with a limit `s`
      refine isClosed_of_closure_subset fun s hs => ?_
      choose y hy hys using fun n : ℕ =>
        Metric.mem_closure_iff.mp hs (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
      exact (h y (.of_forall hy)).2 s (close_of_le hU fun n => by
        rw [dist_comm]; exact (hys n).le)
    · -- `xₙ ∈ K` with `‖xₙ‖ > n`
      by_contra hb
      have h1 : ∀ n : ℕ, ∃ y ∈ K, (n : ℝ) < ‖y‖ := fun n => by
        by_contra! hc
        exact hb (isBounded_iff_forall_norm_le.mpr ⟨n, hc⟩)
      choose y hy hyn using h1
      obtain ⟨r, hr⟩ := (h y (.of_forall hy)).1
      obtain ⟨n, h1, h2⟩ := (hr.and (hU.eventually_ge ⌈r⌉₊)).exists
      linarith [hyn n, Nat.ceil_le.mp h2]

/-! ### Real numbers -/

lemma near_iff {a b : ℕ → ℝ} : Near (mk a : Hyper U) (mk b) ↔ Close U a b := near_mk

theorem limits (hU : Free U) (a : ℕ → ℝ) (l : ℝ) : Tendsto a atTop (𝓝 l) ↔
    ∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N → Near (seq a N) l := by
  rw [limit_iff hU]
  constructor
  · intro h N hN hi
    obtain ⟨k, rfl⟩ := exists_nat_rep hN
    rw [seq_mk]; exact near_iff.mpr (h k hi)
  · intro h k hk
    have := h _ (mk_nat k) hk
    rw [seq_mk] at this; exact near_iff.mp this

theorem continuity (hU : Free U) (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : ContinuousWithinAt f A x ↔
    ∀ y ∈ (star A : Set (Hyper U)), Near y x → Near (fn f y) (f x) := by
  rw [continuous_iff hU]
  constructor
  · intro h y hy hyx
    obtain ⟨a, rfl⟩ := exists_rep y
    exact near_iff.mpr (h a hy (near_iff.mp hyx))
  · exact fun h a ha hax => near_iff.mp (h (mk a) ha (near_iff.mpr hax))

theorem uniform (hU : Free U) (f : ℝ → ℝ) (A : Set ℝ) : UniformContinuousOn f A ↔
    ∀ y ∈ (star A : Set (Hyper U)), ∀ z ∈ (star A : Set (Hyper U)),
      Near y z → Near (fn f y) (fn f z) := by
  rw [uniform_iff hU]
  constructor
  · intro h y hy z hz hyz
    obtain ⟨a, rfl⟩ := exists_rep y
    obtain ⟨b, rfl⟩ := exists_rep z
    exact near_iff.mpr (h a b hy hz (near_iff.mp hyz))
  · exact fun h a b ha hb hab => near_iff.mp (h (mk a) ha (mk b) hb (near_iff.mpr hab))

theorem compactness (hU : Free U) (K : Set ℝ) : IsCompact K ↔
    ∀ x ∈ (star K : Set (Hyper U)), IsFin x ∧ st x ∈ K := by
  rw [compact_iff hU]
  constructor
  · intro h x hx
    obtain ⟨a, rfl⟩ := exists_rep x
    have hf : IsFin (mk a : Hyper U) := isFin_mk.mpr (h a hx).1
    exact ⟨hf, (h a hx).2 _ (near_iff.mp (near_st hf))⟩
  · intro h a ha
    refine ⟨isFin_mk.mp (h (mk a) ha).1, fun s hs => ?_⟩
    rw [← st_eq (near_iff.mpr hs : Near (mk a : Hyper U) s)]
    exact (h (mk a) ha).2

/-! ### Points of `ℝᵈ`, with coordinates -/

section Coordinates
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma nearT_iff {a b : ι → ℕ → ℝ} : NearT (tuple a : ι → Hyper U) (tuple b) ↔
    Close U (fun n i => a i n) fun n i => b i n := by
  constructor
  · intro h r hr
    exact (eventually_all.mpr fun i => near_mk.mp (h i) r hr).mono fun n hn =>
      (dist_pi_le_iff hr.le).mpr hn
  · exact fun h i => near_mk.mpr fun r hr => (h r hr).mono fun n hn => (dist_pi_le_iff hr.le).mp hn i

lemma isFinT_iff {a : ι → ℕ → ℝ} : IsFinT (tuple a : ι → Hyper U) ↔
    ∃ r : ℝ, ∀ᶠ n in (U : Filter ℕ), ‖fun i => a i n‖ ≤ r := by
  constructor
  · intro h
    choose r hr using fun i => isFin_mk.mp (h i)
    refine ⟨∑ i, |r i|, (eventually_all.mpr hr).mono fun n hn => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr fun i => ?_
    exact ((hn i).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |r i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  · rintro ⟨r, hr⟩ i
    exact isFin_mk.mpr ⟨r, hr.mono fun n hn => (norm_le_pi_norm (fun i => a i n) i).trans hn⟩

theorem limitsT (hU : Free U) (a : ℕ → κ → ℝ) (l : κ → ℝ) : Tendsto a atTop (𝓝 l) ↔
    ∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N → NearT (fun j => seq (fun n => a n j) N) (realT l) := by
  rw [limit_iff hU]
  constructor
  · intro h N hN hi
    obtain ⟨k, rfl⟩ := exists_nat_rep hN
    simp only [seq_mk]
    exact nearT_iff.mpr (h k hi)
  · intro h k hk
    have := h _ (mk_nat k) hk
    simp only [seq_mk] at this
    exact nearT_iff.mp this

theorem continuityT (hU : Free U) (f : (ι → ℝ) → κ → ℝ) (A : Set (ι → ℝ)) (x : ι → ℝ) :
    ContinuousWithinAt f A x ↔ ∀ y ∈ (starT A : Set (ι → Hyper U)),
      NearT y (realT x) → NearT (fnV f y) (realT (f x)) := by
  rw [continuous_iff hU]
  constructor
  · intro h y hy hyx
    obtain ⟨a, rfl⟩ := exists_tuple y
    rw [fnV_tuple]
    exact nearT_iff.mpr (h _ (mem_starT.mp hy) (nearT_iff.mp hyx))
  · intro h a ha hax
    have := h (tuple fun i n => a n i) (mem_starT.mpr ha) (nearT_iff.mpr hax)
    rw [fnV_tuple] at this
    exact nearT_iff.mp this

theorem uniformT (hU : Free U) (f : (ι → ℝ) → κ → ℝ) (A : Set (ι → ℝ)) :
    UniformContinuousOn f A ↔ ∀ y ∈ (starT A : Set (ι → Hyper U)), ∀ z ∈ (starT A : Set (ι → Hyper U)),
      NearT y z → NearT (fnV f y) (fnV f z) := by
  rw [uniform_iff hU]
  constructor
  · intro h y hy z hz hyz
    obtain ⟨a, rfl⟩ := exists_tuple y
    obtain ⟨b, rfl⟩ := exists_tuple z
    rw [fnV_tuple, fnV_tuple]
    exact nearT_iff.mpr (h _ _ (mem_starT.mp hy) (mem_starT.mp hz) (nearT_iff.mp hyz))
  · intro h a b ha hb hab
    have := h (tuple fun i n => a n i) (mem_starT.mpr ha) (tuple fun i n => b n i)
      (mem_starT.mpr hb) (nearT_iff.mpr hab)
    rw [fnV_tuple, fnV_tuple] at this
    exact nearT_iff.mp this

theorem compactnessT (hU : Free U) (K : Set (ι → ℝ)) : IsCompact K ↔
    ∀ x ∈ (starT K : Set (ι → Hyper U)), IsFinT x ∧ stT x ∈ K := by
  rw [compact_iff hU]
  constructor
  · intro h x hx
    obtain ⟨a, rfl⟩ := exists_tuple x
    have hK := h _ (mem_starT.mp hx)
    have hf : IsFinT (tuple a : ι → Hyper U) := isFinT_iff.mpr hK.1
    exact ⟨hf, hK.2 _ (nearT_iff.mp fun i => near_st (hf i))⟩
  · intro h a ha
    have hK := h (tuple fun i n => a n i) (mem_starT.mpr ha)
    refine ⟨isFinT_iff.mp hK.1, fun s hs => ?_⟩
    have hn : NearT (tuple fun i n => a n i : ι → Hyper U) (realT s) := nearT_iff.mpr hs
    rw [← show stT (tuple fun i n => a n i : ι → Hyper U) = s from funext fun i => st_eq (hn i)]
    exact hK.2
end Coordinates

/-- `logic.nonstandard.calculus.proof`. Limits, continuity and compact sets in `ℝ`, and the same in
`ℝᵈ` with coordinates. -/
theorem calculus (hU : Free U) :
    -- (a)
    (∀ (a : ℕ → ℝ) (l : ℝ), Tendsto a atTop (𝓝 l) ↔
      ∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N → Near (seq a N) l) ∧
    -- (b)
    (∀ (A : Set ℝ) (f : ℝ → ℝ),
      (∀ x ∈ A, ContinuousWithinAt f A x ↔
        ∀ y ∈ (star A : Set (Hyper U)), Near y x → Near (fn f y) (f x)) ∧
      (UniformContinuousOn f A ↔ ∀ y ∈ (star A : Set (Hyper U)), ∀ z ∈ (star A : Set (Hyper U)),
        Near y z → Near (fn f y) (fn f z))) ∧
    -- (c)
    (∀ K : Set ℝ, IsCompact K ↔ ∀ x ∈ (star K : Set (Hyper U)), IsFin x ∧ st x ∈ K) ∧
    -- the same in `ℝᵈ`
    ∀ d e : ℕ,
      (∀ (a : ℕ → Fin d → ℝ) (l : Fin d → ℝ), Tendsto a atTop (𝓝 l) ↔
        ∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N →
          NearT (fun j => seq (fun n => a n j) N) (realT l)) ∧
      (∀ (A : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → Fin e → ℝ),
        (∀ x ∈ A, ContinuousWithinAt f A x ↔ ∀ y ∈ (starT A : Set (Fin d → Hyper U)),
          NearT y (realT x) → NearT (fnV f y) (realT (f x))) ∧
        (UniformContinuousOn f A ↔ ∀ y ∈ (starT A : Set (Fin d → Hyper U)),
          ∀ z ∈ (starT A : Set (Fin d → Hyper U)), NearT y z → NearT (fnV f y) (fnV f z))) ∧
      ∀ K : Set (Fin d → ℝ), IsCompact K ↔
        ∀ x ∈ (starT K : Set (Fin d → Hyper U)), IsFinT x ∧ stT x ∈ K :=
  ⟨limits hU, fun A f => ⟨fun x _ => continuity hU f A x, uniform hU f A⟩, compactness hU,
    fun _ _ => ⟨limitsT hU, fun A f => ⟨fun x _ => continuityT hU f A x, uniformT hU f A⟩,
      compactnessT hU⟩⟩

end
end Arche.Lessons.Nonstandard.Calculus
