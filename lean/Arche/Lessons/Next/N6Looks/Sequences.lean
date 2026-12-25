import Arche.Lessons.Next.N6Looks.Spaces
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! One convergent sequence with its limit recognises homeomorphisms onto metric spaces
(`x.cat.looks.sequences`), and why this agrees with part (a) of `cat.looks.spaces`. -/

namespace Arche.Lessons.Next.N6Looks.Sequences

open Set Filter Topology
open Arche.Lessons.Next.N6Looks.Spaces (Pointed Discrete Large)

universe u v

/-- The numbers `1, 1/2, 1/3, …` and `0`, as a part of the line. -/
def N : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}

/-- The point `0` of `N`. -/
def zero : N := ⟨0, .inl rfl⟩

/-- The point `1 / (n + 1)` of `N`. -/
noncomputable def frac (n : ℕ) : N := ⟨1 / ((n + 1 : ℕ) : ℝ), .inr ⟨n + 1, by omega, rfl⟩⟩

theorem frac_tendsto : Tendsto frac atTop (𝓝 zero) := by
  refine tendsto_subtype_rng.2 ?_
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine h.congr fun n => ?_
  simp [frac]

/-- Each point of `N` is `0` or one of the fractions. -/
theorem cases (x : N) : x = zero ∨ ∃ n, x = frac n := by
  obtain ⟨x, rfl | ⟨n, hn, rfl⟩⟩ := x
  · exact .inl rfl
  · refine .inr ⟨n - 1, Subtype.ext ?_⟩
    change (1 : ℝ) / n = 1 / ((n - 1 + 1 : ℕ) : ℝ)
    rw [Nat.sub_add_cancel hn]

open Classical in
/-- The map `g : N → Y` with `g(1/(n+1)) = y_n` and `g(0) = y`. -/
noncomputable def glue {Y : Type*} (ys : ℕ → Y) (y : Y) (x : N) : Y :=
  if (x : ℝ) = 0 then y else ys (⌊(x : ℝ)⁻¹⌋₊ - 1)

theorem glue_zero {Y : Type*} (ys : ℕ → Y) (y : Y) : glue ys y zero = y := ite_eq_left rfl

theorem glue_frac {Y : Type*} (ys : ℕ → Y) (y : Y) (n : ℕ) : glue ys y (frac n) = ys n := by
  have h : ((frac n : N) : ℝ) ≠ 0 := by
    change (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≠ 0
    positivity
  have h2 : ((frac n : N) : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ) := by simp [frac]
  rw [glue, ite_eq_right h, h2, Nat.floor_natCast, Nat.add_sub_cancel]

/-- The map is continuous, since `y_n → y` and the fractions are isolated points of `N`. -/
theorem glue_continuous {Y : Type*} [TopologicalSpace Y] {ys : ℕ → Y} {y : Y}
    (h : Tendsto ys atTop (𝓝 y)) : Continuous (glue ys y) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases cases x with rfl | ⟨n, rfl⟩
  · intro W hW
    rw [glue_zero] at hW
    obtain ⟨k, hk⟩ := eventually_atTop.1 (h hW)
    have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have hnear : ∀ᶠ z : N in 𝓝 zero, (z : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) :=
      continuous_subtypeVal.continuousAt.eventually_lt continuousAt_const hpos
    refine mem_map.2 (hnear.mono fun z hz => ?_)
    rcases cases z with rfl | ⟨m, rfl⟩
    · rw [glue_zero]
      exact mem_of_mem_nhds hW
    · rw [glue_frac]
      refine hk m ?_
      have : ((k + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) :=
        (one_div_lt_one_div (by positivity) (by positivity)).1 hz
      have := Nat.cast_lt.1 this
      omega
  · have hne : ((frac n : N) : ℝ) ≠ 0 := by
      change (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≠ 0
      positivity
    have hinv : ∀ m, ((frac m : N) : ℝ)⁻¹ = m + 1 := fun m => by simp [frac]
    have hc : ContinuousAt (fun z : N => (z : ℝ)⁻¹) (frac n) :=
      continuous_subtypeVal.continuousAt.inv₀ hne
    have h1 : ∀ᶠ z : N in 𝓝 (frac n), (z : ℝ) ≠ 0 :=
      continuous_subtypeVal.continuousAt.eventually_ne hne
    have h2 := Metric.tendsto_nhds.1 hc 1 one_pos
    have heq : ∀ᶠ z in 𝓝 (frac n), glue ys y z = glue ys y (frac n) := by
      filter_upwards [h1, h2] with z hz0 hz
      rcases cases z with rfl | ⟨m, rfl⟩
      · exact absurd rfl hz0
      · rw [hinv, hinv, Real.dist_eq, abs_lt] at hz
        have a : (m : ℝ) < n + 1 := by linarith [hz.2]
        have b : (n : ℝ) < m + 1 := by linarith [hz.1]
        have a' : m < n + 1 := by exact_mod_cast a
        have b' : n < m + 1 := by exact_mod_cast b
        rw [show m = n by omega]
    exact continuousAt_const.congr (heq.mono fun _ hz => hz.symm)

/-- Step 1. If `U ⊆ X` is open, then `f(U)` is open in `Y`. -/
theorem image_open {X : Type u} {Y : Type v} [TopologicalSpace X] [MetricSpace Y] (f : X ≃ Y)
    (hN : ∀ g : N → Y, Continuous g → Continuous (f.symm ∘ g)) {U : Set X} (hU : IsOpen U) :
    IsOpen (f '' U) := by
  by_contra hno
  -- a point `y = f(x)` round which no ball lies in `f(U)`
  obtain ⟨y, ⟨x, hx, rfl⟩, hball⟩ : ∃ y ∈ f '' U, ∀ ε > 0, ¬ Metric.ball y ε ⊆ f '' U := by
    by_contra hn
    push Not at hn
    exact hno (Metric.isOpen_iff.2 hn)
  -- points outside `f(U)` nearer and nearer to `y`
  have hpts : ∀ n : ℕ, ∃ z, z ∉ f '' U ∧ dist z (f x) < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨z, hz, hzU⟩ := not_subset.1 (hball (1 / ((n : ℝ) + 1)) (by positivity))
    exact ⟨z, hzU, hz⟩
  choose ys hout hdist using hpts
  have hlim : Tendsto ys atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  -- `f⁻¹ ∘ g` is continuous and has the value `x` at `0`
  have hc := hN (glue ys (f x)) (glue_continuous hlim)
  have h0 : (f.symm ∘ glue ys (f x)) zero = x := by simp [glue_zero]
  have hev : ∀ᶠ n in atTop, (f.symm ∘ glue ys (f x)) (frac n) ∈ U :=
    (hc.tendsto zero).comp frac_tendsto (hU.mem_nhds (h0.symm ▸ hx))
  obtain ⟨n, hn⟩ := hev.exists
  rw [Function.comp_apply, glue_frac] at hn
  exact hout n ⟨_, hn, f.apply_symm_apply _⟩

/-- Part (a). -/
theorem part_a {X : Type u} {Y : Type v} [TopologicalSpace X] [MetricSpace Y] (f : X ≃ Y)
    (hf : Continuous f) (hN : ∀ g : N → Y, Continuous g → Continuous (f.symm ∘ g)) :
    IsHomeomorph f :=
  ⟨hf, fun _ hU => image_open f hN hU, f.bijective⟩

/-- Step 2. If the space `N` belongs to the family, then a map as in part (a) of `cat.looks.spaces`
has a target whose topology comes from no metric: by part (a) here it would be a homeomorphism. -/
theorem target_not_metric {ι : Type u} (P : ι → Type u) [∀ i, TopologicalSpace (P i)] (i : ι)
    (e : P i ≃ₜ N) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hb : Function.Bijective f) (hf : ¬ IsHomeomorph f)
    (hP : ∀ (i : ι) (g : C(P i, Y)), ∃! h : C(P i, X), f.comp h = g) :
    ¬ TopologicalSpace.MetrizableSpace Y := by
  intro hY
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  refine hf (part_a (Equiv.ofBijective f hb) f.continuous fun g hg => ?_)
  obtain ⟨h, hh, -⟩ := hP i ⟨g ∘ e, hg.comp e.continuous⟩
  have : (Equiv.ofBijective f hb).symm ∘ g = h ∘ e.symm := by
    funext t
    refine (Equiv.symm_apply_eq _).2 ?_
    have := DFunLike.congr_fun hh (e.symm t)
    change f (h (e.symm t)) = g (e (e.symm t)) at this
    rw [e.apply_symm_apply] at this
    exact this.symm
  rw [this]
  exact h.continuous.comp e.symm.continuous

/-- Step 2, seen directly. In the target `M ∪ {∞}` of `cat.looks.spaces` a sequence with the limit
`∞` is equal to `∞` from some place on, because a continuous map from `N` to it is continuous for
the discrete topology. -/
theorem eventually_infty {ι : Type u} (P : ι → Type u) [∀ i, TopologicalSpace (P i)] (i : ι)
    (e : P i ≃ₜ N) {ys : ℕ → Pointed (Large P)} (h : Tendsto ys atTop (𝓝 Pointed.infty)) :
    ∀ᶠ n in atTop, ys n = Pointed.infty := by
  let k : P i → Discrete (Large P) := glue ys Pointed.infty ∘ e
  have hk : Continuous k :=
    Spaces.continuous_discrete (Spaces.lt_large P i) ((glue_continuous h).comp e.continuous)
  have hlim : Tendsto (fun n => k (e.symm (frac n))) atTop (𝓝 (k (e.symm zero))) :=
    ((hk.comp e.symm.continuous).tendsto zero).comp frac_tendsto
  rw [nhds_discrete, tendsto_pure] at hlim
  refine hlim.mono fun n hn => ?_
  have hn' : glue ys Pointed.infty (e (e.symm (frac n))) =
      glue ys Pointed.infty (e (e.symm zero)) := hn
  rwa [e.apply_symm_apply, e.apply_symm_apply, glue_frac, glue_zero] at hn'

/-- Step 2, the last sentence. If in a metric space every sequence with the limit `p` is equal to
`p` from some place on, then `{p}` is open. -/
theorem metric_isolated {Z : Type*} [MetricSpace Z] (p : Z)
    (h : ∀ zs : ℕ → Z, Tendsto zs atTop (𝓝 p) → ∀ᶠ n in atTop, zs n = p) :
    IsOpen ({p} : Set Z) := by
  by_contra hno
  have hpts : ∀ n : ℕ, ∃ z, z ≠ p ∧ dist z p < 1 / ((n : ℝ) + 1) := fun n => by
    by_contra hn
    push Not at hn
    refine hno (Metric.isOpen_iff.2 ?_)
    rintro _ rfl
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz => ?_⟩
    by_contra hzp
    exact (hn z hzp).not_gt hz
  choose zs hne hdist using hpts
  obtain ⟨n, hn⟩ := (h zs (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hdist n).le) tendsto_one_div_add_atTop_nhds_zero_nat))).exists
  exact hne n hn

/-- `x.cat.looks.sequences.solution`. (a) A continuous bijection `f` onto a metric space is a
homeomorphism if `f⁻¹ ∘ g` is continuous for each continuous `g : N → Y`. (b) If `N` belongs to the
family of test spaces, then the target in part (a) of `cat.looks.spaces` is not a metric space, for
any map with the properties stated there. For the target constructed in its proof one also sees it
directly: a sequence with the limit `∞` is equal to `∞` from some place on, although `{∞}` is not
open, and in a metric space this cannot happen. -/
theorem solution :
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [MetricSpace Y] (f : X ≃ Y),
      Continuous f → (∀ g : N → Y, Continuous g → Continuous (f.symm ∘ g)) → IsHomeomorph f) ∧
    ∀ (ι : Type u) (P : ι → Type u) [∀ i, TopologicalSpace (P i)] (i : ι), Nonempty (P i ≃ₜ N) →
      (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
        Function.Bijective f → ¬ IsHomeomorph f →
        (∀ (i : ι) (g : C(P i, Y)), ∃! h : C(P i, X), f.comp h = g) →
        ¬ TopologicalSpace.MetrizableSpace Y) ∧
      (∀ ys : ℕ → Pointed (Large P), Tendsto ys atTop (𝓝 Pointed.infty) →
        ∀ᶠ n in atTop, ys n = Pointed.infty) ∧
      ¬ IsOpen ({Pointed.infty} : Set (Pointed (Large P))) ∧
      ∀ (Z : Type v) [MetricSpace Z] (p : Z),
        (∀ zs : ℕ → Z, Tendsto zs atTop (𝓝 p) → ∀ᶠ n in atTop, zs n = p) →
        IsOpen ({p} : Set Z) :=
  ⟨fun _ _ _ _ f hf hN => part_a f hf hN, fun _ P _ i ⟨e⟩ =>
    ⟨fun _ _ _ _ f hb hf hP => target_not_metric P i e f hb hf hP,
      fun _ h => eventually_infty P i e h, Spaces.infty_not_open,
      fun _ _ p h => metric_isolated p h⟩⟩

end Arche.Lessons.Next.N6Looks.Sequences
